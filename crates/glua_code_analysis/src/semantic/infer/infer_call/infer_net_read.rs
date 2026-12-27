use glua_parser::{LuaAstNode, LuaCallExpr};
use rowan::TextRange;
use rustc_hash::FxHashSet;

use crate::{
    DbIndex, FileId, GmodRealm, InFiled, LuaMemberKey, LuaType, NetOpEntry, TypeOps,
    check_type_compact,
    compilation::analyzer::gmod::net_read_owner,
    db_index::gmod_network::{NetReadOwner, is_primitive_payload},
    type_is_net_read_op,
};

pub(super) fn infer_net_read_call(
    db: &DbIndex,
    file_id: FileId,
    call: &LuaCallExpr,
    callee: &LuaType,
    declared: &LuaType,
) -> Option<LuaType> {
    if is_primitive_payload(declared) || !type_is_net_read_op(db, callee) {
        return None;
    }
    let realms = db.get_gmod_infer_index();
    if realms.get_realm_at_offset(&file_id, call.get_position()) != GmodRealm::Client {
        return None;
    }

    let network = db.get_gmod_network_index();
    if network.has_dynamic_client_send() {
        return None;
    }
    let reads = network.receive_flows_reading(&InFiled::new(file_id, call.get_range()));
    if reads.is_empty() {
        return None;
    }

    let mut registrations = FxHashSet::default();
    let mut received = Vec::new();
    for (receive_file, flow, place) in reads {
        for sender in network.client_payload_senders(realms, receive_file, flow)? {
            if !fixed_wire_prefix(&sender.writes, &flow.reads[..=place]) {
                return None;
            }
            let write = &sender.writes[place];
            let written = network.write_value_type(write)?;
            let written = if declared.is_optional() {
                written.clone()
            } else {
                TypeOps::Remove.apply(db, written, &LuaType::Nil)
            };
            if written.is_never()
                || (!snapshot_fits_unconstrained_table(declared, &written)
                    && check_type_compact(db, declared, &written).is_err())
            {
                return None;
            }
            received.push(written);
        }
        registrations.insert(InFiled::new(receive_file, flow.receive_range));
    }

    let owner = net_read_owner(db, file_id, call)?;
    callers_covered(db, &owner, &registrations, &mut FxHashSet::default())
        .then(|| LuaType::from_inferred_vec(received))
}

// Shipped net.ReadTable declares table<any, any>. Known wire tables
// are snapshotted as Objects, which the general TableGeneric checker
// does not currently accept. Only the unconstrained wire declaration
// may use this compatibility proof; typed maps keep their usual check.
fn snapshot_fits_unconstrained_table(declared: &LuaType, written: &LuaType) -> bool {
    if !matches!(declared, LuaType::TableGeneric(args)
        if matches!(args.as_slice(), [LuaType::Any, LuaType::Any]))
    {
        return false;
    }
    match written {
        LuaType::Object(_) => true,
        LuaType::Union(union) => union.types().all(|arm| matches!(arm, LuaType::Object(_))),
        _ => false,
    }
}

fn fixed_wire_prefix(writes: &[NetOpEntry], reads: &[NetOpEntry]) -> bool {
    writes.get(..reads.len()).is_some_and(|prefix| {
        prefix.iter().zip(reads).all(|(write, read)| {
            !write.dynamic
                && !read.dynamic
                && write.op.pairs_with(&read.op)
                // Earlier fields must consume the same bits, not just have
                // the same operation kind.
                && ((!write.has_bits_param && !read.has_bits_param)
                    || (write.bits.is_some() && write.bits == read.bits))
                // A raw Data chunk has no framing to align the following read.
                && (!write.op.is_binary_data()
                    || (write.data_bytes.is_some() && write.data_bytes == read.data_bytes))
        })
    })
}

fn callers_covered(
    db: &DbIndex,
    owner: &NetReadOwner,
    registrations: &FxHashSet<InFiled<TextRange>>,
    visited: &mut FxHashSet<NetReadOwner>,
) -> bool {
    if let NetReadOwner::Registration(site) = owner {
        return registrations.contains(site);
    }
    if !visited.insert(owner.clone()) {
        return true;
    }

    let refs = db.get_reference_index();
    let mut sites = match owner {
        NetReadOwner::Registration(_) => unreachable!(),
        NetReadOwner::Local(decl) => {
            let Some(refs) = refs.decl_references(decl) else {
                return false;
            };
            if refs.is_written_after_declaration(decl.position) {
                return false;
            }
            refs.cells
                .iter()
                .filter(|cell| !cell.is_write)
                .map(|cell| InFiled::new(decl.file_id, cell.range))
                .collect::<Vec<_>>()
        }
        NetReadOwner::Named {
            definition,
            name,
            global,
        } => {
            let mut sites = refs
                .get_index_references(&LuaMemberKey::name(name.as_str()))
                .unwrap_or_default();
            if *global {
                sites.extend(refs.get_global_references(name).unwrap_or_default());
            }
            sites
                .into_iter()
                .map(|site| InFiled::new(site.file_id, site.value.get_range()))
                .filter(|site| site != definition)
                .collect()
        }
    };
    sites.sort_unstable_by_key(|site| (site.file_id, site.value.start(), site.value.end()));
    sites.dedup();
    !sites.is_empty()
        && sites.into_iter().all(|site| {
            db.get_gmod_network_index()
                .read_owner(&site)
                .is_some_and(|owner| callers_covered(db, owner, registrations, visited))
        })
}
