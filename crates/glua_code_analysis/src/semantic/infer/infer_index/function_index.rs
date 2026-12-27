use std::cell::RefCell;

use glua_parser::LuaIndexKey;
use rowan::TextSize;
use rustc_hash::FxHashSet;

use crate::db_index::{IndexLookupSource, IndexSourceRoot, widen_literal_type_for_assignment};
use crate::semantic::member::{LuaMemberInfo, find_members_with_key, infer_raw_member_type};
use crate::{
    DbIndex, IndexFunctionSummary, LuaDeclId, LuaMemberKey, LuaMemberOwner, LuaSemanticDeclId,
    LuaSignatureId, LuaType, TypeOps,
};

thread_local! {
    static READING: RefCell<FxHashSet<(LuaSignatureId, LuaMemberKey)>> = RefCell::default();
}

/// Resolves a read of `key` through an `__index(self, key)` function using its
/// precomputed [`IndexFunctionSummary`], without opening foreign syntax trees
/// or constructing a fresh `LuaInferCache`.
pub(super) fn infer_function_index_member(
    db: &DbIndex,
    receiver_type: Option<&LuaType>,
    index_function: &LuaType,
    key: &LuaIndexKey,
) -> Option<LuaType> {
    let LuaType::Signature(signature_id) = index_function else {
        return None;
    };
    let signature = db.get_signature_index().get(signature_id)?;
    // Only a summary can recurse through another member lookup. A plain
    // signature return needs neither an interned key nor a recursion entry.
    let Some(summary) = signature.index_function_summary() else {
        return match signature_first_return(signature) {
            LuaType::Nil if represents_single_key(key) => Some(LuaType::Unknown),
            LuaType::Nil => None,
            returned => Some(returned),
        };
    };
    let key_name = match key {
        LuaIndexKey::Name(name) => Some(LuaMemberKey::name(name.get_name_text())),
        LuaIndexKey::String(string) => Some(LuaMemberKey::name(string.get_value())),
        LuaIndexKey::Integer(int) => match int.get_number_value() {
            glua_parser::NumberResult::Int(value) => Some(LuaMemberKey::Integer(value)),
            _ => None,
        },
        _ => None,
    };
    let Some(key_name) = key_name else {
        return match signature_first_return(signature) {
            LuaType::Nil => None,
            returned => Some(returned),
        };
    };

    infer_function_index_by_key(
        db,
        receiver_type,
        *signature_id,
        signature,
        summary,
        &key_name,
    )
}

fn infer_function_index_by_key(
    db: &DbIndex,
    receiver_type: Option<&LuaType>,
    signature_id: LuaSignatureId,
    signature: &crate::LuaSignature,
    summary: &IndexFunctionSummary,
    key_name: &LuaMemberKey,
) -> Option<LuaType> {
    let reading = (signature_id, key_name.clone());
    if !READING.with(|reading_now| reading_now.borrow_mut().insert(reading.clone())) {
        crate::db_index::derivation::taint();
        return Some(LuaType::Unknown);
    }

    let result = infer_from_summary(
        db,
        receiver_type,
        signature_id,
        signature,
        summary,
        key_name,
    );
    READING.with(|reading_now| reading_now.borrow_mut().remove(&reading));
    result
}

fn represents_single_key(key: &LuaIndexKey) -> bool {
    match key {
        LuaIndexKey::Name(_) | LuaIndexKey::String(_) => true,
        LuaIndexKey::Integer(int) => {
            matches!(int.get_number_value(), glua_parser::NumberResult::Int(_))
        }
        _ => false,
    }
}

fn infer_from_summary(
    db: &DbIndex,
    receiver_type: Option<&LuaType>,
    signature_id: LuaSignatureId,
    signature: &crate::LuaSignature,
    summary: &IndexFunctionSummary,
    key_name: &LuaMemberKey,
) -> Option<LuaType> {
    let mut found: Vec<LuaType> = Vec::new();
    // A finite verdict needs every source resolved to a concrete type:
    // a source that resolves to `unknown`/`any` (or not at all) may still
    // provide the key, so absence stays unprovable.
    let mut all_concrete = true;

    for source in &summary.sources {
        match resolve_source_type(db, receiver_type, signature_id, source) {
            Some(source_type) => {
                if let Some(field_ty) =
                    lookup_widened_field(db, &source_type, key_name, source.raw_index)
                {
                    found.push(field_ty);
                } else if !source_has_finite_members(db, &source_type, source.raw_index) {
                    all_concrete = false;
                }
            }
            None => all_concrete = false,
        }
    }

    for walk in &summary.parent_walks {
        match resolve_source_type(db, receiver_type, signature_id, &walk.start) {
            None => all_concrete = false,
            Some(start) => {
                let mut cur = start;
                let parent_key = LuaMemberKey::Name(walk.parent_field.clone().into());
                let mut seen: Vec<LuaType> = Vec::new();
                // No length cap: the walk ends at the chain's end or when a
                // type repeats (cycle), both detected structurally.
                loop {
                    if seen.contains(&cur) {
                        break;
                    }
                    seen.push(cur.clone());
                    if let Some(field_ty) =
                        lookup_widened_field(db, &cur, key_name, walk.start.raw_index)
                    {
                        found.push(field_ty);
                    } else if !source_has_finite_members(db, &cur, walk.start.raw_index) {
                        all_concrete = false;
                    }
                    let Some(next) = lookup_field(db, &cur, &parent_key, walk.raw_parent) else {
                        if !source_has_finite_members(db, &cur, walk.raw_parent) {
                            all_concrete = false;
                        }
                        break;
                    };
                    cur = next;
                }
            }
        }
    }

    if let Some(mut combined) = found
        .into_iter()
        .reduce(|left, right| TypeOps::Union.apply(db, &left, &right))
    {
        if summary.has_other_returns {
            let extra = strip_unknown_and_nil(signature_first_return(signature));
            if let Some(extra) = extra {
                combined = TypeOps::Union.apply(db, &combined, &extra);
            }
        }
        return Some(combined);
    }
    if !summary.has_other_returns && all_concrete {
        // Finite summary: no source (or parent walk) provides this key
        // and the function returns nothing else, so the member is
        // provably absent instead of falling back to the declared
        // return type.
        return None;
    }

    match signature_first_return(signature) {
        LuaType::Nil => Some(LuaType::Unknown),
        returned => Some(returned),
    }
}

fn resolve_source_type(
    db: &DbIndex,
    receiver_type: Option<&LuaType>,
    signature_id: LuaSignatureId,
    source: &IndexLookupSource,
) -> Option<LuaType> {
    let mut current = match &source.root {
        IndexSourceRoot::SelfParam => receiver_type?.clone(),
        IndexSourceRoot::Global(name) => {
            let decl_ids = db.get_global_index().get_global_decl_ids(name.as_str())?;
            let mut types = Vec::new();
            for decl_id in decl_ids {
                if let Some(cache) = db.get_type_index().get_type_cache(&(*decl_id).into()) {
                    types.push(cache.as_type().clone());
                }
            }
            if types.is_empty() {
                return None;
            }
            LuaType::from_vec(types)
        }
        IndexSourceRoot::LocalDecl { offset } => {
            let pos =
                u32::try_from(u32::from(signature_id.get_position()) as i64 + *offset).ok()?;
            let decl_id = LuaDeclId::new(signature_id.get_file_id(), TextSize::from(pos));
            db.get_type_index()
                .get_type_cache(&decl_id.into())?
                .as_type()
                .clone()
        }
    };

    for field in &source.fields {
        let key = LuaMemberKey::Name(field.clone().into());
        current = lookup_field(db, &current, &key, false)?;
    }

    Some(current)
}

fn lookup_widened_field(
    db: &DbIndex,
    source_type: &LuaType,
    key: &LuaMemberKey,
    raw: bool,
) -> Option<LuaType> {
    lookup_field(db, source_type, key, raw).map(|typ| widen_literal_type_for_assignment(&typ))
}

fn lookup_field(
    db: &DbIndex,
    source_type: &LuaType,
    key: &LuaMemberKey,
    raw: bool,
) -> Option<LuaType> {
    if raw {
        return match source_type {
            LuaType::Instance(instance) => infer_raw_member_type(
                db,
                None,
                &LuaType::TableConst(instance.get_range().clone()),
                key,
            ),
            _ => infer_raw_member_type(db, None, source_type, key),
        }
        .ok();
    }
    if let Some(typ) = find_members_with_key(db, source_type, key.clone(), true)
        .into_iter()
        .flatten()
        .map(|member| member.typ)
        .reduce(|left, right| TypeOps::Union.apply(db, &left, &right))
    {
        return Some(typ);
    }

    // Enumeration does not describe dictionary keys or function-valued
    // providers. Resolve those cases through their existing semantics.
    if matches!(source_type, LuaType::TableGeneric(_)) {
        return infer_raw_member_type(db, None, source_type, key).ok();
    }
    let index = match source_type {
        LuaType::TableConst(range) => {
            let meta = db.get_metatable_index().get(range)?;
            let owner = crate::semantic::metatable_member_owner(db, meta);
            db.get_member_index()
                .get_member_item(&owner, &LuaMemberKey::metatable_index())?
                .resolve_type(db)
                .ok()?
        }
        LuaType::Instance(instance) => instance.get_base().clone(),
        // An empty setmetatable literal can be represented by the index
        // provider itself rather than a separate wrapper.
        LuaType::Signature(_) => source_type.clone(),
        _ => return None,
    };
    let LuaType::Signature(id) = index else {
        return None;
    };
    let signature = db.get_signature_index().get(&id)?;
    let Some(summary) = signature.index_function_summary() else {
        return Some(match signature_first_return(signature) {
            LuaType::Nil => LuaType::Unknown,
            ty => ty,
        });
    };
    infer_function_index_by_key(db, Some(source_type), id, signature, summary, key)
}

fn source_has_finite_members(db: &DbIndex, typ: &LuaType, raw: bool) -> bool {
    match typ {
        LuaType::TableConst(range) => raw || db.get_metatable_index().get(range).is_none(),
        LuaType::Tuple(_) => true,
        // A structural object can still include an index signature.
        LuaType::Object(object) => object.get_index_access().is_empty(),
        LuaType::Union(union) => union
            .types()
            .all(|arm| source_has_finite_members(db, arm, raw)),
        _ => false,
    }
}

/// Indexing consumes only one slot, so do not construct a pack containing
/// the remaining returns. A nested variadic still contributes its first slot.
fn signature_first_return(signature: &crate::LuaSignature) -> LuaType {
    match signature.return_docs.first().map(|info| &info.type_ref) {
        Some(LuaType::Variadic(multi)) => multi.get_type(0).cloned().unwrap_or(LuaType::Nil),
        Some(other) => other.clone(),
        None => LuaType::Nil,
    }
}

fn strip_unknown_and_nil(typ: LuaType) -> Option<LuaType> {
    match typ {
        LuaType::Unknown | LuaType::Any | LuaType::Nil | LuaType::Never => None,
        LuaType::Union(union) => {
            let kept: Vec<LuaType> = union
                .types()
                .filter(|t| {
                    !matches!(
                        t,
                        LuaType::Unknown | LuaType::Any | LuaType::Nil | LuaType::Never
                    )
                })
                .cloned()
                .collect();
            (!kept.is_empty()).then(|| LuaType::from_vec(kept))
        }
        other => Some(other),
    }
}

/// Whether an `__index` function can provide arbitrary fields for checker
/// suppression: unsummarized functions and summaries with other returns can;
/// finite summaries only when some source does not resolve concretely (its
/// absence for a key is then unprovable). Doc functions have no summary and
/// stay open.
pub(crate) fn index_function_is_open(
    db: &DbIndex,
    receiver_type: Option<&LuaType>,
    index_function: &LuaType,
) -> bool {
    let LuaType::Signature(signature_id) = index_function else {
        return matches!(index_function, LuaType::DocFunction(_));
    };
    let Some(signature) = db.get_signature_index().get(signature_id) else {
        return true;
    };
    let Some(summary) = signature.index_function_summary() else {
        return true;
    };
    if summary.has_other_returns {
        return true;
    }
    let concrete = |source: &IndexLookupSource| {
        resolve_source_type(db, receiver_type, *signature_id, source)
            .is_some_and(|ty| source_has_finite_members(db, &ty, source.raw_index))
    };
    // Open unless every source resolves concretely (then absence is provable).
    !(summary.sources.iter().all(concrete)
        && summary
            .parent_walks
            .iter()
            .all(|walk| concrete(&walk.start)))
}

/// The `__index` function code gives values of `prefix_type`, its own or one
/// it inherits. One written on a class a doc declares does not count: that
/// class keeps the shape it is declared with.
pub(crate) fn code_index_function(db: &DbIndex, prefix_type: &LuaType) -> Option<LuaType> {
    find_members_with_key(db, prefix_type, LuaMemberKey::metatable_index(), true)?
        .into_iter()
        .filter(|member| matches!(member.typ, LuaType::Signature(_)))
        .find(|member| !written_on_declared_class(db, member))
        .map(|member| member.typ)
}

fn written_on_declared_class(db: &DbIndex, member: &LuaMemberInfo) -> bool {
    let Some(LuaSemanticDeclId::Member(member_id)) = member.property_owner_id else {
        return false;
    };
    matches!(
        db.get_member_index().get_member_owner(&member_id),
        Some(LuaMemberOwner::Type(type_id))
            if db.get_type_index().get_source_type_decl(type_id).is_some()
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{LuaDocReturnInfo, LuaSignature, VariadicType};

    #[test]
    fn first_return_matches_the_original_pack_projection() {
        let empty = LuaType::Variadic(VariadicType::Multi(Vec::new()).into());
        let spread = LuaType::Variadic(VariadicType::Base(LuaType::String).into());
        let nested =
            LuaType::Variadic(VariadicType::Multi(vec![spread.clone(), LuaType::Number]).into());
        for slots in [
            vec![],
            vec![LuaType::Nil],
            vec![LuaType::Boolean],
            vec![LuaType::Boolean, LuaType::Integer],
            vec![empty.clone()],
            vec![empty, LuaType::Number],
            vec![spread],
            vec![nested.clone()],
            vec![nested, LuaType::Table],
        ] {
            let mut signature = LuaSignature::new();
            signature.return_docs = slots
                .into_iter()
                .map(|type_ref| LuaDocReturnInfo {
                    name: None,
                    type_ref,
                    default_value: None,
                    description: None,
                    attributes: None,
                    return_kind: Default::default(),
                })
                .collect();
            let reference = match signature.get_return_type() {
                LuaType::Variadic(multi) => multi.get_type(0).cloned().unwrap_or(LuaType::Nil),
                value => value,
            };
            assert_eq!(signature_first_return(&signature), reference);
        }
    }
}
