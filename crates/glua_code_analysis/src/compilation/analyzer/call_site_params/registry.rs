use super::{
    Contribution, anchored_arg_contribution, argument_type_is_usable, call_arg_to_param_index,
    call_is_unreachable, callback_array_input, callback_realm, formal_actual_expr, is_filled_param,
    is_installer_param, is_param_mutated, unparenthesized_expr,
};
use crate::{
    DbIndex, FileId, GmodStateMask, InFiled, LuaDeclExtra, LuaInferCache,
    LuaInferenceProvenanceKind, LuaMemberKey, LuaMemberOwner, LuaSemanticDeclId, LuaSignatureId,
    LuaTupleStatus, LuaTupleType, LuaType, TypeOps, VariadicType, WorkspaceId,
    db_index::CallSiteParamRole, infer_expr, infer_expr_semantic_decl,
};
use glua_parser::{
    LuaAssignStat, LuaAstNode, LuaAstToken, LuaCallExpr, LuaExpr, LuaIndexExpr, LuaIndexKey,
    LuaLiteralToken, LuaNameExpr, LuaTableExpr, LuaTableField, LuaVarExpr,
};
use rowan::TextSize;

pub(super) fn collect_dispatch(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    call: &LuaCallExpr,
    prefix: &LuaExpr,
    args: &[LuaExpr],
    contributions: &mut Vec<Contribution>,
) -> Option<()> {
    if call.is_colon_call() {
        return None;
    }
    let file = cache.get_file_id();
    let (field, payload, protected) = match prefix {
        LuaExpr::IndexExpr(field) => (field, args, None),
        LuaExpr::NameExpr(name) if name.get_name_text().is_some_and(|name| name == "pcall") => {
            let (LuaExpr::IndexExpr(field), payload) = args.split_first()? else {
                return None;
            };
            (field, payload, Some(name))
        }
        _ => return None,
    };
    let selector = dispatch_key(db, cache, field)?;
    if let Some(name) = protected {
        exact_pcall(db, cache, name)?;
    }
    let (id, idx, key_slot) = param_stored_in(db, cache, field, &selector)?;
    let dispatcher = callback_realm(db, file, call.get_position())?;
    let registrar = callback_realm(db, id.get_file_id(), id.get_position())?;
    // A shared registration can receive a dispatch in either runtime realm.
    // Keep the registration-side equality check: payloads are pooled per slot.
    let reaches_registrar = dispatcher == registrar
        || (registrar == GmodStateMask::SHARED
            && matches!(dispatcher, GmodStateMask::CLIENT | GmodStateMask::SERVER));
    if !reaches_registrar
        || call_is_unreachable(
            db.get_flow_index().get_flow_tree(&file),
            call,
            prefix.get_syntax_id(),
        )
    {
        return None;
    }
    // Infer from literals and independent declared inputs, not from the
    // ordinary/callback output that this registry use can itself affect.
    // The first two entries describe which actual supplies the registry key,
    // and the dispatcher's selector type. Keep both with each payload arm.
    let mut types = Vec::with_capacity(payload.len() + 2);
    types.extend([
        LuaType::IntegerConst(i64::try_from(key_slot).ok()?),
        selector,
    ]);
    types.extend(
        payload
            .iter()
            .map(|arg| payload_type(db, cache, arg).unwrap_or(LuaType::Unknown)),
    );
    if payload.last().is_some_and(registry_spreads) {
        *types.last_mut()? = LuaType::Variadic(VariadicType::Base(LuaType::Unknown).into());
    }
    let param_fact = anchored_arg_contribution(
        id,
        idx,
        InFiled::new(file, call.get_syntax_id()),
        LuaType::Tuple(LuaTupleType::new(types, LuaTupleStatus::InferResolve).into()),
        LuaInferenceProvenanceKind::ConcreteValue,
    )?
    .param_fact;
    contributions.push(Contribution {
        signature_id: id,
        param_idx: idx,
        param_fact,
        role: CallSiteParamRole::RegistryPayload,
    });
    Some(())
}

pub(super) fn exact_pcall(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    name: &LuaNameExpr,
) -> Option<()> {
    let caller = cache.get_file_id();
    if db
        .get_reference_index()
        .get_var_reference_decl(&caller, name.get_range())
        .is_some()
    {
        return None;
    }
    let Ok(LuaType::Signature(id)) = infer_expr(db, cache, LuaExpr::NameExpr(name.clone())) else {
        return None;
    };
    let provider = id.get_file_id();
    let modules = db.get_module_index();
    let workspace = modules.get_workspace_id(provider)?;
    if workspace == WorkspaceId::STD {
        return Some(());
    }
    // GMod redeclares the real builtin in its active annotation library. A
    // same-named workspace function or an arbitrary library is not that builtin.
    let annotations = db
        .get_file_emmyrc(caller)
        .gmod
        .annotations_path
        .as_deref()?;
    let root = crate::normalize_workspace_root(std::path::PathBuf::from(annotations));
    if !workspace.is_library()
        || !modules.is_meta_file(&provider)
        || modules.get_workspace_id_for_root(&root) != Some(workspace)
        || db.get_vfs().get_file_path(&provider)? != &root.join("global.lua")
    {
        return None;
    }
    let signature = db.get_signature_index().get_declared(&id)?;
    if signature.is_colon_define
        || !signature.overloads().is_empty()
        || signature.params.len() != 2
        || signature.params[1] != "..."
    {
        return None;
    }
    let LuaType::DocFunction(callback) = &signature.param_docs.get(&0)?.type_ref else {
        return None;
    };
    let [(name, Some(pack))] = callback.get_params() else {
        return None;
    };
    (name == "..." && signature.param_docs.get(&1)?.type_ref == *pack).then_some(())
}

pub(super) fn collect_registration(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    call: &LuaCallExpr,
    prefix: &LuaExpr,
    args: &[LuaExpr],
    id: LuaSignatureId,
    contributions: &mut Vec<Contribution>,
) -> Option<()> {
    let file = cache.get_file_id();
    let registrar = db.get_signature_index().get_declared(&id)?;
    let mut exact = None;
    for (arg_idx, arg) in args.iter().enumerate() {
        let LuaExpr::ClosureExpr(closure) = arg else {
            continue;
        };
        let Some(slot) = call_arg_to_param_index(registrar, call.is_colon_call(), arg_idx) else {
            continue;
        };
        if slot >= registrar.params.len() || registrar.param_docs.contains_key(&slot) {
            continue;
        }
        let Some(payload) = db.get_call_site_param_index().registry_payload(id, slot) else {
            continue;
        };
        if !*exact.get_or_insert_with(|| {
            same_realm(db, file, call.get_position(), id)
                && !call_is_unreachable(
                    db.get_flow_index().get_flow_tree(&file),
                    call,
                    prefix.get_syntax_id(),
                )
                && matches!(infer_expr(db, cache, prefix.clone()), Ok(LuaType::Signature(resolved)) if resolved == id)
                && super::super::call_target::ambiguous_declared_member_signature_ids(db, file, call.get_position(), id).is_none()
        }) {
            return None;
        }
        let mut last_key = None;
        let mut accepts = |tuple: &LuaTupleType| {
            let [LuaType::IntegerConst(key_slot), selector, ..] = tuple.get_types() else {
                return false;
            };
            let Ok(key_slot) = u16::try_from(*key_slot) else {
                return false;
            };
            if last_key.as_ref().is_none_or(|(slot, _)| *slot != key_slot) {
                let key = formal_actual_expr(call, args, registrar, key_slot)
                    .and_then(|arg| registration_key_type(db, cache, &arg));
                last_key = Some((key_slot, key));
            }
            last_key
                .as_ref()
                .and_then(|(_, key)| key.as_ref())
                .is_none_or(|key| !TypeOps::Intersect.apply(db, key, selector).is_never())
        };
        let handler = LuaSignatureId::from_closure(file, closure);
        let signature = db.get_signature_index().get_declared(&handler)?;
        for (idx, name) in signature.params.iter().enumerate() {
            if name == "..."
                || signature.param_docs.contains_key(&idx)
                || is_param_mutated(db, handler, idx)
                || is_installer_param(db, handler, idx)
                || is_filled_param(db, handler, idx)
            {
                continue;
            }
            let Some(typ) = project_payload(payload, idx, &mut accepts) else {
                continue;
            };
            if !typ.is_nil() && !argument_type_is_usable(signature, idx, &typ) {
                continue;
            }
            if let Some(mut evidence) = anchored_arg_contribution(
                handler,
                idx,
                InFiled::new(file, closure.get_syntax_id()),
                typ,
                LuaInferenceProvenanceKind::ConcreteValue,
            ) {
                evidence.role = CallSiteParamRole::Callback;
                contributions.push(evidence);
            }
        }
    }
    Some(())
}

fn same_realm(db: &DbIndex, file: FileId, offset: TextSize, provider: LuaSignatureId) -> bool {
    if !db.get_emmyrc().gmod.enabled {
        return true;
    }
    let caller = callback_realm(db, file, offset);
    caller.is_some()
        && caller == callback_realm(db, provider.get_file_id(), provider.get_position())
}

fn project_payload(
    payload: &LuaType,
    idx: usize,
    accepts: &mut impl FnMut(&LuaTupleType) -> bool,
) -> Option<LuaType> {
    let slot = |tuple: &LuaTupleType| {
        let typ = tuple.get_type(idx + 2).cloned().unwrap_or(LuaType::Nil);
        (!typ.is_unknown()).then_some(typ)
    };
    match payload {
        LuaType::Tuple(tuple) if accepts(tuple) => slot(tuple),
        LuaType::Union(values) => {
            let types = values
                .types()
                .filter_map(|value| match value {
                    LuaType::Tuple(tuple) if accepts(tuple) => Some(slot(tuple)),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()?;
            (!types.is_empty()).then(|| LuaType::from_inferred_vec(types))
        }
        _ => None,
    }
}

fn registry_spreads(arg: &LuaExpr) -> bool {
    match arg {
        LuaExpr::CallExpr(_) => true,
        LuaExpr::LiteralExpr(literal) => {
            matches!(literal.get_literal(), Some(LuaLiteralToken::Dots(_)))
        }
        _ => false,
    }
}

fn payload_type(db: &DbIndex, cache: &mut LuaInferCache, arg: &LuaExpr) -> Option<LuaType> {
    match unparenthesized_expr(arg) {
        LuaExpr::LiteralExpr(lit)
            if !matches!(lit.get_literal(), Some(LuaLiteralToken::Dots(_))) =>
        {
            let ty = crate::semantic::infer_literal_expr(db, cache, lit).ok()?;
            Some(if matches!(ty, LuaType::BooleanConst(_)) {
                ty
            } else {
                crate::widen_literal_type_for_assignment(&ty)
            })
        }
        LuaExpr::NameExpr(name) => {
            let (id, slot) = immutable_param(db, cache.get_file_id(), &name)?;
            let signature = db.get_signature_index().get_declared(&id)?;
            let ty = &signature.param_docs.get(&slot)?.type_ref;
            if ty.contain_tpl()
                || ty.is_unknown()
                || ty.is_any()
                || ty.is_never()
                || matches!(ty, LuaType::Variadic(_))
            {
                return None;
            }
            Some(callback_array_input(db, ty.clone()))
        }
        _ => None,
    }
}

fn immutable_param(
    db: &DbIndex,
    file: FileId,
    name: &LuaNameExpr,
) -> Option<(LuaSignatureId, usize)> {
    let reference = db.get_reference_index();
    let decl = reference.get_var_reference_decl(&file, name.get_range())?;
    if reference.decl_references(&decl)?.mutable {
        return None;
    }
    let LuaDeclExtra::Param {
        idx, signature_id, ..
    } = &db.get_decl_index().get_decl(&decl)?.extra
    else {
        return None;
    };
    Some((*signature_id, *idx))
}

fn dynamic_key(
    db: &DbIndex,
    file: FileId,
    entry: &LuaIndexExpr,
) -> Option<(LuaSignatureId, usize)> {
    let LuaIndexKey::Expr(LuaExpr::NameExpr(key)) = entry.get_index_key()? else {
        return None;
    };
    immutable_param(db, file, &key)
}

fn dispatch_key(db: &DbIndex, cache: &mut LuaInferCache, field: &LuaIndexExpr) -> Option<LuaType> {
    let key = match field.get_index_key()? {
        key @ LuaIndexKey::Expr(_) => key,
        LuaIndexKey::Name(_) | LuaIndexKey::String(_) => {
            let LuaExpr::IndexExpr(entry) = field.get_prefix_expr()? else {
                return None;
            };
            entry.get_index_key()?
        }
        _ => return None,
    };
    let LuaIndexKey::Expr(LuaExpr::NameExpr(key)) = key else {
        return None;
    };
    immutable_param(db, cache.get_file_id(), &key)?;
    // Carry the proven string restriction to registration rather than dropping
    // this dispatch or widening its payload to every string key.
    let selector = normalize_key_type(infer_expr(db, cache, LuaExpr::NameExpr(key)).ok()?);
    matches!(
        selector,
        LuaType::Any
            | LuaType::Unknown
            | LuaType::String
            | LuaType::StringConst(_)
            | LuaType::Integer
            | LuaType::Number
            | LuaType::Boolean
    )
    .then_some(selector)
}

fn normalize_key_type(ty: LuaType) -> LuaType {
    match ty {
        LuaType::DocStringConst(value) => LuaType::StringConst(value),
        _ => ty,
    }
}

fn registration_key_value(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    arg: &LuaExpr,
) -> Option<LuaType> {
    if let LuaExpr::LiteralExpr(lit) = unparenthesized_expr(arg)
        && matches!(lit.get_literal(), Some(LuaLiteralToken::String(_)))
    {
        // Payload literals widen to parameter types; keys must retain their
        // value to prove two named registrations disjoint.
        return crate::semantic::infer_literal_expr(db, cache, lit).ok();
    }
    payload_type(db, cache, arg).map(normalize_key_type)
}

fn registration_key_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    arg: &LuaExpr,
) -> Option<LuaType> {
    // Prove disjoint keys from source facts, not later callback inference.
    registration_key_value(db, cache, arg).or_else(|| {
        let LuaExpr::NameExpr(name) = unparenthesized_expr(arg) else {
            return None;
        };
        let refs = db
            .get_reference_index()
            .get_local_reference(&cache.get_file_id())?;
        let decl = refs.get_decl_id(&name.get_range())?;
        if refs.get_decl_references(&decl)?.mutable {
            return None;
        }
        let (0, init) = crate::semantic::local_initializer_expr(db, decl)? else {
            return None;
        };
        registration_key_value(db, cache, &init)
    })
}

fn single_assignment(assign: LuaAssignStat) -> Option<(LuaIndexExpr, LuaExpr)> {
    if assign.get_assign_op()?.get_token_kind() != glua_parser::LuaTokenKind::TkAssign {
        return None;
    }
    let (lhs, rhs) = assign.get_var_and_expr_list();
    let ([LuaVarExpr::IndexExpr(entry)], [value]) = (lhs.as_slice(), rhs.as_slice()) else {
        return None;
    };
    Some((entry.clone(), value.clone()))
}

fn param_stored_in(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    field: &LuaIndexExpr,
    selector: &LuaType,
) -> Option<(LuaSignatureId, usize, usize)> {
    // Navigation returns the first declared member of a union. That is not
    // an exact registry owner when multiple table values can be read.
    let scope = infer_expr(db, cache, field.get_prefix_expr()?).ok()?;
    let single_table = match &scope {
        LuaType::TableConst(_) | LuaType::Table => true,
        LuaType::Union(union) => {
            let mut values = union.types().filter(|typ| !typ.is_nil());
            matches!(values.next(), Some(LuaType::TableConst(_))) && values.next().is_none()
        }
        _ => false,
    };
    if !single_table {
        return None;
    }
    let Some(LuaSemanticDeclId::Member(member)) = infer_expr_semantic_decl(
        db,
        cache,
        LuaExpr::IndexExpr(field.clone()),
        Default::default(),
        Default::default(),
    )
    .or_else(|| {
        // A refined direct access first looks for a concrete named member.
        // When there is none, use only the same table's proved dynamic slot.
        let (LuaType::StringConst(_), LuaType::TableConst(origin)) = (selector, scope) else {
            return None;
        };
        let LuaIndexKey::Expr(LuaExpr::NameExpr(key)) = field.get_index_key()? else {
            return None;
        };
        let file = cache.get_file_id();
        let (id, idx) = immutable_param(db, file, &key)?;
        let sig = db.get_signature_index().get_declared(&id)?;
        if sig.param_docs.get(&idx)?.type_ref != LuaType::String {
            return None;
        }
        db.get_member_index()
            .get_member_item(
                &LuaMemberOwner::Element(origin),
                &LuaMemberKey::ExprType(Box::new(LuaType::String)),
            )?
            .resolve_semantic_decl_with_realm_at_offset(db, &file, field.get_position())
    }) else {
        return None;
    };
    let member_file = member.file_id;
    // Do not infer one registration contract from competing field writers.
    if !db
        .get_member_index()
        .get_member_item_by_member_id(member)?
        .is_one()
    {
        return None;
    }
    let node = db
        .get_vfs()
        .syntax_node_around(&member_file, member.get_syntax_id())?;
    let (entry, value) = if let Some(field) = LuaTableField::cast(node.clone()) {
        if !matches!(
            field.get_field_key()?,
            LuaIndexKey::Name(_) | LuaIndexKey::String(_)
        ) {
            return None;
        }
        let table = field.get_parent::<LuaTableExpr>()?;
        let (entry, assigned) = single_assignment(table.get_parent::<LuaAssignStat>()?)?;
        (assigned.syntax() == table.syntax()).then_some((entry, field.get_value_expr()?))?
    } else {
        let (entry, value) = single_assignment(node.parent().and_then(LuaAssignStat::cast)?)?;
        (entry.syntax() == &node).then_some((entry, value))?
    };
    let LuaExpr::NameExpr(value) = value else {
        return None;
    };
    let (registrar, slot) = immutable_param(db, member_file, &value)?;
    let (key_owner, key_slot) = dynamic_key(db, member_file, &entry)?;
    if key_owner != registrar
        || key_slot == slot
        || !same_realm(db, member_file, entry.get_position(), registrar)
    {
        return None;
    }
    let signature = db.get_signature_index().get_declared(&registrar)?;
    (!signature.param_docs.contains_key(&slot)).then_some((registrar, slot, key_slot))
}
