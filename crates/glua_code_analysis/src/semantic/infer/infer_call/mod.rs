use std::sync::Arc;

use glua_parser::{BinaryOperator, LuaAstNode, LuaCallExpr, LuaExpr, LuaSyntaxKind};
use rowan::{TextRange, TextSize};
use rustc_hash::{FxHashMap, FxHashSet};

use super::infer_name::type_decl_is_vgui_panel;
use super::{
    super::{InferGuard, LuaInferCache, instantiate_type_generic, resolve_signature},
    InferFailReason, InferResult,
};
use crate::AsyncState;
use crate::LuaMemberOwner;
use crate::compilation::analyzer::unresolve::get_wrapped_callable_target_expr;
use crate::db_index::callee_signature_ids;
use crate::db_index::derivation::{FactKey, note_read};
use crate::semantic::{local_name_closure_signature_id, semantic_decl_signature_id};
use crate::{
    CacheEntry, CalledSignature, DbIndex, InFiled, LuaArrayType, LuaDocReturnInfo, LuaFunctionType,
    LuaGenericType, LuaInstanceKind, LuaInstanceType, LuaIntersectionType, LuaOperatorMetaMethod,
    LuaOperatorOwner, LuaSignatureId, LuaTupleType, LuaType, LuaTypeDeclId, LuaTypeFlag,
    LuaUnionType, ReturnTypeKind, TypeVisitTrait, VariadicType,
};
use crate::{GMOD_DOMAIN_CONVAR, GMOD_ROLE_REFERENCE, signature_copies_result};
use crate::{GmodConVarKind, GmodLoadEdgeKind, GmodStateMask};
use crate::{
    InferGuardRef,
    semantic::{
        generic::{
            TplContext, TypeSubstitutor, check_vgui_panel_ref_role, get_tpl_ref_extend_type,
            instantiate_doc_function, tpl_pattern_match,
        },
        infer::narrow::get_type_at_call_expr_inline_cast,
        infer_expr_semantic_decl,
    },
};
use crate::{
    LuaSemanticDeclId, SemanticDeclGuard, SemanticDeclLevel, build_self_type, infer_call_self_type,
    infer_self_type, instantiate_func_generic, instantiate_func_generic_with_bindings,
    semantic::infer_expr,
};
use infer_require::{
    infer_loaded_file_call, infer_require_call, load_call_result_is_unspecified,
    loaded_file_of_call,
};
pub(crate) use infer_setmetatable::{
    LocalMetatable, MetatableIndexCandidate, StatementMetatableType,
    classify_metatable_index_candidate, indexed_table, infer_setmetatable_statement_type,
    local_metatable_at_use, raw_metatable_member, table_backing_range_from_expr,
};
use infer_setmetatable::{infer_getmetatable_call, infer_newproxy_call};
use infer_setmetatable::{
    infer_instance_on_index, infer_metatable_index_of, infer_setmetatable_call,
};

mod infer_gmod_table_inherit;
mod infer_net_read;
mod infer_require;
mod infer_setmetatable;

pub type InferCallFuncResult = Result<Arc<LuaFunctionType>, InferFailReason>;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum ReturnContractTarget {
    Wrapped(LuaSemanticDeclId),
    Constraint(LuaExpr, LuaType),
}

pub(crate) fn infer_call_return_contract(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    call_expr: LuaCallExpr,
    call_expr_type: LuaType,
    infer_guard: &InferGuardRef,
) -> InferCallFuncResult {
    let prefix_expr = call_expr.get_prefix_expr().ok_or(InferFailReason::None)?;
    infer_call_return_contract_inner(
        db,
        cache,
        call_expr,
        call_expr_type,
        infer_guard,
        prefix_expr,
        &mut FxHashSet::default(),
    )
}

fn infer_call_return_contract_inner(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    call_expr: LuaCallExpr,
    call_expr_type: LuaType,
    infer_guard: &InferGuardRef,
    prefix_expr: LuaExpr,
    active_targets: &mut FxHashSet<ReturnContractTarget>,
) -> InferCallFuncResult {
    let alias = match &call_expr_type {
        LuaType::Def(type_id) | LuaType::Ref(type_id) => {
            infer_call_alias_origin(db, type_id, None)?
        }
        LuaType::Generic(generic) => {
            let substitutor = TypeSubstitutor::from_type_array(generic.get_params().clone());
            infer_call_alias_origin(db, &generic.get_base_type_id(), Some(&substitutor))?
        }
        _ => None,
    };
    if let Some((type_id, origin)) = alias {
        infer_guard.check(&type_id)?;
        return infer_call_return_contract_inner(
            db,
            cache,
            call_expr,
            origin,
            infer_guard,
            prefix_expr,
            active_targets,
        );
    }

    match &call_expr_type {
        LuaType::Union(union) => {
            for arm in union.types() {
                infer_call_return_contract_inner(
                    db,
                    cache,
                    call_expr.clone(),
                    arm.clone(),
                    &infer_guard.fork(),
                    prefix_expr.clone(),
                    active_targets,
                )?;
            }
        }
        LuaType::TplRef(_) | LuaType::ConstTplRef(_) | LuaType::StrTplRef(_) => {
            let extend =
                get_tpl_ref_extend_type(db, cache, &call_expr_type, prefix_expr.clone(), 0)
                    .filter(|extend| extend != &call_expr_type)
                    .ok_or(InferFailReason::None)?;
            let target =
                ReturnContractTarget::Constraint(prefix_expr.clone(), call_expr_type.clone());
            if !active_targets.insert(target.clone()) {
                return Err(InferFailReason::RecursiveInfer);
            }
            let result = infer_call_return_contract_inner(
                db,
                cache,
                call_expr,
                extend,
                infer_guard,
                prefix_expr,
                active_targets,
            );
            active_targets.remove(&target);
            return result;
        }
        LuaType::Table | LuaType::TableConst(_) | LuaType::Instance(_) => {
            let direct = match &call_expr_type {
                LuaType::TableConst(table) => infer_table_type_doc_function(db, table.clone()),
                LuaType::Instance(instance) => infer_instance_type_doc_function(db, instance),
                _ => Err(InferFailReason::None),
            };
            return direct.or_else(|reason| {
                let (semantic_decl, target_expr) =
                    wrapped_callable_target_expr(db, cache, prefix_expr).ok_or(reason)?;
                let target = ReturnContractTarget::Wrapped(semantic_decl);
                if !active_targets.insert(target.clone()) {
                    return Err(InferFailReason::RecursiveInfer);
                }
                let target_type = normalize_wrapped_callable_target_type(
                    db,
                    infer_expr(db, cache, target_expr.clone())?,
                );
                let result = infer_call_return_contract_inner(
                    db,
                    cache,
                    call_expr,
                    target_type,
                    infer_guard,
                    target_expr,
                    active_targets,
                );
                active_targets.remove(&target);
                result
            });
        }
        LuaType::DocFunction(_)
        | LuaType::Signature(_)
        | LuaType::Def(_)
        | LuaType::Ref(_)
        | LuaType::Generic(_) => {}
        _ => return Err(InferFailReason::None),
    }
    infer_call_expr_func(db, cache, call_expr, call_expr_type, infer_guard, None)
}

fn infer_call_alias_origin(
    db: &DbIndex,
    type_id: &LuaTypeDeclId,
    substitutor: Option<&TypeSubstitutor>,
) -> Result<Option<(LuaTypeDeclId, LuaType)>, InferFailReason> {
    let type_decl = db
        .get_type_index()
        .get_type_decl(type_id)
        .ok_or_else(|| InferFailReason::UnResolveTypeDecl(type_id.clone()))?;
    if type_decl.is_alias() {
        let origin = type_decl
            .get_alias_origin(db, substitutor)
            .ok_or(InferFailReason::None)?;
        Ok(Some((type_id.clone(), origin)))
    } else if type_decl.is_enum() {
        Err(InferFailReason::None)
    } else {
        Ok(None)
    }
}

/// The function `call_expr` calls when its callee is a `call_expr_type`, with
/// what this call of it returns.
pub fn infer_call_expr_func(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    call_expr: LuaCallExpr,
    call_expr_type: LuaType,
    infer_guard: &InferGuardRef,
    args_count: Option<usize>,
) -> InferCallFuncResult {
    if let LuaType::Signature(signature_id) = &call_expr_type {
        crate::db_index::derivation::note_signature_read(*signature_id);
    }
    infer_called_func(
        db,
        cache,
        call_expr,
        call_expr_type,
        infer_guard,
        args_count,
    )
}

/// The function a call calls, for a reader that asks only for the params whose
/// type tells values apart.
#[derive(Debug, Clone)]
pub(crate) struct CalledFunction {
    function: Arc<LuaFunctionType>,
    /// The signature the params are those of, if no read of them is recorded.
    signature_id: Option<LuaSignatureId>,
}

impl CalledFunction {
    pub(crate) fn is_colon_define(&self) -> bool {
        self.function.is_colon_define()
    }

    /// The params whose type tells values apart, with their places.
    pub(crate) fn typed_params(&self) -> impl Iterator<Item = (usize, &str, &LuaType)> {
        if let Some(signature_id) = self.signature_id {
            note_read(|| FactKey::SignatureTypedParams(signature_id));
        }
        self.function
            .get_params()
            .iter()
            .enumerate()
            .filter_map(|(idx, (name, typ))| Some((idx, name.as_str(), typ.as_ref()?)))
            .filter(|(_, name, typ)| crate::db_index::is_typed_param(name, typ))
    }

    /// Whether the param at `idx`, one of [`Self::typed_params`], may be left out.
    pub(crate) fn is_param_optional(&self, idx: usize) -> bool {
        self.function.is_param_optional(idx)
    }
}

/// [`infer_call_expr_func`] for a reader that may not need every param.
pub(crate) fn infer_called_function(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    call_expr: LuaCallExpr,
    call_expr_type: LuaType,
) -> Result<CalledFunction, InferFailReason> {
    let signature_id = match &call_expr_type {
        LuaType::Signature(signature_id) => Some(*signature_id),
        _ => None,
    };
    let guard = InferGuard::new();
    let function = infer_called_func(db, cache, call_expr, call_expr_type, &guard, None)?;
    Ok(CalledFunction {
        function,
        signature_id,
    })
}

/// What `call_expr` returns when its callee is a `call_expr_type`, whatever
/// params the callee declares where they do not decide it.
pub(crate) fn infer_call_return(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    call_expr: LuaCallExpr,
    call_expr_type: LuaType,
    infer_guard: &InferGuardRef,
) -> InferResult {
    infer_called_func(db, cache, call_expr, call_expr_type, infer_guard, None)
        .map(|func| func.get_ret().clone())
}

/// [`infer_call_expr_func`], but the params of a callee that is a signature
/// may go unrecorded.
fn infer_called_func(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    call_expr: LuaCallExpr,
    call_expr_type: LuaType,
    infer_guard: &InferGuardRef,
    args_count: Option<usize>,
) -> InferCallFuncResult {
    let syntax_id = call_expr.get_syntax_id();
    if let Some(cache_entry) = cache.get_call_func_cache(syntax_id, args_count, &call_expr_type) {
        match cache_entry {
            CacheEntry::Cache(ty) => return Ok(ty),
            _ => return Err(cache.cut_recursion()),
        }
    }

    let frame = crate::db_index::derivation::open_frame();
    cache.insert_call_func_cache(
        syntax_id,
        args_count,
        call_expr_type.clone(),
        CacheEntry::Ready,
        Err(crate::db_index::derivation::Tainted::default()),
    );
    let (result, stored) = infer_call_expr_func_miss(
        db,
        cache,
        call_expr,
        call_expr_type.clone(),
        infer_guard,
        args_count,
    );
    let provenance = cache.close_frame(frame);
    match stored {
        Some(Some(entry)) => {
            cache.insert_call_func_cache(syntax_id, args_count, call_expr_type, entry, provenance)
        }
        Some(None) => cache.remove_call_func_cache(syntax_id, args_count, &call_expr_type),
        None => {}
    }
    result
}

/// Resolves a call on a memo miss. Returns the result and what to store for
/// it: an entry, `Some(None)` to drop the key, or `None` to leave it as is.
#[allow(clippy::option_option)]
fn infer_call_expr_func_miss(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    call_expr: LuaCallExpr,
    call_expr_type: LuaType,
    infer_guard: &InferGuardRef,
    args_count: Option<usize>,
) -> (
    InferCallFuncResult,
    Option<Option<CacheEntry<Arc<LuaFunctionType>>>>,
) {
    let prefix_signature_id = matches!(call_expr_type, LuaType::DocFunction(_))
        .then(|| get_prefix_expr_signature_id(db, cache, &call_expr))
        .flatten();
    if let Some(signature_id) = prefix_signature_id
        && should_prefer_signature_for_call(db, signature_id, &call_expr_type)
    {
        let result =
            infer_signature_doc_function(db, cache, signature_id, call_expr.clone(), args_count)
                .map(|func| instantiate_call_self(db, cache, &call_expr, func));
        let stored = result
            .as_ref()
            .map(|it| CacheEntry::Cache(it.clone()))
            .unwrap_or_else(|err| CacheEntry::error(err.clone()));
        return (result, Some(Some(stored)));
    }

    let result = match &call_expr_type {
        LuaType::DocFunction(func) => infer_doc_function(
            db,
            cache,
            func,
            call_expr.clone(),
            args_count,
            prefix_signature_id,
        ),
        LuaType::Signature(signature_id) => {
            infer_signature_doc_function(db, cache, *signature_id, call_expr.clone(), args_count)
        }
        LuaType::Def(type_def_id) => infer_type_doc_function(
            db,
            cache,
            type_def_id.clone(),
            call_expr.clone(),
            &call_expr_type,
            infer_guard,
            args_count,
        ),
        LuaType::Ref(type_ref_id) => infer_type_doc_function(
            db,
            cache,
            type_ref_id.clone(),
            call_expr.clone(),
            &call_expr_type,
            infer_guard,
            args_count,
        ),
        LuaType::Generic(generic) => infer_generic_type_doc_function(
            db,
            cache,
            generic,
            call_expr.clone(),
            infer_guard,
            args_count,
        ),
        LuaType::Instance(inst) => infer_instance_type_call_func(db, cache, &call_expr, inst),
        LuaType::TableConst(meta_table) => {
            infer_table_type_call_func(db, cache, &call_expr, meta_table.clone())
        }
        LuaType::TplRef(_) | LuaType::ConstTplRef(_) | LuaType::StrTplRef(_) => infer_tpl_ref_call(
            db,
            cache,
            call_expr.clone(),
            &call_expr_type,
            infer_guard,
            args_count,
        ),
        LuaType::Union(union) => {
            // Treat it as a generic-instantiation union here
            if union.types().all(|t| matches!(t, LuaType::DocFunction(_))) {
                infer_generic_doc_function_union(db, cache, union, call_expr.clone(), args_count)
            } else {
                infer_union(db, cache, union, call_expr.clone(), args_count)
            }
        }
        // Calling `any` yields `any`, the same answer every other reader of an
        // `any` gets. Failing instead makes the call's type depend on whether
        // some earlier write happened to reach the slot first: a member with
        // two realm-branched definitions settles to `any`, so the walk can
        // infer the call against a signature while a later unresolve retry
        // infers it against the settled `any` and comes back undetermined.
        // Which of the two lands is a property of how the workspace was
        // batched, not of the source.
        // The `...` param is what makes it accept any arity: the arity checker
        // looks for that name, so omitting it reports every argument as
        // redundant.
        LuaType::Any => Ok(Arc::new(LuaFunctionType::new(
            AsyncState::None,
            false,
            true,
            vec![("...".to_string(), Some(LuaType::Any))],
            LuaType::Any,
        ))),
        _ => Err(InferFailReason::None),
    };
    let result = match result {
        Ok(func_ty) if wrapped_setmetatable_fallback_would_help(func_ty.as_ref()) => {
            infer_wrapped_setmetatable_call(
                db,
                cache,
                &call_expr,
                &call_expr_type,
                infer_guard,
                args_count,
            )
            .unwrap_or(Ok(func_ty))
        }
        Err(reason @ InferFailReason::None)
        | Err(reason @ InferFailReason::UnResolveOperatorCall) => infer_wrapped_setmetatable_call(
            db,
            cache,
            &call_expr,
            &call_expr_type,
            infer_guard,
            args_count,
        )
        .unwrap_or(Err(reason)),
        other => other,
    };

    let result = if let Ok(func_ty) = result {
        let func_ty = instantiate_call_self(db, cache, &call_expr, func_ty);
        let func_ty = match func_ty.get_ret() {
            LuaType::Call(_) => {
                match instantiate_func_generic(db, cache, func_ty.as_ref(), call_expr.clone()) {
                    Ok(func_ty) => Arc::new(func_ty),
                    Err(_) => func_ty,
                }
            }
            _ => func_ty,
        };

        let func_ret =
            refine_known_vgui_panel_return(db, cache, func_ty.get_ret().clone(), &call_expr);
        let func_ret = refine_known_vgui_parent_return(db, cache, func_ret, &call_expr);
        match &func_ret {
            LuaType::TypeGuard(_) => Ok(func_ty),
            _ if matches!(&call_expr_type, LuaType::Signature(signature_id) if db
                .get_signature_index()
                .get_called(signature_id)
                .is_some_and(|signature| signature.direct_param_return_alias().is_some())) =>
            {
                Ok(func_ty)
            }
            _ => {
                let callee = match &call_expr_type {
                    LuaType::Signature(signature_id) => Some(*signature_id),
                    _ => None,
                };
                unwrapp_return_type(db, cache, func_ret, call_expr, callee).map(|new_ret| {
                    Arc::new(
                        Arc::unwrap_or_clone(func_ty)
                            .with_ret(new_ret)
                            .with_call_arg_roles(Vec::new()),
                    )
                })
            }
        }
    } else {
        result
    };

    let stored = match &result {
        Ok(func_ty) => Some(Some(CacheEntry::Cache(func_ty.clone()))),
        Err(r) if r.is_need_resolve() => Some(None),
        Err(InferFailReason::None) => Some(None),
        _ => None,
    };
    (result, stored)
}

fn instantiate_call_self(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    call_expr: &LuaCallExpr,
    func: Arc<LuaFunctionType>,
) -> Arc<LuaFunctionType> {
    let mut contains_self = false;
    func.visit_type(&mut |typ| {
        contains_self |= matches!(typ, LuaType::SelfInfer);
    });
    if contains_self && let Some(self_type) = infer_call_self_type(db, cache, call_expr, &func) {
        let mut substitutor = TypeSubstitutor::new();
        substitutor.add_self_type(self_type);
        if let LuaType::DocFunction(instantiated) =
            instantiate_doc_function(db, &func, &substitutor)
        {
            return Arc::new(
                Arc::unwrap_or_clone(instantiated)
                    .with_call_arg_roles(func.get_call_arg_roles().to_vec()),
            );
        }
    }
    func
}

fn refine_known_vgui_panel_return(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    return_type: LuaType,
    call_expr: &LuaCallExpr,
) -> LuaType {
    if !db.get_emmyrc().gmod.enabled || matches!(return_type, LuaType::Def(_) | LuaType::Ref(_)) {
        return return_type;
    }
    let Some(type_ids) = non_nil_instance_type_ids(&return_type) else {
        return return_type;
    };
    let Some(prefix_expr) = call_expr.get_prefix_expr() else {
        return return_type;
    };
    let Some(args) = call_expr.get_args_list() else {
        return return_type;
    };
    // String-template inference also creates auto-generated placeholders; those
    // do not prove that the engine can construct the named panel.
    let is_known_panel = |type_id: &LuaTypeDeclId| {
        db.get_gmod_class_metadata_index()
            .has_vgui_panel(type_id.get_name())
            || (type_decl_is_vgui_panel(db, type_id, 0)
                && !db
                    .get_type_index()
                    .get_type_decl(type_id)
                    .is_some_and(|decl| {
                        decl.get_location_flags()
                            .all(|(_, flag)| flag.contains(LuaTypeFlag::AutoGenerated))
                    }))
    };
    if !type_ids.iter().all(is_known_panel) {
        return return_type;
    }
    if !args.get_args().enumerate().any(|(arg_idx, _)| {
        check_vgui_panel_ref_role(db, cache, &prefix_expr, arg_idx, call_expr.is_colon_call())
    }) {
        return return_type;
    }

    match return_type {
        LuaType::Instance(instance) => per_call_instance(
            cache,
            call_expr,
            remove_nested_nil(instance.get_base().clone()),
            LuaInstanceKind::Made,
        ),
        other => remove_nested_nil(other),
    }
}

/// Whether `call_expr` calls a method named `GetParent`.
pub(crate) fn is_get_parent_call(call_expr: &LuaCallExpr) -> bool {
    call_expr.is_colon_call()
        && matches!(
            call_expr.get_prefix_expr(),
            Some(LuaExpr::IndexExpr(index_expr))
                if index_expr
                    .get_index_key()
                    .and_then(|key| key.get_name().map(|name| name.get_name_text() == "GetParent"))
                    .unwrap_or_default()
        )
}

fn refine_known_vgui_parent_return(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    return_type: LuaType,
    call_expr: &LuaCallExpr,
) -> LuaType {
    if !db.get_emmyrc().gmod.enabled || !is_get_parent_call(call_expr) {
        return return_type;
    }
    let Some(LuaExpr::IndexExpr(index_expr)) = call_expr.get_prefix_expr() else {
        return return_type;
    };
    let Some(receiver) = index_expr.get_prefix_expr() else {
        return return_type;
    };
    let mut depth = 1;
    let mut root_receiver = receiver;
    while let LuaExpr::CallExpr(parent_call) = root_receiver.clone() {
        let Some(LuaExpr::IndexExpr(parent_index)) = parent_call.get_prefix_expr() else {
            break;
        };
        if !is_get_parent_call(&parent_call)
            || parent_call
                .get_args_list()
                .is_some_and(|args| args.get_args().next().is_some())
        {
            break;
        }
        let Some(parent_receiver) = parent_index.get_prefix_expr() else {
            break;
        };
        depth += 1;
        root_receiver = parent_receiver;
    }
    let receiver_type = infer_expr(db, cache, root_receiver).unwrap_or(LuaType::Unknown);
    let mut child_ids = Vec::new();
    collect_non_nil_type_ids(&receiver_type, &mut child_ids);
    child_ids.sort_by(|left, right| left.get_name().cmp(right.get_name()));
    child_ids.dedup();

    let metadata = db.get_gmod_class_metadata_index();
    let is_vgui_receiver = if child_ids.is_empty() {
        matches!(
            receiver_type,
            LuaType::TableConst(_) | LuaType::Table | LuaType::Unknown
        )
    } else {
        child_ids.iter().any(|child_id| {
            type_decl_is_vgui_panel(db, child_id, 0) || metadata.has_vgui_panel(child_id.get_name())
        })
    };
    if !is_vgui_receiver {
        return return_type;
    }

    let mut parent_id = None;
    for child_id in &child_ids {
        if !metadata.vgui_panel_parent_chain_is_complete(child_id) {
            if crate::semantic::is_broad_panel_type(&return_type) {
                cache.mark_vgui_parent_fallback(call_expr.get_syntax_id());
            }
            return return_type;
        }
        let Some(chain) = metadata.get_vgui_panel_parent_chain(child_id) else {
            if crate::semantic::is_broad_panel_type(&return_type) {
                cache.mark_vgui_parent_fallback(call_expr.get_syntax_id());
            }
            return return_type;
        };
        let Some(candidate) = chain.get(depth - 1) else {
            if crate::semantic::is_broad_panel_type(&return_type) {
                cache.mark_vgui_parent_fallback(call_expr.get_syntax_id());
            }
            return return_type;
        };
        match &parent_id {
            Some(existing) if existing != candidate => {
                if crate::semantic::is_broad_panel_type(&return_type) {
                    cache.mark_vgui_parent_fallback(call_expr.get_syntax_id());
                }
                return return_type;
            }
            Some(_) => {}
            None => parent_id = Some(candidate.clone()),
        }
    }
    match parent_id {
        Some(parent_id) => {
            // A chain answer taken mid-analysis can be one the final chain
            // state contradicts; the settled pass re-derives these reads.
            cache.mark_vgui_parent_chain(call_expr.get_syntax_id());
            LuaType::Ref(parent_id)
        }
        None => {
            if crate::semantic::is_broad_panel_type(&return_type) {
                cache.mark_vgui_parent_fallback(call_expr.get_syntax_id());
            }
            return_type
        }
    }
}

/// The classes `typ` is an instance of when it is nothing else but `nil`.
fn non_nil_instance_type_ids(typ: &LuaType) -> Option<Vec<LuaTypeDeclId>> {
    match typ {
        LuaType::Instance(instance) => non_nil_instance_type_ids(instance.get_base()),
        LuaType::Union(union) => {
            let mut type_ids = Vec::new();
            for typ in union.types().filter(|typ| !typ.is_nil()) {
                type_ids.extend(non_nil_instance_type_ids(typ)?);
            }
            (!type_ids.is_empty()).then_some(type_ids)
        }
        LuaType::Def(type_id) | LuaType::Ref(type_id) => Some(vec![type_id.clone()]),
        _ => None,
    }
}

fn collect_non_nil_type_ids(typ: &LuaType, type_ids: &mut Vec<LuaTypeDeclId>) {
    match typ {
        LuaType::Instance(instance) => collect_non_nil_type_ids(instance.get_base(), type_ids),
        LuaType::Union(union) => {
            for typ in union.types().filter(|typ| !typ.is_nil()) {
                collect_non_nil_type_ids(typ, type_ids);
            }
        }
        LuaType::Def(type_id) | LuaType::Ref(type_id) => type_ids.push(type_id.clone()),
        _ => {}
    }
}

fn remove_nested_nil(typ: LuaType) -> LuaType {
    match typ {
        LuaType::Instance(instance) => LuaType::Instance(
            instance
                .rebased(remove_nested_nil(instance.get_base().clone()))
                .into(),
        ),
        LuaType::Union(union) => {
            LuaType::from_vec(union.types().filter(|typ| !typ.is_nil()).cloned().collect())
        }
        _ => typ,
    }
}

fn infer_wrapped_setmetatable_call(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    call_expr: &LuaCallExpr,
    call_expr_type: &LuaType,
    infer_guard: &InferGuardRef,
    args_count: Option<usize>,
) -> Option<InferCallFuncResult> {
    match call_expr_type {
        LuaType::Table | LuaType::TableConst(_) | LuaType::Instance(_) => {}
        _ => return None,
    }

    let (_, target_expr) = wrapped_callable_target_expr(db, cache, call_expr.get_prefix_expr()?)?;
    let target_type =
        normalize_wrapped_callable_target_type(db, infer_expr(db, cache, target_expr).ok()?);
    Some(infer_call_expr_func(
        db,
        cache,
        call_expr.clone(),
        target_type,
        infer_guard,
        args_count,
    ))
}

fn wrapped_callable_target_expr(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    prefix_expr: LuaExpr,
) -> Option<(LuaSemanticDeclId, LuaExpr)> {
    let semantic_decl = infer_expr_semantic_decl(
        db,
        cache,
        prefix_expr,
        SemanticDeclGuard::default(),
        SemanticDeclLevel::default(),
    )?;
    let target_expr = get_wrapped_callable_target_expr(db, semantic_decl.clone())?;
    Some((semantic_decl, target_expr))
}

fn normalize_wrapped_callable_target_type(db: &DbIndex, target_type: LuaType) -> LuaType {
    match target_type {
        LuaType::Signature(signature_id) => db
            .get_signature_index()
            .get(&signature_id)
            .map(|signature| {
                if signature.has_special_call_params() {
                    LuaType::Signature(signature_id)
                } else {
                    LuaType::DocFunction(signature.to_call_operator_func_type())
                }
            })
            .unwrap_or(LuaType::Signature(signature_id)),
        other => other,
    }
}

fn wrapped_setmetatable_fallback_would_help(func_ty: &LuaFunctionType) -> bool {
    matches!(func_ty.get_ret(), LuaType::Unknown | LuaType::Nil) || func_ty.get_ret().contain_tpl()
}

fn should_prefer_signature_for_call(
    db: &DbIndex,
    signature_id: LuaSignatureId,
    call_expr_type: &LuaType,
) -> bool {
    if matches!(call_expr_type, LuaType::Signature(current) if *current == signature_id) {
        return false;
    }

    db.get_signature_index()
        .get(&signature_id)
        .is_some_and(|signature| match call_expr_type {
            LuaType::DocFunction(func) => {
                let missing_optional_default = signature
                    .get_param_optional_flags()
                    .into_iter()
                    .enumerate()
                    .any(|(idx, is_optional)| is_optional && !func.is_param_optional(idx));
                let richer_return =
                    func.get_ret().is_unknown() && !signature.get_return_type().is_unknown();

                missing_optional_default
                    || richer_return
                    || !signature.overloads().is_empty()
                    || !signature.out_params().is_empty()
                    || !signature.nil_return_guard_params().is_empty()
                    || (signature.direct_param_return_alias().is_some()
                        || signature.class_name_param_return_alias().is_some()
                        || signature.instance_return_alias().is_some())
                    || !signature.falsy_param_nil_free_return_slots().is_empty()
                    || !signature.falsy_param_return_aliases().is_empty()
            }
            _ => false,
        })
}

pub(crate) fn get_prefix_expr_signature_id(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    call_expr: &LuaCallExpr,
) -> Option<LuaSignatureId> {
    let mut prefix_expr = call_expr.get_prefix_expr()?;
    while let LuaExpr::ParenExpr(paren_expr) = prefix_expr {
        prefix_expr = paren_expr.get_expr()?;
    }
    if let LuaExpr::NameExpr(name_expr) = &prefix_expr
        && let Some(signature_id) =
            local_name_closure_signature_id(db, cache.get_file_id(), name_expr)
    {
        return Some(signature_id);
    }
    let semantic_decl = infer_expr_semantic_decl(
        db,
        cache,
        prefix_expr,
        SemanticDeclGuard::default(),
        SemanticDeclLevel::default(),
    )?;
    semantic_decl_signature_id(db, semantic_decl)
}

fn infer_tpl_ref_call(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    call_expr: LuaCallExpr,
    call_expr_type: &LuaType,
    infer_guard: &InferGuardRef,
    args_count: Option<usize>,
) -> InferCallFuncResult {
    let prefix_expr = call_expr.get_prefix_expr().ok_or(InferFailReason::None)?;
    let extend_type = get_tpl_ref_extend_type(db, cache, call_expr_type, prefix_expr, 0)
        .ok_or(InferFailReason::None)?;
    if &extend_type == call_expr_type {
        return Err(InferFailReason::None);
    }
    infer_call_expr_func(db, cache, call_expr, extend_type, infer_guard, args_count)
}

fn infer_doc_function(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    func: &Arc<LuaFunctionType>,
    call_expr: LuaCallExpr,
    _: Option<usize>,
    prefix_signature_id: Option<LuaSignatureId>,
) -> InferCallFuncResult {
    if func.contain_tpl() {
        let instantiation =
            instantiate_func_generic_with_bindings(db, cache, func, call_expr.clone())?;
        cache.record_generic_call_bindings(call_expr.get_syntax_id(), instantiation.bindings);
        return Ok(declared_definition_return(
            db,
            prefix_signature_id,
            Arc::new(instantiation.function),
        ));
    }

    // Handle self-type substitution for functions with SelfInfer in return type
    // (e.g., tableof<self>). This covers cases like `local getTable = Entity.GetTable; getTable(self)`
    if func.contain_self() {
        let self_type = infer_call_self_type(db, cache, &call_expr, func);
        if let Some(self_type) = self_type {
            let mut substitutor = crate::semantic::generic::TypeSubstitutor::new();
            substitutor.add_self_type(self_type);
            if let LuaType::DocFunction(f) = instantiate_doc_function(db, func, &substitutor) {
                return Ok(f);
            }
        }
    }

    if let Some(signature_id) = prefix_signature_id
        && let Some(signature) = db.get_signature_index().get_called(&signature_id)
        && ((signature.direct_param_return_alias().is_some()
            || signature.class_name_param_return_alias().is_some())
            || !signature.falsy_param_nil_free_return_slots().is_empty()
            || !signature.falsy_param_return_aliases().is_empty())
    {
        let specialized =
            specialize_return_aliases_for_call(db, cache, signature, func, &call_expr);
        return Ok(specialize_falsy_param_returns_for_call(
            db,
            cache,
            signature,
            specialized.as_ref().unwrap_or(func),
            &call_expr,
        ));
    }

    if let Some(registered_convar_type) =
        get_registered_convar_type_at_call(db, cache, prefix_signature_id, &call_expr, func)
    {
        return Ok(Arc::new(
            LuaFunctionType::new(
                func.get_async_state(),
                func.is_colon_define(),
                func.is_variadic(),
                func.get_params().to_vec(),
                registered_convar_type,
            )
            .with_optional_params(func.get_optional_params().to_vec()),
        ));
    }

    Ok(func.clone())
}

fn get_registered_convar_type_at_call(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    signature_id: Option<LuaSignatureId>,
    call_expr: &LuaCallExpr,
    func: &LuaFunctionType,
) -> Option<LuaType> {
    if !is_getconvar_reference_call(db, signature_id, call_expr) {
        return None;
    }
    get_registered_convar_type_for_verified_call(db, cache, call_expr, func)
}

fn get_registered_convar_type_at_signature_call(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    signature: CalledSignature<'_>,
    call_expr: &LuaCallExpr,
    func: &LuaFunctionType,
) -> Option<LuaType> {
    if !is_getconvar_reference_signature_call(db, signature, call_expr) {
        return None;
    }
    get_registered_convar_type_for_verified_call(db, cache, call_expr, func)
}

fn get_registered_convar_type_for_verified_call(
    db: &DbIndex,
    cache: &LuaInferCache,
    call_expr: &LuaCallExpr,
    func: &LuaFunctionType,
) -> Option<LuaType> {
    if !db.get_emmyrc().gmod.enabled || !func.get_ret().is_nullable() {
        return None;
    }
    let convar_name = crate::ast_util::literal_string_arg_value(call_expr, 0)?;
    let convar_name = convar_name.trim();
    if convar_name.is_empty() {
        return None;
    }

    let call_file_id = cache.get_file_id();
    let call_offset = call_expr.get_range().start();
    let call_state = db
        .get_gmod_infer_index()
        .get_state_mask_at_offset(&call_file_id, call_offset);

    db.get_gmod_infer_index()
        .get_system_aggregate()
        .convar_registrations(convar_name)
        .iter()
        .any(|registration| {
            convar_registration_is_load_available(db, call_file_id, call_offset, registration)
                && convar_registration_state_is_compatible(
                    db,
                    call_state,
                    registration.file_id,
                    registration.name_range.start(),
                    registration.convar_kind,
                )
        })
        .then(|| remove_nil_from_type(func.get_ret().clone()))
}

fn is_getconvar_reference_signature_call(
    db: &DbIndex,
    signature: CalledSignature<'_>,
    call_expr: &LuaCallExpr,
) -> bool {
    let Some(prefix_expr) = call_expr.get_prefix_expr() else {
        return false;
    };
    if prefix_expr.syntax().text() != "GetConVar" {
        return false;
    }
    if signature
        .with_params()
        .call_arg_roles_for_param(0)
        .iter()
        .any(|role| {
            role.is_direct_arg()
                && role.domain == GMOD_DOMAIN_CONVAR
                && role.role == GMOD_ROLE_REFERENCE
        })
    {
        return true;
    }
    db.get_vfs()
        .get_file_path(&signature.id().get_file_id())
        .and_then(|path| path.to_str())
        .map(|path| path.replace('\\', "/"))
        .is_some_and(|path| path.ends_with("/lua/includes/util.lua"))
}

fn is_getconvar_reference_call(
    db: &DbIndex,
    signature_id: Option<LuaSignatureId>,
    call_expr: &LuaCallExpr,
) -> bool {
    let Some(signature_id) = signature_id else {
        return false;
    };
    let Some(signature) = db.get_signature_index().get_called(&signature_id) else {
        return false;
    };
    is_getconvar_reference_signature_call(db, signature, call_expr)
}

fn convar_registration_is_load_available(
    db: &DbIndex,
    call_file_id: crate::FileId,
    call_offset: rowan::TextSize,
    registration: &crate::GmodSystemRegistration,
) -> bool {
    if db
        .get_gmod_load_index()
        .get_file_info(&registration.file_id)
        .is_some_and(|load_info| load_info.shadowed_by.is_some())
    {
        return false;
    }

    if registration.file_id == call_file_id {
        return registration.name_range.start() < call_offset;
    }

    let mut pending = vec![call_file_id];
    let mut visited = rustc_hash::FxHashSet::default();
    while let Some(file_id) = pending.pop() {
        if !visited.insert(file_id) {
            continue;
        }
        let Some(load_info) = db.get_gmod_load_index().get_file_info(&file_id) else {
            continue;
        };
        for edge in &load_info.incoming_edges {
            if edge.source_file_id == registration.file_id && load_edge_executes_target(edge.kind) {
                if edge
                    .range
                    .is_some_and(|range| registration.name_range.start() < range.start())
                {
                    return true;
                }
            }
            if load_edge_executes_target(edge.kind) {
                pending.push(edge.source_file_id);
            }
        }
    }
    false
}

fn convar_registration_state_is_compatible(
    db: &DbIndex,
    call_state: GmodStateMask,
    registration_file_id: crate::FileId,
    registration_offset: rowan::TextSize,
    convar_kind: Option<GmodConVarKind>,
) -> bool {
    let registration_state = db
        .get_gmod_infer_index()
        .get_state_mask_at_offset(&registration_file_id, registration_offset);
    if !crate::GmodInferIndex::are_state_masks_compatible(call_state, registration_state) {
        return false;
    }
    match convar_kind {
        Some(GmodConVarKind::Client) => {
            !call_state.intersects(GmodStateMask::SERVER)
                && call_state.is_compatible_with(GmodStateMask::CLIENT.union(GmodStateMask::MENU))
        }
        _ => registration_state.is_compatible_with(call_state),
    }
}

fn load_edge_executes_target(kind: GmodLoadEdgeKind) -> bool {
    matches!(
        kind,
        GmodLoadEdgeKind::Include
            | GmodLoadEdgeKind::IncludeCS
            | GmodLoadEdgeKind::Require
            | GmodLoadEdgeKind::WrapperInclude
            | GmodLoadEdgeKind::DynamicInclude
    )
}

fn infer_generic_doc_function_union(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    union: &LuaUnionType,
    call_expr: LuaCallExpr,
    args_count: Option<usize>,
) -> InferCallFuncResult {
    let overloads = union
        .types()
        .filter_map(|typ| match typ {
            LuaType::DocFunction(f) => Some(f.clone()),
            _ => None,
        })
        .collect::<Vec<_>>();

    resolve_signature(db, cache, overloads, call_expr.clone(), false, args_count)
}

fn infer_signature_doc_function(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    signature_id: LuaSignatureId,
    call_expr: LuaCallExpr,
    args_count: Option<usize>,
) -> InferCallFuncResult {
    let signature = db
        .get_signature_index()
        .get_called(&signature_id)
        .ok_or(InferFailReason::None)?;
    if !signature.is_resolve_return() {
        return Err(InferFailReason::UnResolveSignatureReturn(signature_id));
    }
    let is_generic = signature_is_generic(db, cache, signature, &call_expr).unwrap_or(false);
    let overloads = signature.overloads();
    if overloads.is_empty() {
        let mut fake_doc_function = signature.function();
        if is_generic {
            signature.with_params();
            let instantiation = instantiate_func_generic_with_bindings(
                db,
                cache,
                &fake_doc_function,
                call_expr.clone(),
            )?;
            cache.record_generic_call_bindings(call_expr.get_syntax_id(), instantiation.bindings);
            fake_doc_function = instantiation.function;
        }

        let fake_doc_function =
            apply_signature_return_kinds_to_function(signature.return_docs(), fake_doc_function);
        let fake_doc_function =
            declared_definition_return(db, Some(signature_id), fake_doc_function);
        let fake_doc_function = specialize_nil_guarded_return_for_call(
            db,
            cache,
            signature,
            &fake_doc_function,
            &call_expr,
        );
        let fake_doc_function = specialize_falsy_param_returns_for_call(
            db,
            cache,
            signature,
            &fake_doc_function,
            &call_expr,
        );
        let fake_doc_function = specialize_return_aliases_for_call(
            db,
            cache,
            signature,
            fake_doc_function.as_ref(),
            &call_expr,
        )
        .unwrap_or(fake_doc_function);
        if let Some(ret) = infer_gmod_table_inherit::infer_inherit_result(
            db,
            cache,
            signature,
            fake_doc_function.as_ref(),
            &call_expr,
        ) {
            return Ok(Arc::new(fake_doc_function.as_ref().clone().with_ret(ret)));
        }
        Ok(specialize_registered_convar_return_for_call(
            db,
            cache,
            signature,
            fake_doc_function,
            &call_expr,
        ))
    } else {
        signature.with_params();
        let mut new_overloads = overloads.to_vec();
        new_overloads.push(apply_signature_return_kinds_to_function(
            signature.return_docs(),
            signature.function(),
        ));

        let main_idx = new_overloads.len() - 1;
        let (resolved, _) = crate::semantic::overload_resolve::resolve_signature_with_index(
            db,
            cache,
            new_overloads,
            Some(main_idx),
            call_expr.clone(),
            is_generic,
            args_count,
        )?;
        let resolved =
            specialize_nil_guarded_return_for_call(db, cache, signature, &resolved, &call_expr);
        let resolved =
            specialize_falsy_param_returns_for_call(db, cache, signature, &resolved, &call_expr);
        let resolved =
            specialize_return_aliases_for_call(db, cache, signature, resolved.as_ref(), &call_expr)
                .unwrap_or(resolved);
        Ok(specialize_registered_convar_return_for_call(
            db, cache, signature, resolved, &call_expr,
        ))
    }
}

pub(crate) fn signature_call_selects_declared_overload(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    signature_id: LuaSignatureId,
    call_expr: LuaCallExpr,
) -> bool {
    let Some(signature) = db.get_signature_index().get_called(&signature_id) else {
        return false;
    };
    if signature.overloads().is_empty() || !signature.is_resolve_return() {
        return false;
    }
    let is_generic = signature_is_generic(db, cache, signature, &call_expr).unwrap_or(false);
    let declared_overload_count = signature.overloads().len();
    let mut candidates = signature.overloads().to_vec();
    signature.with_params();
    candidates.push(Arc::new(signature.function()));
    crate::semantic::overload_resolve::resolve_signature_with_index(
        db,
        cache,
        candidates,
        Some(declared_overload_count),
        call_expr,
        is_generic,
        None,
    )
    .is_ok_and(|(_, selected_idx)| selected_idx < declared_overload_count)
}

/// Returns what the callee the class name is forwarded to returns for the
/// caller's class name, resolved as a direct call of that callee would be: its
/// declared return instantiated, return kinds applied and refined like a
/// direct call's.
fn specialize_class_name_param_return_alias_for_call(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    signature: CalledSignature<'_>,
    func_ty: &LuaFunctionType,
    call_expr: &LuaCallExpr,
) -> Option<Arc<LuaFunctionType>> {
    let alias = signature.class_name_param_return_alias()?;
    let args = call_expr
        .get_args_list()
        .map(|args| args.get_args().collect::<Vec<_>>())
        .unwrap_or_default();
    let class_names = alias
        .forwarded
        .iter()
        .filter_map(|(param_idx, arg_idx, prefix)| {
            let arg = call_arg_for_param(call_expr, func_ty, &args, *param_idx)?;
            let class_name = match resolve_class_name_string_from_arg(db, cache, &arg) {
                Some(name) => {
                    LuaType::StringConst(smol_str::SmolStr::new(format!("{prefix}{name}")).into())
                }
                None => {
                    let known = crate::semantic::literal_name_prefix(&arg).unwrap_or_default();
                    crate::semantic::prefixed_panel_name_type(db, &format!("{prefix}{known}"))?
                }
            };
            Some((*arg_idx, class_name))
        })
        .collect::<Vec<_>>();
    if class_names.is_empty() {
        return None;
    }
    let wrapper_file = signature.id().get_file_id();
    let wrapper_start = signature.id().get_position();
    let root = db
        .get_vfs()
        .syntax_tree_around(&wrapper_file, TextRange::empty(wrapper_start))?
        .get_red_root();
    let call_at = |range: TextRange| {
        let range = range + wrapper_start;
        root.token_at_offset(range.start())
            .right_biased()?
            .parent_ancestors()
            .find_map(LuaCallExpr::cast)
            .filter(|call| call.get_range() == range)
    };
    let create_call = call_at(alias.create_call)?;
    let receiver_call = match alias.receiver_call {
        Some(range) => Some(call_at(range)?),
        None => None,
    };

    let mut foreign_cache = (wrapper_file != cache.get_file_id())
        .then(|| LuaInferCache::new(wrapper_file, cache.get_config().clone()));
    if let Some(receiver_call) = receiver_call {
        let method_id = get_prefix_expr_signature_id(
            db,
            foreign_cache.as_mut().unwrap_or(&mut *cache),
            &receiver_call,
        )?;
        if !db
            .get_signature_index()
            .get_called(&method_id)?
            .returns_receiver()
        {
            return None;
        }
    }
    let create_function = create_call.get_prefix_expr()?;
    let callee = infer_expr(
        db,
        foreign_cache.as_mut().unwrap_or(&mut *cache),
        create_function.clone(),
    )
    .ok()?;
    let (callee, class_param_type, class_name) = callee_signature_ids(&callee)
        .into_iter()
        .find_map(|callee_id| {
            let callee = db.get_signature_index().get(&callee_id)?;
            class_names.iter().find_map(|(arg_idx, class_name)| {
                let class_param_type =
                    callee.str_tpl_param_for_call_arg(create_call.is_colon_call(), *arg_idx)?;
                let names_class = matches!(class_name, LuaType::StringConst(_))
                    || check_vgui_panel_ref_role(
                        db,
                        foreign_cache.as_mut().unwrap_or(&mut *cache),
                        &create_function,
                        *arg_idx,
                        create_call.is_colon_call(),
                    );
                names_class.then(|| (callee, class_param_type.clone(), class_name.clone()))
            })
        })?;

    let mut substitutor = TypeSubstitutor::new();
    let mut context = TplContext {
        db,
        cache: foreign_cache.as_mut().unwrap_or(&mut *cache),
        substitutor: &mut substitutor,
        call_expr: None,
        source_range: create_call.get_range(),
    };
    tpl_pattern_match(&mut context, &class_param_type, &class_name).ok()?;
    let return_type = instantiate_type_generic(db, &callee.get_return_type(), &substitutor);
    if return_type.contain_tpl() {
        return None;
    }
    let return_type = apply_signature_return_kinds(&callee.return_docs, return_type);
    let return_type = refine_known_vgui_panel_return(
        db,
        foreign_cache.as_mut().unwrap_or(&mut *cache),
        return_type,
        &create_call,
    );

    let return_type = match return_type {
        LuaType::Instance(instance) if instance.get_kind() == LuaInstanceKind::Made => {
            per_call_instance(
                cache,
                call_expr,
                instance.get_base().clone(),
                LuaInstanceKind::Made,
            )
        }
        other => other,
    };

    Some(Arc::new(
        LuaFunctionType::new(
            func_ty.get_async_state(),
            func_ty.is_colon_define(),
            func_ty.is_variadic(),
            func_ty.get_params().to_vec(),
            return_type,
        )
        .with_optional_params(func_ty.get_optional_params().to_vec()),
    ))
}

/// Resolve a classname argument to a concrete string. Supports string literals
/// and already-inferred string constants (including flow-narrowed defaults).
fn resolve_class_name_string_from_arg(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    arg: &LuaExpr,
) -> Option<String> {
    if let LuaExpr::LiteralExpr(lit) = arg
        && let Some(glua_parser::LuaLiteralToken::String(s)) = lit.get_literal()
    {
        return Some(s.get_value());
    }

    let ty = infer_expr(db, cache, arg.clone()).ok()?;
    match ty {
        LuaType::StringConst(s) | LuaType::DocStringConst(s) => Some(s.as_str().to_string()),
        _ => None,
    }
}

fn specialize_return_aliases_for_call(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    signature: CalledSignature<'_>,
    func_ty: &LuaFunctionType,
    call_expr: &LuaCallExpr,
) -> Option<Arc<LuaFunctionType>> {
    specialize_direct_param_return_alias_for_call(db, cache, signature, func_ty, call_expr)
        .or_else(|| {
            specialize_class_name_param_return_alias_for_call(
                db, cache, signature, func_ty, call_expr,
            )
        })
        .or_else(|| {
            specialize_instance_return_alias_for_call(db, cache, signature, func_ty, call_expr)
        })
        .or_else(|| restore_definition_through_return_alias(db, cache, func_ty, call_expr))
}

fn specialize_instance_return_alias_for_call(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    signature: CalledSignature<'_>,
    func_ty: &LuaFunctionType,
    call_expr: &LuaCallExpr,
) -> Option<Arc<LuaFunctionType>> {
    let args = call_expr
        .get_args_list()
        .map(|args| args.get_args().collect::<Vec<_>>())
        .unwrap_or_default();
    let instance = infer_instance_made_by(db, cache, signature, call_expr, |param| {
        call_arg_for_dot_param(call_expr, &args, param)
    })?;
    Some(Arc::new(
        LuaFunctionType::new(
            func_ty.get_async_state(),
            func_ty.is_colon_define(),
            func_ty.is_variadic(),
            func_ty.get_params().to_vec(),
            instance,
        )
        .with_optional_params(func_ty.get_optional_params().to_vec()),
    ))
}

fn call_arg_for_dot_param(
    call_expr: &LuaCallExpr,
    args: &[LuaExpr],
    param: usize,
) -> Option<LuaExpr> {
    if !call_expr.is_colon_call() {
        return args.get(param).cloned();
    }
    match param.checked_sub(1) {
        Some(idx) => args.get(idx).cloned(),
        None => match call_expr.get_prefix_expr()? {
            LuaExpr::IndexExpr(index_expr) => index_expr.get_prefix_expr(),
            _ => None,
        },
    }
}

fn infer_instance_made_by(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    signature: CalledSignature<'_>,
    call_expr: &LuaCallExpr,
    arg: impl Fn(usize) -> Option<LuaExpr>,
) -> Option<LuaType> {
    use crate::db_index::LuaInstanceMetatable;

    let signature_id = signature.id();
    let alias = signature.instance_return_alias()?;
    let (named, alias, signature_id, positional_params) = match &alias.metatable {
        LuaInstanceMetatable::Param(param) => (arg(*param)?, alias, signature_id, usize::MAX),
        LuaInstanceMetatable::Upvalue {
            table_offset,
            table_len,
        } => {
            let through = called_through(call_expr)?;
            if !is_per_call_copy_of(db, cache, signature_id, *table_offset, *table_len, &through) {
                return None;
            }
            (through, alias, signature_id, usize::MAX)
        }
        LuaInstanceMetatable::MadeBy {
            param,
            method,
            is_colon,
            positional_params,
        } => {
            let receiver = arg(*param)?;
            let receiver_ty = infer_expr(db, cache, receiver.clone()).ok()?;
            let key = crate::LuaMemberKey::Name(method.clone().into());
            let members =
                crate::semantic::member::find_members_with_key(db, &receiver_ty, key, true)?;
            let callee_id = members.iter().find_map(|member| {
                let ids = callee_signature_ids(&member.typ);
                (ids.len() == 1).then(|| ids[0])
            })?;
            let callee_alias = db
                .get_signature_index()
                .get_called(&callee_id)?
                .instance_return_alias()?;
            let makes_receiver = match &callee_alias.metatable {
                LuaInstanceMetatable::Upvalue {
                    table_offset,
                    table_len,
                } => {
                    is_per_call_copy_of(db, cache, callee_id, *table_offset, *table_len, &receiver)
                }
                LuaInstanceMetatable::Param(0) => *is_colon,
                _ => false,
            };
            if !makes_receiver {
                return None;
            }
            (receiver, callee_alias, callee_id, *positional_params)
        }
    };
    let index = if alias.index_is_metatable_field {
        infer_expr(db, cache, named).ok()?
    } else {
        infer_metatable_index_of(db, cache, named)?
    };
    let table = alias.table.map(|table| {
        InFiled::new(
            signature_id.get_file_id(),
            table + signature_id.get_position(),
        )
    });
    infer_instance_on_index(
        db,
        cache,
        call_expr,
        index,
        table,
        !alias.field_params.is_empty()
            && alias
                .field_params
                .iter()
                .all(|(_, param)| *param < positional_params),
    )
}

fn called_through(call_expr: &LuaCallExpr) -> Option<LuaExpr> {
    match call_expr.get_prefix_expr()? {
        LuaExpr::IndexExpr(callee) => callee.get_prefix_expr(),
        prefix => Some(prefix),
    }
}

fn is_per_call_copy_of(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    signature_id: LuaSignatureId,
    table_offset: i64,
    table_len: u32,
    expr: &LuaExpr,
) -> bool {
    let start = u32::try_from(u32::from(signature_id.get_position()) as i64 + table_offset).ok();
    let Some(start) = start else {
        return false;
    };
    let constructor = InFiled::new(
        signature_id.get_file_id(),
        TextRange::at(
            rowan::TextSize::from(start),
            rowan::TextSize::from(table_len),
        ),
    );
    let Ok(mut current) = infer_expr(db, cache, expr.clone()) else {
        return false;
    };
    while let LuaType::Instance(instance) = current {
        if instance.get_kind() != LuaInstanceKind::Shared
            && instance.get_base() == &LuaType::TableConst(constructor.clone())
        {
            return true;
        }
        current = instance.get_base().clone();
    }
    false
}

/// Gives back the definition a declared pass-through was handed.
///
/// Binding a template parameter turns `Def(X)` into `Ref(X)`, so that a generic
/// function cannot claim to define the class it was merely given. A function
/// annotated `@[return_alias(n)]` says it returns argument `n` itself, and
/// `assert(FindMetaTable("Panel"))` is the shape that needs it: without this the
/// methods written on the result extend nothing, because only a `Def` does.
///
/// Only the exact `Ref(X)` -> `Def(X)` step is restored, so a return the
/// annotation transformed — `std.NotNull<T>` dropping `nil`, say — keeps its
/// transformation.
fn restore_definition_through_return_alias(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    func_ty: &LuaFunctionType,
    call_expr: &LuaCallExpr,
) -> Option<Arc<LuaFunctionType>> {
    // The alias may be the whole return or, where the function also passes the
    // rest of its arguments back, the first of several.
    let returned_id = match func_ty.get_ret() {
        LuaType::Ref(returned_id) => returned_id.clone(),
        LuaType::Variadic(variadic) => match variadic.get_type(0) {
            Some(LuaType::Ref(returned_id)) => returned_id.clone(),
            _ => return None,
        },
        _ => return None,
    };
    let signature_id = get_prefix_expr_signature_id(db, cache, call_expr)?;
    let attribute =
        crate::db_index::find_signature_attribute_use(db, signature_id, "return_alias")?;
    let param = attribute
        .get_param_by_name("param")
        .or_else(|| attribute.args.first().and_then(|(_, typ)| typ.as_ref()))?;
    let (LuaType::IntegerConst(param_idx) | LuaType::DocIntegerConst(param_idx)) = param else {
        return None;
    };
    let param_idx = usize::try_from(*param_idx).ok()?;
    let args = call_expr
        .get_args_list()
        .map(|args| args.get_args().collect::<Vec<_>>())
        .unwrap_or_default();
    let arg = call_arg_for_param(call_expr, func_ty, &args, param_idx)?;
    let LuaType::Def(arg_id) = infer_expr(db, cache, arg).ok()? else {
        return None;
    };
    if arg_id != returned_id {
        return None;
    }

    let restored = match func_ty.get_ret() {
        LuaType::Variadic(variadic) => match std::ops::Deref::deref(variadic) {
            VariadicType::Multi(slots) => {
                let mut slots = slots.clone();
                *slots.first_mut()? = LuaType::Def(arg_id);
                LuaType::Variadic(VariadicType::Multi(slots).into())
            }
            VariadicType::Base(_) => return None,
        },
        _ => LuaType::Def(arg_id),
    };

    Some(Arc::new(
        LuaFunctionType::new(
            func_ty.get_async_state(),
            func_ty.is_colon_define(),
            func_ty.is_variadic(),
            func_ty.get_params().to_vec(),
            restored,
        )
        .with_optional_params(func_ty.get_optional_params().to_vec()),
    ))
}

fn specialize_direct_param_return_alias_for_call(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    signature: CalledSignature<'_>,
    func_ty: &LuaFunctionType,
    call_expr: &LuaCallExpr,
) -> Option<Arc<LuaFunctionType>> {
    let param_idx = signature.direct_param_return_alias()?;
    let args = call_expr
        .get_args_list()
        .map(|args| args.get_args().collect::<Vec<_>>())
        .unwrap_or_default();
    let arg = call_arg_for_param(call_expr, func_ty, &args, param_idx)?;
    let Ok(return_type) = infer_expr(db, cache, arg) else {
        return None;
    };
    let return_type = match return_type {
        LuaType::Variadic(variadic) => variadic.get_type(0).cloned().unwrap_or(LuaType::Nil),
        typ => typ,
    };
    if direct_param_alias_type_is_uninformative(&return_type) || &return_type == func_ty.get_ret() {
        return None;
    }

    Some(Arc::new(
        LuaFunctionType::new(
            func_ty.get_async_state(),
            func_ty.is_colon_define(),
            func_ty.is_variadic(),
            func_ty.get_params().to_vec(),
            return_type,
        )
        .with_optional_params(func_ty.get_optional_params().to_vec()),
    ))
}

fn direct_param_alias_type_is_uninformative(typ: &LuaType) -> bool {
    match typ {
        LuaType::Any | LuaType::Unknown => true,
        LuaType::Union(union) => {
            let mut saw_opaque = false;
            for component in union.types() {
                if matches!(component, LuaType::Any | LuaType::Unknown) {
                    saw_opaque = true;
                } else if !component.is_nil() {
                    return false;
                }
            }
            saw_opaque
        }
        LuaType::MultiLineUnion(union) => {
            let mut saw_opaque = false;
            for (component, _) in union.get_unions() {
                if matches!(component, LuaType::Any | LuaType::Unknown) {
                    saw_opaque = true;
                } else if !component.is_nil() {
                    return false;
                }
            }
            saw_opaque
        }
        _ => false,
    }
}

fn specialize_registered_convar_return_for_call(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    signature: CalledSignature<'_>,
    func: Arc<LuaFunctionType>,
    call_expr: &LuaCallExpr,
) -> Arc<LuaFunctionType> {
    if let Some(registered_convar_type) =
        get_registered_convar_type_at_signature_call(db, cache, signature, call_expr, &func)
    {
        return Arc::new(
            LuaFunctionType::new(
                func.get_async_state(),
                func.is_colon_define(),
                func.is_variadic(),
                func.get_params().to_vec(),
                registered_convar_type,
            )
            .with_optional_params(func.get_optional_params().to_vec()),
        );
    }
    func
}

// A local traversal memo: None marks an active alias or enum. An active
// reference is not proof; completed results are reusable across siblings.
fn nil_guard_arg_is_truthy(
    db: &DbIndex,
    typ: &LuaType,
    checked: &mut FxHashMap<LuaTypeDeclId, Option<bool>>,
) -> bool {
    match typ {
        LuaType::Ref(id) | LuaType::Def(id) => {
            if let Some(result) = checked.get(id) {
                return result.unwrap_or(false);
            }
            let Some(decl) = db.get_type_index().get_type_decl(id) else {
                return false;
            };
            let inner = if decl.is_alias() {
                decl.get_alias_ref().cloned()
            } else {
                decl.get_enum_field_type(db)
                    .or_else(|| decl.get_enum_base().cloned())
            };
            let Some(inner) = inner else {
                return decl.is_class();
            };
            checked.insert(id.clone(), None);
            let truthy = nil_guard_arg_is_truthy(db, &inner, checked);
            checked.insert(id.clone(), Some(truthy));
            truthy
        }
        LuaType::Union(union) => union
            .types()
            .all(|arm| nil_guard_arg_is_truthy(db, arm, checked)),
        LuaType::MultiLineUnion(union) => union
            .get_unions()
            .iter()
            .all(|(arm, _)| nil_guard_arg_is_truthy(db, arm, checked)),
        LuaType::Generic(generic) => db
            .get_type_index()
            .get_type_decl(&generic.get_base_type_id())
            .is_some_and(|decl| decl.is_class()),
        LuaType::Instance(instance) => nil_guard_arg_is_truthy(db, instance.get_base(), checked),
        LuaType::TplRef(_)
        | LuaType::StrTplRef(_)
        | LuaType::ConstTplRef(_)
        | LuaType::Call(_)
        | LuaType::Conditional(_)
        | LuaType::ConditionalInfer(_)
        | LuaType::Mapped(_)
        | LuaType::DocAttribute(_)
        | LuaType::SelfInfer
        | LuaType::Intersection(_)
        | LuaType::ModuleRef(_)
        | LuaType::Variadic(_) => false,
        typ => typ.is_always_truthy(),
    }
}

fn specialize_nil_guarded_return_for_call(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    signature: CalledSignature<'_>,
    func_ty: &Arc<LuaFunctionType>,
    call_expr: &LuaCallExpr,
) -> Arc<LuaFunctionType> {
    if signature.nil_return_guard_params().is_empty() || !func_ty.get_ret().is_nullable() {
        return Arc::clone(func_ty);
    }

    let Some(args) = call_expr.get_args_list() else {
        return Arc::clone(func_ty);
    };
    let args = args.get_args().collect::<Vec<_>>();

    let guard_satisfied = signature.nil_return_guard_params().iter().all(|param_idx| {
        call_arg_for_param(call_expr, func_ty, &args, *param_idx)
            .and_then(|arg| infer_expr(db, cache, arg.clone()).ok())
            .is_some_and(|arg_type| {
                nil_guard_arg_is_truthy(db, &arg_type, &mut FxHashMap::default())
            })
    });

    if !guard_satisfied {
        return Arc::clone(func_ty);
    }

    Arc::new(
        LuaFunctionType::new(
            func_ty.get_async_state(),
            func_ty.is_colon_define(),
            func_ty.is_variadic(),
            func_ty.get_params().to_vec(),
            remove_nil_from_type(func_ty.get_ret().clone()),
        )
        .with_optional_params(func_ty.get_optional_params().to_vec()),
    )
}

fn specialize_falsy_param_returns_for_call(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    signature: CalledSignature<'_>,
    func_ty: &Arc<LuaFunctionType>,
    call_expr: &LuaCallExpr,
) -> Arc<LuaFunctionType> {
    if (signature.falsy_param_nil_free_return_slots().is_empty()
        && signature.falsy_param_return_aliases().is_empty())
        || !func_ty.get_ret().is_nullable()
    {
        return Arc::clone(func_ty);
    }

    let args = call_expr
        .get_args_list()
        .map(|args| args.get_args().collect::<Vec<_>>())
        .unwrap_or_default();
    let mut return_type = func_ty.get_ret().clone();
    let mut changed = false;

    for fact in signature.falsy_param_nil_free_return_slots() {
        let arg = call_arg_for_param(call_expr, func_ty, &args, fact.param_idx);
        if arg_is_omitted_or_always_falsy(db, cache, arg.as_ref()) {
            let old_return_type = return_type.clone();
            let new_return_type = remove_nil_from_return_slot(return_type, fact.return_slot);
            changed |= new_return_type != old_return_type;
            return_type = new_return_type;
        }
    }

    for fact in signature.falsy_param_return_aliases() {
        let falsy_arg = call_arg_for_param(call_expr, func_ty, &args, fact.falsy_param_idx);
        if !arg_is_omitted_or_always_falsy(db, cache, falsy_arg.as_ref()) {
            continue;
        }
        let Some(alias_arg) = call_arg_for_param(call_expr, func_ty, &args, fact.aliased_param_idx)
        else {
            continue;
        };
        if alias_arg_is_not_nil_free_syntax(&alias_arg) {
            continue;
        }
        let Ok(alias_type) = infer_expr(db, cache, alias_arg) else {
            continue;
        };
        if alias_type.is_unknown() || alias_type.is_nullable() {
            continue;
        }
        let old_return_type = return_type.clone();
        let new_return_type = replace_return_slot_with_type(
            return_type,
            fact.return_slot,
            remove_nil_from_type(alias_type),
        );
        changed |= new_return_type != old_return_type;
        return_type = new_return_type;
    }

    if !changed {
        return Arc::clone(func_ty);
    }

    Arc::new(
        LuaFunctionType::new(
            func_ty.get_async_state(),
            func_ty.is_colon_define(),
            func_ty.is_variadic(),
            func_ty.get_params().to_vec(),
            return_type,
        )
        .with_optional_params(func_ty.get_optional_params().to_vec()),
    )
}

fn alias_arg_is_not_nil_free_syntax(arg: &LuaExpr) -> bool {
    matches!(
        arg,
        LuaExpr::BinaryExpr(binary)
            if binary.get_op_token().map(|op| op.get_op()) != Some(BinaryOperator::OpOr)
    )
}

fn replace_return_slot_with_type(t: LuaType, slot: usize, replacement: LuaType) -> LuaType {
    match t {
        LuaType::Variadic(variadic) => match variadic.as_ref() {
            VariadicType::Multi(types) => {
                let mut types = types.clone();
                if let Some(slot_type) = types.get_mut(slot) {
                    *slot_type = replacement;
                }
                LuaType::Variadic(VariadicType::Multi(types).into())
            }
            VariadicType::Base(_) if slot == 0 => {
                LuaType::Variadic(VariadicType::Base(replacement).into())
            }
            _ => LuaType::Variadic(variadic),
        },
        LuaType::Union(union) => LuaType::from_vec(
            union
                .types()
                .map(|typ| replace_return_slot_with_type(typ.clone(), slot, replacement.clone()))
                .collect(),
        ),
        _ if slot == 0 => replacement,
        other => other,
    }
}

fn arg_is_omitted_or_always_falsy(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    arg: Option<&LuaExpr>,
) -> bool {
    let Some(arg) = arg else {
        return true;
    };
    infer_expr(db, cache, arg.clone()).is_ok_and(|typ| typ.is_always_falsy())
}

fn remove_nil_from_return_slot(t: LuaType, slot: usize) -> LuaType {
    match t {
        LuaType::Variadic(variadic) => match variadic.as_ref() {
            VariadicType::Multi(types) => {
                let mut types = types.clone();
                if let Some(slot_type) = types.get_mut(slot) {
                    *slot_type = remove_nil_from_type(slot_type.clone());
                }
                LuaType::Variadic(VariadicType::Multi(types).into())
            }
            VariadicType::Base(base) if slot == 0 => {
                LuaType::Variadic(VariadicType::Base(remove_nil_from_type(base.clone())).into())
            }
            _ => LuaType::Variadic(variadic),
        },
        LuaType::Union(union) => LuaType::from_vec(
            union
                .types()
                .map(|typ| remove_nil_from_return_slot(typ.clone(), slot))
                .collect(),
        ),
        other if slot == 0 => remove_nil_from_type(other),
        other => other,
    }
}

fn call_arg_for_param(
    call_expr: &LuaCallExpr,
    func_ty: &LuaFunctionType,
    args: &[LuaExpr],
    param_idx: usize,
) -> Option<LuaExpr> {
    match (func_ty.is_colon_define(), call_expr.is_colon_call()) {
        (true, false) => args.get(param_idx.checked_add(1)?).cloned(),
        (false, true) if param_idx == 0 => match call_expr.get_prefix_expr()? {
            LuaExpr::IndexExpr(index_expr) => index_expr.get_prefix_expr(),
            _ => None,
        },
        (false, true) => args.get(param_idx.checked_sub(1)?).cloned(),
        _ => args.get(param_idx).cloned(),
    }
}

fn remove_nil_from_type(t: LuaType) -> LuaType {
    match t {
        LuaType::Nil => LuaType::Unknown,
        LuaType::Union(u) => LuaType::from_vec(
            u.types()
                .filter(|it| !matches!(it, LuaType::Nil))
                .cloned()
                .collect(),
        ),
        LuaType::Instance(instance_type) => {
            let new_base = remove_nil_from_type(instance_type.get_base().clone());
            if new_base.is_unknown() {
                LuaType::Unknown
            } else {
                LuaType::Instance(instance_type.rebased(new_base).into())
            }
        }
        _ => t,
    }
}

fn infer_type_doc_function(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    type_id: LuaTypeDeclId,
    call_expr: LuaCallExpr,
    call_expr_type: &LuaType,
    infer_guard: &InferGuardRef,
    args_count: Option<usize>,
) -> InferCallFuncResult {
    infer_guard.check(&type_id)?;
    if let Some((_, origin_type)) = infer_call_alias_origin(db, &type_id, None)? {
        return infer_call_expr_func(
            db,
            cache,
            call_expr,
            origin_type.clone(),
            infer_guard,
            args_count,
        );
    }

    let operator_index = db.get_operator_index();
    let Some(operator_ids) =
        operator_index.get_operators(&type_id.clone().into(), LuaOperatorMetaMethod::Call)
    else {
        return infer_owner_call_metamethod_func(
            db,
            &LuaMemberOwner::Type(type_id.clone()),
            Some(InFiled::new(cache.get_file_id(), call_expr.get_position())),
        )
        .unwrap_or(Err(InferFailReason::UnResolveOperatorCall));
    };
    let mut overloads = Vec::new();
    for overload_id in operator_ids {
        let operator = operator_index
            .get_operator(overload_id)
            .ok_or(InferFailReason::None)?;
        let func = operator.get_operator_func(db);
        match func {
            LuaType::DocFunction(f) => {
                if f.contain_self() {
                    let mut substitutor = TypeSubstitutor::new();
                    let self_type = build_self_type(db, call_expr_type);
                    substitutor.add_self_type(self_type);
                    if let LuaType::DocFunction(f) = instantiate_doc_function(db, &f, &substitutor)
                    {
                        overloads.push(f);
                    }
                } else if f.contain_tpl() {
                    let result = instantiate_func_generic(db, cache, &f, call_expr.clone())?;
                    overloads.push(Arc::new(result));
                } else {
                    overloads.push(f.clone());
                }
            }
            LuaType::Signature(signature_id) => {
                let signature = db
                    .get_signature_index()
                    .get(&signature_id)
                    .ok_or(InferFailReason::None)?;
                if !signature.is_resolve_return() {
                    return Err(InferFailReason::UnResolveSignatureReturn(signature_id));
                }

                overloads.push(apply_signature_return_kinds_to_function(
                    &signature.return_docs,
                    Arc::unwrap_or_clone(signature.to_call_operator_func_type()),
                ));
            }
            _ => {}
        }
    }

    resolve_signature(db, cache, overloads, call_expr.clone(), false, args_count)
}

fn infer_generic_type_doc_function(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    generic: &LuaGenericType,
    call_expr: LuaCallExpr,
    infer_guard: &InferGuardRef,
    args_count: Option<usize>,
) -> InferCallFuncResult {
    let type_id = generic.get_base_type_id();
    infer_guard.check(&type_id)?;
    let generic_params = generic.get_params();
    let substitutor = TypeSubstitutor::from_type_array(generic_params.clone());

    if let Some((_, origin_type)) = infer_call_alias_origin(db, &type_id, Some(&substitutor))? {
        return infer_call_expr_func(
            db,
            cache,
            call_expr,
            origin_type.clone(),
            infer_guard,
            args_count,
        );
    }

    let operator_index = db.get_operator_index();
    let operator_ids = operator_index
        .get_operators(&type_id.into(), LuaOperatorMetaMethod::Call)
        .ok_or(InferFailReason::None)?;
    let mut overloads = Vec::new();
    for overload_id in operator_ids {
        let operator = operator_index
            .get_operator(overload_id)
            .ok_or(InferFailReason::None)?;
        let func = operator.get_operator_func(db);
        match func {
            LuaType::DocFunction(_) => {
                let new_f = instantiate_type_generic(db, &func, &substitutor);
                if let LuaType::DocFunction(f) = new_f {
                    overloads.push(f.clone());
                }
            }
            LuaType::Signature(signature_id) => {
                let signature = db
                    .get_signature_index()
                    .get(&signature_id)
                    .ok_or(InferFailReason::None)?;
                if !signature.is_resolve_return() {
                    return Err(InferFailReason::UnResolveSignatureReturn(signature_id));
                }

                let typ = LuaType::DocFunction(signature.to_call_operator_func_type());
                let new_f = instantiate_type_generic(db, &typ, &substitutor);
                if let LuaType::DocFunction(f) = new_f {
                    overloads.push(apply_signature_return_kinds_to_function(
                        &signature.return_docs,
                        Arc::unwrap_or_clone(f),
                    ));
                }
                // todo: support overload?
            }
            _ => {}
        }
    }

    resolve_signature(db, cache, overloads, call_expr.clone(), false, args_count)
}

pub(crate) fn infer_instance_type_doc_function(
    db: &DbIndex,
    instance: &LuaInstanceType,
) -> InferCallFuncResult {
    infer_instance_type_call_func_inner(db, None, instance)
}

fn infer_instance_type_call_func(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    call_expr: &LuaCallExpr,
    instance: &LuaInstanceType,
) -> InferCallFuncResult {
    infer_instance_type_call_func_inner(db, Some((cache, call_expr)), instance)
}

fn infer_instance_type_call_func_inner(
    db: &DbIndex,
    mut call_ctx: Option<(&mut LuaInferCache, &LuaCallExpr)>,
    instance: &LuaInstanceType,
) -> InferCallFuncResult {
    let direct = match &mut call_ctx {
        Some((cache, call_expr)) => infer_table_type_call_func_inner(
            db,
            Some((cache, call_expr)),
            instance.get_range().clone(),
        ),
        None => infer_table_type_call_func_inner(db, None, instance.get_range().clone()),
    };
    match direct {
        Ok(func) => return Ok(func),
        Err(InferFailReason::None) => {}
        Err(err) => return Err(err),
    }

    let base = instance.get_base();
    let base_table = match &base {
        LuaType::TableConst(meta_table) => meta_table.clone(),
        LuaType::Instance(inst) => {
            return infer_instance_type_call_func_inner(db, call_ctx, inst);
        }
        _ => return Err(InferFailReason::None),
    };

    infer_table_type_call_func_inner(db, call_ctx, base_table)
}

pub(crate) fn infer_table_type_doc_function(
    db: &DbIndex,
    table: InFiled<TextRange>,
) -> InferCallFuncResult {
    infer_table_type_call_func_inner(db, None, table)
}

fn infer_table_type_call_func(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    call_expr: &LuaCallExpr,
    table: InFiled<TextRange>,
) -> InferCallFuncResult {
    infer_table_type_call_func_inner(db, Some((cache, call_expr)), table)
}

fn infer_table_type_call_func_inner(
    db: &DbIndex,
    mut call_ctx: Option<(&mut LuaInferCache, &LuaCallExpr)>,
    table: InFiled<TextRange>,
) -> InferCallFuncResult {
    let site = call_ctx
        .as_ref()
        .map(|(cache, call)| InFiled::new(cache.get_file_id(), call.get_position()));
    let selected = call_ctx.as_ref().and_then(|(cache, call)| {
        local_metatable_at_use(db, cache.get_file_id(), &call.get_prefix_expr()?, &table)
    });
    let meta_table = match selected {
        Some(LocalMetatable::Table(mt)) => mt,
        Some(LocalMetatable::Absent | LocalMetatable::Unknown) => {
            return Err(InferFailReason::None);
        }
        None => db
            .get_metatable_index()
            .get(&table)
            .cloned()
            .ok_or(InferFailReason::None)?,
    };
    let member_owner = crate::semantic::metatable_member_owner(db, &meta_table);
    let key = crate::LuaMemberKey::name("__call");
    match raw_metatable_member(db, &member_owner, &key, site) {
        Ok(func) => {
            return call_metamethod_type_to_func(db, func, call_ctx)
                .unwrap_or(Err(InferFailReason::None));
        }
        Err(InferFailReason::FieldNotFound) => {}
        Err(reason) => return Err(reason),
    }

    // Keep explicit operator declarations that have no ordinary member.
    if let Some(operators) = db.get_operator_index().get_operators(
        &LuaOperatorOwner::Table(meta_table),
        LuaOperatorMetaMethod::Call,
    ) {
        for operator in operators {
            let Some(operator) = db.get_operator_index().get_operator(operator) else {
                continue;
            };
            let ctx = call_ctx.as_mut().map(|(cache, call)| (&mut **cache, *call));
            if let Some(result) =
                call_metamethod_type_to_func(db, operator.get_operator_func(db), ctx)
            {
                return result;
            }
        }
    }
    Err(InferFailReason::None)
}

fn infer_owner_call_metamethod_func(
    db: &DbIndex,
    owner: &LuaMemberOwner,
    site: Option<InFiled<TextSize>>,
) -> Option<InferCallFuncResult> {
    let func = raw_metatable_member(db, owner, &crate::LuaMemberKey::name("__call"), site).ok()?;
    call_metamethod_type_to_func(db, func, None)
}

fn call_metamethod_type_to_func(
    db: &DbIndex,
    func: LuaType,
    call_ctx: Option<(&mut LuaInferCache, &LuaCallExpr)>,
) -> Option<InferCallFuncResult> {
    match func {
        LuaType::DocFunction(func) => {
            return Some(Ok(normalize_call_operator_doc_function(func.as_ref())));
        }
        LuaType::Signature(signature_id) => {
            let signature = db.get_signature_index().get_called(&signature_id)?;
            if !signature.is_resolve_return() {
                return Some(Err(InferFailReason::UnResolveSignatureReturn(signature_id)));
            }

            let base = apply_signature_return_kinds_to_function(
                signature.return_docs(),
                Arc::unwrap_or_clone(signature.with_params().to_call_operator_func_type()),
            );
            if let Some((cache, call_expr)) = call_ctx {
                let args = call_expr
                    .get_args_list()
                    .map(|args| args.get_args().collect::<Vec<_>>())
                    .unwrap_or_default();
                if let Some(instance) =
                    infer_instance_made_by(db, cache, signature, call_expr, |param| {
                        match param.checked_sub(1) {
                            Some(idx) => args.get(idx).cloned(),
                            None => call_expr.get_prefix_expr(),
                        }
                    })
                {
                    return Some(Ok(Arc::new(
                        LuaFunctionType::new(
                            base.get_async_state(),
                            base.is_colon_define(),
                            base.is_variadic(),
                            base.get_params().to_vec(),
                            instance,
                        )
                        .with_optional_params(base.get_optional_params().to_vec()),
                    )));
                }
            }
            return Some(Ok(base));
        }
        _ => {}
    }
    None
}

pub(crate) fn normalize_call_operator_doc_function(func: &LuaFunctionType) -> Arc<LuaFunctionType> {
    let mut params = func.get_params().to_vec();
    let mut optional_params = func.get_optional_params().to_vec();
    if !params.is_empty() && !func.is_colon_define() {
        params.remove(0);
        optional_params.remove(0);
    }

    Arc::new(
        LuaFunctionType::new(
            func.get_async_state(),
            false,
            func.is_variadic(),
            params,
            func.get_ret().clone(),
        )
        .with_optional_params(optional_params),
    )
}

#[derive(PartialEq, Eq)]
enum CalleeOrderText {
    Empty,
    Shared(Arc<str>),
    Owned(String),
}

impl CalleeOrderText {
    #[inline]
    fn as_str(&self) -> &str {
        match self {
            Self::Empty => "",
            Self::Shared(s) => s.as_ref(),
            Self::Owned(s) => s.as_str(),
        }
    }
}

impl Ord for CalleeOrderText {
    #[inline]
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.as_str().cmp(other.as_str())
    }
}

impl PartialOrd for CalleeOrderText {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// Orders a union callee's arms by what they are: a signature by its file's
/// canonical order key and position, a function type by its rendering.
fn callee_arm_order_key(
    db: &DbIndex,
    arm: &LuaType,
    need_sig_key: bool,
    need_doc_fn_key: bool,
) -> (u8, CalleeOrderText, u32) {
    match arm {
        LuaType::Signature(signature_id) => {
            if !need_sig_key {
                return (0, CalleeOrderText::Empty, 0);
            }
            (
                0,
                CalleeOrderText::Shared(db.get_vfs().file_order_key(&signature_id.get_file_id())),
                u32::from(signature_id.get_position()),
            )
        }
        LuaType::DocFunction(_) => {
            if !need_doc_fn_key {
                return (1, CalleeOrderText::Empty, 0);
            }
            (
                1,
                CalleeOrderText::Owned(crate::humanize_type(db, arm, crate::RenderLevel::Detailed)),
                0,
            )
        }
        _ => (2, CalleeOrderText::Empty, 0),
    }
}

fn infer_union(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    union: &LuaUnionType,
    call_expr: LuaCallExpr,
    args_count: Option<usize>,
) -> InferCallFuncResult {
    // This is usually a union of signature + doc_function
    let mut all_overloads = Vec::new();
    let mut base_signatures = Vec::new();

    // A union's arms are a set, but overload resolution prefers earlier
    // candidates on a tie: take them in an order the set alone decides.
    let mut arms = union.into_vec();
    let mut sig_count = 0usize;
    let mut doc_fn_count = 0usize;
    for arm in &arms {
        match arm {
            LuaType::Signature(_) => sig_count += 1,
            LuaType::DocFunction(_) => doc_fn_count += 1,
            _ => {}
        }
    }
    let need_sig_key = sig_count > 1;
    let need_doc_fn_key = doc_fn_count > 1;
    arms.sort_by_cached_key(|arm| callee_arm_order_key(db, arm, need_sig_key, need_doc_fn_key));
    for ty in arms {
        match ty {
            LuaType::Signature(signature_id) => {
                if let Some(signature) = db.get_signature_index().get(&signature_id) {
                    if !signature.is_resolve_return() {
                        return Err(InferFailReason::UnResolveSignatureReturn(signature_id));
                    }

                    let overloads = if signature.is_generic() {
                        signature
                            .overloads()
                            .iter()
                            .map(|func| {
                                Ok(Arc::new(instantiate_func_generic(
                                    db,
                                    cache,
                                    func,
                                    call_expr.clone(),
                                )?))
                            })
                            .collect::<Result<Vec<_>, _>>()?
                    } else {
                        signature.overloads().to_vec()
                    };
                    all_overloads.extend(overloads);

                    let mut fake_doc_function = LuaFunctionType::new(
                        signature.async_state,
                        signature.is_colon_define,
                        signature.is_vararg,
                        signature.get_type_params(),
                        signature.get_return_type(),
                    )
                    .with_optional_params(signature.get_param_optional_flags());
                    if signature.is_generic() {
                        fake_doc_function = instantiate_func_generic(
                            db,
                            cache,
                            &fake_doc_function,
                            call_expr.clone(),
                        )?;
                    }
                    base_signatures.push(apply_signature_return_kinds_to_function(
                        &signature.return_docs,
                        fake_doc_function,
                    ));
                }
            }
            LuaType::DocFunction(func) => {
                let func_to_push = if func.contain_tpl() {
                    Arc::new(instantiate_func_generic(
                        db,
                        cache,
                        &func,
                        call_expr.clone(),
                    )?)
                } else {
                    func.clone()
                };
                base_signatures.push(func_to_push);
            }
            _ => {}
        }
    }

    all_overloads.extend(base_signatures);
    if all_overloads.is_empty() {
        return Err(InferFailReason::None);
    }
    resolve_signature(db, cache, all_overloads, call_expr, false, args_count)
}

pub(crate) fn unwrapp_return_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    return_type: LuaType,
    call_expr: LuaCallExpr,
    callee: Option<LuaSignatureId>,
) -> InferResult {
    match &return_type {
        LuaType::TableConst(inst) => {
            return Ok(match per_call_table_kind(db, callee, inst) {
                Some(kind) if is_need_wrap_instance(cache, &call_expr, inst) => {
                    per_call_instance(cache, &call_expr, return_type.clone(), kind)
                }
                _ => return_type,
            });
        }
        LuaType::Union(union)
            if union
                .types()
                .any(|arm| matches!(arm, LuaType::TableConst(_))) =>
        {
            return Ok(LuaType::from_vec(
                union
                    .types()
                    .map(|arm| match arm {
                        LuaType::TableConst(inst) => match per_call_table_kind(db, callee, inst) {
                            Some(kind) if is_need_wrap_instance(cache, &call_expr, inst) => {
                                per_call_instance(cache, &call_expr, arm.clone(), kind)
                            }
                            _ => arm.clone(),
                        },
                        _ => arm.clone(),
                    })
                    .collect(),
            ));
        }
        LuaType::Instance(inst) => {
            if inst.get_kind() != LuaInstanceKind::Shared
                && !returned_value_is_fresh(db, callee, inst.get_range())
            {
                return Ok(return_type);
            }
            if is_need_wrap_instance(cache, &call_expr, inst.get_range()) {
                let id = InFiled {
                    file_id: cache.get_file_id(),
                    value: call_expr.get_range(),
                };

                let base = if matches!(inst.get_base(), LuaType::Instance(_))
                    && !instance_has_installed_members(db, inst)
                {
                    inst.get_base().clone()
                } else {
                    return_type.clone()
                };
                return Ok(materialize_instance_return(base, id, inst.get_kind()));
            }

            return Ok(return_type);
        }

        LuaType::Variadic(variadic) => {
            if is_last_call_expr(&call_expr) {
                return Ok(return_type);
            }

            return match variadic.get_type(0) {
                Some(ty) => Ok(ty.clone()),
                None => Ok(LuaType::Nil),
            };
        }
        LuaType::SelfInfer => {
            if let Some(self_type) = infer_self_type(db, cache, &call_expr) {
                return Ok(self_type);
            }
        }
        LuaType::TableOf(inner) if matches!(inner.as_ref(), LuaType::SelfInfer) => {
            if let Some(self_type) = infer_self_type(db, cache, &call_expr) {
                return Ok(LuaType::TableOf(self_type.into()));
            }
        }
        LuaType::TypeGuard(_) => return Ok(LuaType::Boolean),
        _ => {}
    }

    Ok(return_type)
}

/// Whether writes through the instance's own value installed members on it,
/// which a caller of the function returning it must still see.
fn instance_has_installed_members(db: &DbIndex, instance: &LuaInstanceType) -> bool {
    db.get_member_index()
        .get_members(&LuaMemberOwner::Element(instance.get_range().clone()))
        .is_some_and(|members| !members.is_empty())
}

/// The kind of table a call of `callee` makes for itself when it returns
/// `table`: one its body constructs, or a copy of its argument.
fn per_call_table_kind(
    db: &DbIndex,
    callee: Option<LuaSignatureId>,
    table: &InFiled<TextRange>,
) -> Option<LuaInstanceKind> {
    let callee = callee?;
    if returned_value_is_fresh(db, Some(callee), table) {
        Some(LuaInstanceKind::Made)
    } else if signature_copies_result(db, callee) {
        Some(LuaInstanceKind::Copy)
    } else {
        None
    }
}

/// Whether the expression at `range` is one `callee` returns and evaluates
/// anew on every call.
fn returned_value_is_fresh(
    db: &DbIndex,
    callee: Option<LuaSignatureId>,
    range: &InFiled<TextRange>,
) -> bool {
    callee
        .and_then(|callee| db.get_signature_index().get_called(&callee))
        .is_some_and(|signature| signature.returns_fresh(range))
}

fn per_call_instance(
    cache: &LuaInferCache,
    call_expr: &LuaCallExpr,
    base: LuaType,
    kind: LuaInstanceKind,
) -> LuaType {
    let id = InFiled {
        file_id: cache.get_file_id(),
        value: call_expr.get_range(),
    };
    LuaType::Instance(LuaInstanceType::with_kind(base, id, kind).into())
}

fn materialize_instance_return(
    base: LuaType,
    range: InFiled<TextRange>,
    kind: LuaInstanceKind,
) -> LuaType {
    let (non_nil_base, nullable) = separate_nested_instance_nil(base);
    let Some(non_nil_base) = non_nil_base else {
        return LuaType::Nil;
    };
    let materialized = indexed_table(non_nil_base, range, kind);
    if nullable {
        LuaType::from_vec(vec![materialized, LuaType::Nil])
    } else {
        materialized
    }
}

fn separate_nested_instance_nil(base: LuaType) -> (Option<LuaType>, bool) {
    match base {
        LuaType::Nil => (None, true),
        LuaType::Union(union) => {
            let mut nullable = false;
            let mut non_nil_types = Vec::new();
            for typ in union.types() {
                let (non_nil_type, nested_nullable) = separate_nested_instance_nil(typ.clone());
                nullable |= nested_nullable;
                if let Some(non_nil_type) = non_nil_type {
                    non_nil_types.push(non_nil_type);
                }
            }
            let non_nil_type =
                (!non_nil_types.is_empty()).then(|| LuaType::from_vec(non_nil_types));
            (non_nil_type, nullable)
        }
        LuaType::Instance(instance) => {
            let (non_nil_base, nullable) =
                separate_nested_instance_nil(instance.get_base().clone());
            let non_nil_instance = non_nil_base
                .map(|non_nil_base| LuaType::Instance(instance.rebased(non_nil_base).into()));
            (non_nil_instance, nullable)
        }
        _ => (Some(base), false),
    }
}

fn is_need_wrap_instance(
    cache: &mut LuaInferCache,
    call_expr: &LuaCallExpr,
    inst: &InFiled<TextRange>,
) -> bool {
    if cache.get_file_id() != inst.file_id {
        return true;
    }

    !call_expr.get_range().contains(inst.value.start())
}

fn is_last_call_expr(call_expr: &LuaCallExpr) -> bool {
    let mut node = call_expr.syntax().clone();
    let mut opt_parent = node.parent();
    while let Some(parent) = opt_parent {
        match parent.kind().into() {
            LuaSyntaxKind::AssignStat
            | LuaSyntaxKind::LocalStat
            | LuaSyntaxKind::ReturnStat
            | LuaSyntaxKind::TableArrayExpr
            | LuaSyntaxKind::TableObjectExpr
            | LuaSyntaxKind::CallArgList => {
                return node.next_sibling().is_none();
            }
            LuaSyntaxKind::TableFieldValue => {
                opt_parent = parent.parent();
                node = parent;
            }
            LuaSyntaxKind::ForRangeStat => return true,
            _ => return false,
        }
    }

    false
}

pub fn infer_call_expr(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    call_expr: LuaCallExpr,
) -> InferResult {
    if call_expr.is_require() {
        return infer_require_call(db, cache, &call_expr);
    } else if call_expr.is_setmetatable() {
        return infer_setmetatable_call(db, cache, call_expr);
    } else if let Some(metatable) = infer_getmetatable_call(db, cache, &call_expr) {
        return Ok(metatable);
    } else if let Some(proxy) = infer_newproxy_call(db, cache, &call_expr) {
        return Ok(proxy);
    } else if let Some(loaded) = loaded_file_of_call(db, cache.get_file_id(), &call_expr)
        && load_call_result_is_unspecified(db, cache, &call_expr)
    {
        return infer_loaded_file_call(db, cache, &call_expr, loaded);
    }

    // infer_expr_miss has already honored the source's explicit @as. A
    // proven file-scoped getter is more specific than its generic return.
    if db.get_emmyrc().gmod.enabled
        && !call_expr.is_colon_call()
        && call_expr
            .get_args_list()
            .is_some_and(|args| args.get_args().next().is_none())
        && let Some(class) = db
            .get_gmod_infer_index()
            .loader_binding_for_call(cache.get_file_id(), call_expr.get_syntax_id())
    {
        return Ok(LuaType::Def(class.clone()));
    }
    check_can_infer(db, cache, &call_expr)?;

    let prefix_expr = call_expr.get_prefix_expr().ok_or(InferFailReason::None)?;
    let prefix_type = infer_expr(db, cache, prefix_expr)?;
    let ret_type = infer_call_return(
        db,
        cache,
        call_expr.clone(),
        prefix_type.clone(),
        &InferGuard::new(),
    )?;
    let ret_type = infer_net_read::infer_net_read_call(
        db,
        cache.get_file_id(),
        &call_expr,
        &prefix_type,
        &ret_type,
    )
    .unwrap_or(ret_type);

    if let Some(tree) = db.get_flow_index().get_flow_tree(&cache.get_file_id())
        && let Some(flow_id) = tree.get_flow_id(call_expr.get_syntax_id())
        && let Some(flow_ret_type) = get_type_at_call_expr_inline_cast(
            db,
            cache,
            tree,
            call_expr.clone(),
            flow_id,
            ret_type.clone(),
        )
    {
        return Ok(flow_ret_type);
    }

    if call_expr.is_colon_call()
        && call_expr
            .get_args_list()
            .is_some_and(|args| args.get_args().next().is_none())
        && let Some(reference) =
            crate::get_var_expr_var_ref_id(db, cache, LuaExpr::CallExpr(call_expr.clone()))
    {
        let can_narrow =
            super::narrow::var_ref_can_be_narrowed(db, &cache.get_file_id(), &reference);
        if can_narrow {
            let previous_flow = cache.key_flow_cache(&reference, &ret_type);
            let previous_origin = cache.replace_index_ref_origin_type_cache(
                &reference,
                CacheEntry::Cache(ret_type.clone()),
            );
            let result = super::narrow::infer_expr_narrow_type(
                db,
                cache,
                LuaExpr::CallExpr(call_expr),
                reference.clone(),
            );
            cache.restore_index_ref_origin_type_cache(&reference, previous_origin);
            cache.unkey_flow_cache(&reference, ret_type.clone(), previous_flow);
            match result {
                Err(InferFailReason::None) => {}
                result => return result,
            }
        }
    }
    Ok(ret_type)
}

fn check_can_infer(
    db: &DbIndex,
    cache: &LuaInferCache,
    call_expr: &LuaCallExpr,
) -> Result<(), InferFailReason> {
    let call_args = call_expr
        .get_args_list()
        .ok_or(InferFailReason::None)?
        .get_args();
    for arg in call_args {
        if let LuaExpr::ClosureExpr(closure) = arg {
            let sig_id = LuaSignatureId::from_closure(cache.get_file_id(), &closure);
            let signature = db
                .get_signature_index()
                .get_called(&sig_id)
                .ok_or(InferFailReason::None)?;
            if !signature.is_resolve_return() {
                return Err(InferFailReason::UnResolveSignatureReturn(sig_id));
            }
        }
    }

    Ok(())
}

fn signature_is_generic(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    signature: CalledSignature<'_>,
    call_expr: &LuaCallExpr,
) -> Option<bool> {
    if signature.is_generic() {
        return Some(true);
    }
    let call_syntax_id = call_expr.get_syntax_id();
    if let Some(cached) = cache.signature_is_generic_cache.get(&call_syntax_id) {
        return *cached;
    }
    let result = (|| -> Option<bool> {
        let LuaExpr::IndexExpr(index_expr) = call_expr.get_prefix_expr()? else {
            return None;
        };
        let prefix_type = infer_expr(db, cache, index_expr.get_prefix_expr()?).ok()?;
        match prefix_type {
            LuaType::Generic(_) => Some(true),
            _ => Some(prefix_type.contain_tpl()),
        }
    })();
    cache
        .signature_is_generic_cache
        .insert(call_syntax_id, result);
    result
}

fn apply_signature_return_kinds_to_function(
    return_docs: &[LuaDocReturnInfo],
    function: LuaFunctionType,
) -> Arc<LuaFunctionType> {
    let return_type = apply_signature_return_kinds(return_docs, function.get_ret().clone());

    Arc::new(
        function
            .with_ret(return_type)
            .with_call_arg_roles(Vec::new()),
    )
}

fn apply_signature_return_kinds(return_docs: &[LuaDocReturnInfo], return_type: LuaType) -> LuaType {
    match return_docs.len() {
        0 => return_type,
        1 => apply_return_kind(return_docs[0].return_kind, return_type),
        _ => match return_type {
            LuaType::Variadic(variadic) => match variadic.as_ref() {
                VariadicType::Base(base) => LuaType::Variadic(
                    VariadicType::Base(apply_return_kind(return_docs[0].return_kind, base.clone()))
                        .into(),
                ),
                VariadicType::Multi(types) => LuaType::Variadic(
                    VariadicType::Multi(
                        types
                            .iter()
                            .enumerate()
                            .map(|(idx, typ)| {
                                let kind = return_docs
                                    .get(idx)
                                    .map(|info| info.return_kind)
                                    .unwrap_or(ReturnTypeKind::Reference);
                                apply_return_kind(kind, typ.clone())
                            })
                            .collect(),
                    )
                    .into(),
                ),
            },
            _ => apply_return_kind(return_docs[0].return_kind, return_type),
        },
    }
}

/// `function` with a `(definition)` return that names declared classes made
/// non-nil: the definition of a class the workspace declares exists, and only a
/// name nothing declares may look up nothing.
fn declared_definition_return(
    db: &DbIndex,
    signature_id: Option<LuaSignatureId>,
    function: Arc<LuaFunctionType>,
) -> Arc<LuaFunctionType> {
    let is_definition_return = signature_id
        .and_then(|signature_id| db.get_signature_index().get_called(&signature_id))
        .is_some_and(|signature| {
            matches!(signature.return_docs(), [docs] if docs.return_kind == ReturnTypeKind::Definition)
        });
    let LuaType::Union(union) = function.get_ret() else {
        return function;
    };
    if !is_definition_return {
        return function;
    }
    let classes = union
        .types()
        .filter(|member| !member.is_nil())
        .cloned()
        .collect::<Vec<_>>();
    let all_declared = !classes.is_empty()
        && classes.iter().all(|member| match member {
            LuaType::Ref(type_id) | LuaType::Def(type_id) => {
                db.get_type_index().get_type_decl(type_id).is_some()
            }
            _ => false,
        });
    if !all_declared {
        return function;
    }
    let ret = match classes.as_slice() {
        [single] => apply_definition_return_type(single.clone()),
        _ => LuaType::Table,
    };
    Arc::new(
        LuaFunctionType::new(
            function.get_async_state(),
            function.is_colon_define(),
            function.is_variadic(),
            function.get_params().to_vec(),
            ret,
        )
        .with_optional_params(function.get_optional_params().to_vec()),
    )
}

fn apply_return_kind(return_kind: ReturnTypeKind, return_type: LuaType) -> LuaType {
    match return_kind {
        ReturnTypeKind::Definition => apply_definition_return_type(return_type),
        ReturnTypeKind::Instance | ReturnTypeKind::Reference => return_type,
    }
}

fn apply_definition_return_type(return_type: LuaType) -> LuaType {
    match return_type {
        LuaType::Ref(type_id) => LuaType::Def(type_id),
        LuaType::Array(array) => LuaType::Array(
            LuaArrayType::from_base_type(apply_definition_return_type(array.get_base().clone()))
                .into(),
        ),
        LuaType::Tuple(tuple) => LuaType::Tuple(
            LuaTupleType::new(
                tuple
                    .get_types()
                    .iter()
                    .cloned()
                    .map(apply_definition_return_type)
                    .collect(),
                tuple.status,
            )
            .into(),
        ),
        LuaType::Instance(instance) => LuaType::Instance(
            LuaInstanceType::new(
                apply_definition_return_type(instance.get_base().clone()),
                instance.get_range().clone(),
            )
            .into(),
        ),
        LuaType::TypeGuard(inner) => {
            LuaType::TypeGuard(apply_definition_return_type(inner.as_ref().clone()).into())
        }
        LuaType::TableOf(inner) => {
            LuaType::TableOf(apply_definition_return_type(inner.as_ref().clone()).into())
        }
        LuaType::Union(union) => LuaType::from_vec(
            union
                .types()
                .cloned()
                .map(apply_definition_return_type)
                .collect(),
        ),
        LuaType::Intersection(intersection) => LuaType::Intersection(
            LuaIntersectionType::new(
                intersection
                    .get_types()
                    .iter()
                    .cloned()
                    .map(apply_definition_return_type)
                    .collect(),
            )
            .into(),
        ),
        LuaType::MultiLineUnion(multi_union) => LuaType::from_vec(
            multi_union
                .get_unions()
                .iter()
                .map(|(typ, _)| apply_definition_return_type(typ.clone()))
                .collect(),
        ),
        LuaType::Variadic(variadic) => match variadic.as_ref() {
            VariadicType::Base(base) => LuaType::Variadic(
                VariadicType::Base(apply_definition_return_type(base.clone())).into(),
            ),
            VariadicType::Multi(types) => LuaType::Variadic(
                VariadicType::Multi(
                    types
                        .iter()
                        .cloned()
                        .map(apply_definition_return_type)
                        .collect(),
                )
                .into(),
            ),
        },
        _ => return_type,
    }
}

#[cfg(test)]
mod tests {
    use crate::{
        FileId, InFiled, InferFailReason, InferGuard, LuaInstanceType, LuaSignatureId, LuaType,
        LuaUnionType, SignatureReturnStatus, VirtualWorkspace, semantic::infer_call_expr_func,
    };
    use glua_parser::LuaAstNode;

    #[test]
    fn nested_self_without_a_receiver_does_not_capture_the_enclosing_self() {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def(
            r#"
            ---@class UnrelatedSelf
            local UnrelatedSelf = {}
            function UnrelatedSelf:Run() unknown_callback() end
        "#,
        );
        let call = ws.get_node::<glua_parser::LuaCallExpr>(file_id);
        let callback = LuaType::DocFunction(
            crate::LuaFunctionType::new(
                crate::AsyncState::None,
                false,
                false,
                vec![("target".to_string(), Some(LuaType::SelfInfer))],
                LuaType::Nil,
            )
            .into(),
        );
        let func = std::sync::Arc::new(crate::LuaFunctionType::new(
            crate::AsyncState::None,
            false,
            false,
            vec![("callback".to_string(), Some(callback.clone()))],
            callback,
        ));
        let model = ws.analysis.compilation.get_semantic_model(file_id).unwrap();
        let result = super::instantiate_call_self(
            model.get_db(),
            &mut model.get_cache().borrow_mut(),
            &call,
            func.clone(),
        );
        assert!(std::sync::Arc::ptr_eq(&func, &result));
    }

    #[test]
    fn nested_self_instantiation_keeps_optional_parameters() {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def(
            r#"
            ---@class OptionalReceiver
            ---@type OptionalReceiver
            local receiver
            receiver:Start()
        "#,
        );
        let call = ws.get_node::<glua_parser::LuaCallExpr>(file_id);
        let expected = ws.ty("OptionalReceiver");
        let callback = LuaType::DocFunction(
            crate::LuaFunctionType::new(
                crate::AsyncState::None,
                false,
                false,
                vec![("target".to_string(), Some(LuaType::SelfInfer))],
                LuaType::Nil,
            )
            .into(),
        );
        let func = std::sync::Arc::new(
            crate::LuaFunctionType::new(
                crate::AsyncState::None,
                true,
                false,
                vec![("callback".to_string(), Some(callback))],
                LuaType::Nil,
            )
            .with_optional_params(vec![true]),
        );
        let model = ws.analysis.compilation.get_semantic_model(file_id).unwrap();
        let result = super::instantiate_call_self(
            model.get_db(),
            &mut model.get_cache().borrow_mut(),
            &call,
            func,
        );
        assert_eq!(result.get_optional_params(), &[true]);
        let Some(LuaType::DocFunction(callback)) = &result.get_params()[0].1 else {
            panic!("expected a callback");
        };
        assert_eq!(callback.get_params()[0].1.as_ref(), Some(&expected));
    }

    #[test]
    fn rematerializing_instance_return_replaces_the_call_site_wrapper() {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def("source()");
        let call_expr = ws.get_node::<glua_parser::LuaCallExpr>(file_id);
        let table_range = InFiled::new(FileId::new(2), rowan::TextRange::new(0.into(), 2.into()));
        let previous_call = InFiled::new(FileId::new(3), rowan::TextRange::new(4.into(), 8.into()));
        let source_instance = LuaType::Instance(
            LuaInstanceType::new(LuaType::TableConst(table_range.clone()), previous_call).into(),
        );
        let prior_materialization =
            InFiled::new(FileId::new(4), rowan::TextRange::new(10.into(), 14.into()));
        let return_type = LuaType::Instance(
            LuaInstanceType::new(source_instance.clone(), prior_materialization).into(),
        );
        let semantic_model = ws.analysis.compilation.get_semantic_model(file_id).unwrap();
        let db = semantic_model.get_db();
        let mut cache = semantic_model.get_cache().borrow_mut();

        let result =
            super::unwrapp_return_type(db, &mut cache, return_type, call_expr.clone(), None)
                .expect("call return should materialize");
        let LuaType::Instance(instance) = result else {
            panic!("expected an instance return");
        };

        assert_eq!(instance.get_base(), &source_instance);
        assert_eq!(instance.get_range().file_id, file_id);
        assert_eq!(instance.get_range().value, call_expr.get_range());
    }

    #[test]
    fn test_call_cache_non_callable_not_sticky() {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def("local i = 1\n i()\n");
        let call_expr = ws.get_node::<glua_parser::LuaCallExpr>(file_id);
        let semantic_model = ws.analysis.compilation.get_semantic_model(file_id).unwrap();
        let db = semantic_model.get_db();
        let mut cache = semantic_model.get_cache().borrow_mut();
        let call_expr_type = LuaType::IntegerConst(1);

        let _ = infer_call_expr_func(
            db,
            &mut cache,
            call_expr.clone(),
            call_expr_type.clone(),
            &InferGuard::new(),
            None,
        );
        let second = infer_call_expr_func(
            db,
            &mut cache,
            call_expr,
            call_expr_type,
            &InferGuard::new(),
            None,
        );

        assert!(!matches!(second, Err(InferFailReason::RecursiveInfer)));
    }

    #[test]
    fn test_union_call_defers_when_an_overload_return_is_unresolved() {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def(
            r#"
            local function resolved() return "a" end
            local function pending() return "b" end
            resolved()
            "#,
        );

        let (signature_ids, call_expr) = {
            let db = ws.analysis.compilation.get_db();
            let tree = db
                .get_vfs()
                .get_syntax_tree(&file_id)
                .expect("Tree must exist");
            let chunk = tree.get_chunk_node();
            let signature_ids = chunk
                .descendants::<glua_parser::LuaClosureExpr>()
                .map(|closure| LuaSignatureId::from_closure(file_id, &closure))
                .collect::<Vec<_>>();
            let call_expr = chunk
                .descendants::<glua_parser::LuaCallExpr>()
                .next()
                .expect("Call expr must exist");
            (signature_ids, call_expr)
        };
        assert_eq!(signature_ids.len(), 2);

        ws.get_db_mut()
            .get_signature_index_mut()
            .get_mut(&signature_ids[1])
            .expect("Signature must exist")
            .resolve_return = SignatureReturnStatus::UnResolve;

        let union_type = LuaType::Union(
            LuaUnionType::from_vec(vec![
                LuaType::Signature(signature_ids[0]),
                LuaType::Signature(signature_ids[1]),
            ])
            .into(),
        );

        let semantic_model = ws.analysis.compilation.get_semantic_model(file_id).unwrap();
        let db = semantic_model.get_db();
        let mut cache = semantic_model.get_cache().borrow_mut();
        let result = infer_call_expr_func(
            db,
            &mut cache,
            call_expr,
            union_type,
            &InferGuard::new(),
            None,
        );

        assert!(
            matches!(
                result,
                Err(InferFailReason::UnResolveSignatureReturn(id)) if id == signature_ids[1]
            ),
            "expected the union call to defer on the unresolved overload, got: {result:?}"
        );
    }
}
