mod infer_binary;
mod infer_call;
mod infer_doc_type;
mod infer_fail_reason;
mod infer_index;
mod infer_name;
mod infer_table;
mod infer_unary;
pub(crate) mod narrow;
mod test;

use std::{ops::Deref, sync::Arc};

use glua_parser::{
    LuaAst, LuaAstNode, LuaCallExpr, LuaClosureExpr, LuaExpr, LuaIndexExpr, LuaLiteralExpr,
    LuaLiteralToken, LuaNameExpr, LuaSyntaxKind, LuaTableExpr, LuaVarExpr, NumberResult,
};
#[cfg(test)]
pub(crate) use infer_binary::CONSTANT_EXPR_CLASSIFICATIONS;
use infer_binary::infer_binary_expr;
pub(crate) use infer_binary::infer_binary_expr_and;
pub(crate) use infer_call::get_prefix_expr_signature_id;
use infer_call::infer_call_expr;
pub use infer_call::infer_call_expr_func;
pub(crate) use infer_call::is_get_parent_call;
pub(crate) use infer_call::signature_call_selects_declared_overload;
pub(crate) use infer_call::{CalledFunction, infer_called_function};
pub(crate) use infer_call::{
    MetatableIndexCandidate, classify_metatable_index_candidate, indexed_table,
    table_backing_range_from_expr,
};
pub(crate) use infer_call::{
    infer_instance_type_doc_function, infer_table_type_doc_function,
    normalize_call_operator_doc_function,
};
pub use infer_doc_type::{DocTypeInferContext, infer_doc_type};
pub use infer_fail_reason::InferFailReason;
pub(crate) use infer_index::check_iter_var_range;
pub(crate) use infer_index::global_expr_access_path;
pub use infer_index::infer_index_expr;
pub(crate) use infer_index::infer_member_by_member_key;
pub(crate) use infer_index::instance_base_is_own_metatable;
pub(crate) use infer_index::member_owner_for_prefix;
pub(crate) use infer_index::pairs_iter_value_registry_path;
pub(crate) use infer_index::resolve_decl_backed_global_path_member_type;
pub(crate) use infer_index::{
    AccessPaths, keep_access_paths, restore_access_path_snapshot, stop_keeping_access_paths,
    take_access_path_snapshot, with_access_paths,
};
pub(crate) use infer_index::{code_index_function, index_function_is_open};
pub(crate) use infer_name::enclosing_func_stats;
pub(crate) use infer_name::find_self_ref_id;
pub(crate) use infer_name::infer_authoritative_method_self_type;
pub(crate) use infer_name::infer_enclosing_self_type;
use infer_name::infer_name_expr;
pub(crate) use infer_name::is_authoritative_self_receiver_type;
pub(crate) use infer_name::is_concrete_self_receiver_type;
pub(crate) use infer_name::resolve_global_singleton_scripted_type_decl_id;
pub(crate) use infer_name::resolve_type_text;
pub(crate) use infer_name::setmetatable_target_of_literal;
pub(crate) use infer_name::try_local_decl_initializer_fallback_type;
pub(crate) use infer_name::type_decl_is_vgui_panel;
pub(crate) use infer_name::{ParamInferenceSource, infer_param_is_weak, infer_param_source};
pub(crate) use infer_name::{declaring_for_range, try_infer_enclosing_for_range_iter_type};
pub use infer_name::{infer_param, infer_param_with_cache};
use infer_table::infer_table_expr;
pub(crate) use infer_table::local_call_reference_expectations;
pub use infer_table::{infer_table_field_value_should_be, infer_table_should_be};
use infer_unary::infer_unary_expr;
pub use narrow::{SelfRefId, VarRefId, VarRefRootId};
pub(crate) use narrow::{
    condition_has_concrete_type_evidence, condition_nominal_type, contains_gmod_null_type,
    get_var_expr_var_ref_id, getter_access_path, gmod_null_type, is_gmod_null_entity_candidate,
    narrowing_root_decl, presence_guard_target, raw_get_access_path, remove_false_or_nil,
    respell_path_root, type_guard_target_expr, type_returns_never,
};

use rowan::TextRange;

use crate::{
    FileId, InFiled, InferGuard, LuaMemberKey, TypeVisitTrait, VariadicType,
    analysis_stack_exhausted,
    db_index::{
        DbIndex, LuaOperator, LuaOperatorMetaMethod, LuaSignatureId, LuaType, intern_smol_str,
    },
};

use super::{CacheEntry, LuaInferCache, member::infer_raw_member_type_with_cache};

pub type InferResult = Result<LuaType, InferFailReason>;
pub use infer_call::InferCallFuncResult;

/// Whether inference answers a read it cannot settle with a floor: under the
/// force phase once the engine run has closed. Before that the read stays
/// unanswered and is recorded, so its reader runs again when the fact lands
/// or the run closes, and a floor never stands in for a fact still to come.
pub(crate) fn floors_unsettled(db: &DbIndex, cache: &LuaInferCache) -> bool {
    cache.phase_is_force()
        && db.stage_rule_holds(crate::db_index::derivation::StageRule::FloorUnsettled)
}

pub fn infer_expr(db: &DbIndex, cache: &mut LuaInferCache, expr: LuaExpr) -> InferResult {
    let key = expr.get_syntax_id();
    if let Some(mark) = cache.expr_in_progress.get(&key) {
        crate::db_index::derivation::consult_cycle(*mark);
        return Err(cache.cut_recursion());
    }
    let lookup = cache.lookup();
    cache.watch_reuse();
    if let Some(cache_entry) = cache.expr_cache.get(&key, lookup, &cache.keyed) {
        match cache_entry {
            CacheEntry::Cache(ty) => {
                let ty = ty.clone();
                cache.check_reuse(key, &ty, |fresh| infer_expr(db, fresh, expr.clone()).ok());
                return Ok(ty);
            }
            CacheEntry::Error(reason) => {
                // If a cached UnResolveDeclType error is stale (the decl now
                // has a type), invalidate the entry and re-infer. This handles
                // cases where generic type resolution makes progress within
                // the same Lua pass.
                if let InferFailReason::UnResolveDeclType(decl_id) = &**reason {
                    let decl_id = *decl_id;
                    if db
                        .get_type_index()
                        .get_type_cache(&decl_id.into())
                        .is_some()
                    {
                        cache.expr_cache.remove(&key);
                    // Fall through to re-infer below
                    } else {
                        return Err(InferFailReason::UnResolveDeclType(decl_id));
                    }
                } else {
                    return Err(InferFailReason::clone(reason));
                }
            }
            CacheEntry::Ready => return Err(cache.cut_recursion()),
        }
    }

    crate::profile::work::computed(crate::profile::work::Work::Infer, || {
        (cache.get_file_id(), key)
    });
    let frame = crate::db_index::derivation::open_frame();
    let (result, stored) = infer_expr_miss(db, cache, expr, key);
    let provenance = cache.close_frame(frame);
    match stored {
        Some(Some(entry)) => {
            cache.expr_in_progress.remove(&key);
            cache.expr_cache.insert(key, entry, provenance);
        }
        Some(None) => {
            cache.expr_in_progress.remove(&key);
            cache.expr_cache.remove(&key);
        }
        None => {}
    }
    result
}

/// Whether `index_expr` is what another index expression indexes.
fn is_index_prefix(index_expr: &LuaIndexExpr) -> bool {
    index_expr
        .get_parent::<LuaIndexExpr>()
        .and_then(|parent| parent.get_prefix_expr())
        .is_some_and(|prefix| prefix.syntax() == index_expr.syntax())
}

/// Infers `expr` on a memo miss. Returns the result and what to store for
/// it: an entry, `Some(None)` to drop the key, or `None` to leave it as is.
#[allow(clippy::option_option)]
fn infer_expr_miss(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    expr: LuaExpr,
    key: glua_parser::LuaSyntaxId,
) -> (InferResult, Option<Option<CacheEntry<LuaType>>>) {
    // for @as
    let file_id = cache.get_file_id();
    let docs_alone = matches!(&expr, LuaExpr::IndexExpr(index) if !is_index_prefix(index));
    if let Some(bind_type_cache) = db
        .get_type_index()
        .get_expr_type_cache(InFiled::new(file_id, key), docs_alone)
    {
        let ty = bind_type_cache.as_type().clone();
        return (Ok(ty.clone()), Some(Some(CacheEntry::Cache(ty))));
    }

    // The reserve check sits below the cache fast paths: cache hits return
    // without recursing, so they need no stack.
    if analysis_stack_exhausted() {
        crate::db_index::derivation::taint();
        return (Err(cache.cut_recursion()), None);
    }

    cache
        .expr_in_progress
        .insert(key, crate::db_index::derivation::scope_mark());

    let index_syntax = match &expr {
        LuaExpr::IndexExpr(index_expr) => Some(index_expr.syntax().clone()),
        _ => None,
    };
    let result_type = match expr {
        LuaExpr::CallExpr(call_expr) => infer_call_expr(db, cache, call_expr),
        LuaExpr::TableExpr(table_expr) => infer_table_expr(db, cache, table_expr),
        LuaExpr::LiteralExpr(literal_expr) => infer_literal_expr(db, cache, literal_expr),
        LuaExpr::BinaryExpr(binary_expr) => infer_binary_expr(db, cache, binary_expr),
        LuaExpr::UnaryExpr(unary_expr) => infer_unary_expr(db, cache, unary_expr),
        LuaExpr::ClosureExpr(closure_expr) => infer_closure_expr(db, cache, closure_expr),
        LuaExpr::ParenExpr(paren_expr) => match paren_expr.get_expr() {
            Some(inner) => infer_expr(db, cache, inner),
            // The key keeps its `Ready` marker.
            None => {
                crate::db_index::derivation::taint();
                return (Err(InferFailReason::None), None);
            }
        },
        LuaExpr::NameExpr(name_expr) => infer_name_expr(db, cache, name_expr),
        LuaExpr::IndexExpr(index_expr) => infer_index_expr(db, cache, index_expr, true),
    };

    // During diagnostics, types are final — cache everything (including errors) to avoid
    // recomputation across diagnostic checkers. During analysis, unresolved errors are
    // removed so the unresolve phase can retry them.
    let is_diagnostics = cache.get_config().analysis_phase.is_diagnostics();
    let floors = matches!(&result_type, Err(reason) if reason.is_need_resolve())
        && floors_unsettled(db, cache);

    match result_type {
        Ok(result_type) => {
            let stored = CacheEntry::Cache(result_type.clone());
            (Ok(result_type), Some(Some(stored)))
        }
        Err(InferFailReason::None) | Err(InferFailReason::RecursiveInfer) => (
            Ok(LuaType::Unknown),
            Some(Some(CacheEntry::Cache(LuaType::Unknown))),
        ),
        Err(InferFailReason::FieldNotFound) => {
            if floors {
                // A missing member a test reads for presence may be installed at run time.
                let floor = if index_syntax.is_some_and(|syntax| {
                    crate::compilation::analyzer::is_presence_tested(&syntax, &mut |_| false)
                }) {
                    LuaType::Unknown
                } else {
                    LuaType::Nil
                };
                (Ok(floor.clone()), Some(Some(CacheEntry::Cache(floor))))
            } else if is_diagnostics {
                (
                    Err(InferFailReason::FieldNotFound),
                    Some(Some(CacheEntry::error(InferFailReason::FieldNotFound))),
                )
            } else {
                (Err(InferFailReason::FieldNotFound), Some(None))
            }
        }
        Err(_) if floors => {
            // A fact that has not landed reads as unknown: the read is
            // recorded, so its reader is evaluated again once it lands.
            (
                Ok(LuaType::Unknown),
                Some(Some(CacheEntry::Cache(LuaType::Unknown))),
            )
        }
        Err(reason) => {
            if is_diagnostics {
                let stored = CacheEntry::error(reason.clone());
                (Err(reason), Some(Some(stored)))
            } else if matches!(reason, InferFailReason::UnResolveDeclType(_)) {
                // Cache UnResolveDeclType as an error during analysis to prevent
                // O(N×M) re-inference cascade. The decl's type depends on its
                // initializer which already failed, so re-inference within the
                // same Lua pass won't help. The unresolve phase calls clear()
                // and re-infers from scratch. Other errors are still removed
                // so same-pass re-inference can pick up newly-added members.
                let stored = CacheEntry::error(reason.clone());
                (Err(reason), Some(Some(stored)))
            } else {
                (Err(reason), Some(None))
            }
        }
    }
}

pub(crate) fn infer_literal_expr(
    db: &DbIndex,
    config: &mut LuaInferCache,
    expr: LuaLiteralExpr,
) -> InferResult {
    match expr.get_literal().ok_or(InferFailReason::None)? {
        LuaLiteralToken::Nil(_) => Ok(LuaType::Nil),
        LuaLiteralToken::Bool(bool) => Ok(LuaType::BooleanConst(bool.is_true())),
        LuaLiteralToken::Number(num) => match num.get_number_value() {
            NumberResult::Int(i) => Ok(LuaType::IntegerConst(i)),
            NumberResult::Float(f) => Ok(LuaType::FloatConst(f)),
            _ => Ok(LuaType::Number),
        },
        LuaLiteralToken::String(str) => Ok(LuaType::StringConst(intern_smol_str(&str.get_value()))),
        LuaLiteralToken::Dots(_) => {
            let file_id = config.get_file_id();
            let range = expr.get_range();

            let decl_id = db
                .get_reference_index()
                .get_local_reference(&file_id)
                .and_then(|file_ref| file_ref.get_decl_id(&range));

            let decl_type = match decl_id.and_then(|id| db.get_decl_index().get_decl(&id)) {
                Some(decl) if decl.is_global() => LuaType::Any,
                Some(decl) if decl.is_param() => {
                    let base = infer_param_with_cache(db, config, decl).unwrap_or(LuaType::Unknown);
                    LuaType::Variadic(VariadicType::Base(base).into())
                }
                _ => LuaType::Variadic(VariadicType::Base(LuaType::Any).into()),
            };

            Ok(decl_type)
        }
        // unreachable
        _ => Ok(LuaType::Any),
    }
}

fn infer_closure_expr(_: &DbIndex, config: &LuaInferCache, closure: LuaClosureExpr) -> InferResult {
    let signature_id = LuaSignatureId::from_closure(config.get_file_id(), &closure);
    Ok(LuaType::Signature(signature_id))
}

fn get_custom_type_operator(
    db: &DbIndex,
    operand_type: LuaType,
    op: LuaOperatorMetaMethod,
) -> Option<Vec<&LuaOperator>> {
    if operand_type.is_custom_type() {
        let type_id = match operand_type {
            LuaType::Ref(type_id) => type_id,
            LuaType::Def(type_id) => type_id,
            _ => return None,
        };
        let op_ids = db.get_operator_index().get_operators(&type_id.into(), op)?;
        let operators = op_ids
            .iter()
            .filter_map(|id| db.get_operator_index().get_operator(id))
            .collect();

        Some(operators)
    } else {
        None
    }
}

/// Reads metamethod `op` raw from `operand`'s actual metatable (`member_index`),
/// never walking `__index` and never treating an unattached plain table as its own metatable.
fn infer_metamethod_result(
    db: &DbIndex,
    operand: &LuaType,
    op: LuaOperatorMetaMethod,
    site: Option<(FileId, &LuaExpr)>,
) -> Option<InferResult> {
    let owner = match (operand, site) {
        (LuaType::TableConst(table), Some((file_id, expr))) => {
            infer_call::local_metatable_at_use(db, file_id, expr, table)
        }
        (LuaType::Instance(instance), Some((file_id, expr))) => {
            infer_call::local_metatable_at_use(db, file_id, expr, instance.get_range())
        }
        _ => None,
    };
    let owner = match owner {
        Some(infer_call::LocalMetatable::Table(mt)) => {
            crate::semantic::metatable_member_owner(db, &mt)
        }
        Some(infer_call::LocalMetatable::Absent) => return None,
        Some(infer_call::LocalMetatable::Unknown) => return Some(Ok(LuaType::Unknown)),
        None => metatable_owner(db, operand)?,
    };
    let key = crate::LuaMemberKey::name(op.metatable_name()?);
    let site = site.map(|(file_id, expr)| InFiled::new(file_id, expr.get_position()));
    let metamethod = match infer_call::raw_metatable_member(db, &owner, &key, site) {
        Ok(typ) => typ,
        Err(InferFailReason::FieldNotFound) => return None,
        Err(reason) => return Some(Err(reason)),
    };
    match metamethod {
        LuaType::Signature(signature_id) => {
            let signature = db.get_signature_index().get_called(&signature_id)?;
            Some(if signature.is_resolve_return() {
                Ok(first_value(db, signature.get_return_type()))
            } else {
                Err(InferFailReason::UnResolveSignatureReturn(signature_id))
            })
        }
        LuaType::DocFunction(func) => Some(Ok(first_value(db, func.get_ret().clone()))),
        _ => None,
    }
}

fn metatable_owner(db: &DbIndex, operand: &LuaType) -> Option<crate::LuaMemberOwner> {
    match operand {
        LuaType::TableConst(table) => db
            .get_metatable_index()
            .get(table)
            .map(|mt| crate::semantic::metatable_member_owner(db, mt)),
        LuaType::Instance(instance) => {
            if let Some(metatable) = db.get_metatable_index().get(instance.get_range()) {
                Some(crate::semantic::metatable_member_owner(db, metatable))
            } else if let base @ (LuaType::Ref(_) | LuaType::Def(_) | LuaType::Instance(_)) =
                instance.get_base()
            {
                metatable_owner(db, base)
            } else {
                None
            }
        }
        LuaType::Ref(type_id) | LuaType::Def(type_id) => {
            Some(crate::LuaMemberOwner::Type(type_id.clone()))
        }
        _ => None,
    }
}

pub fn infer_expr_list_value_type_at(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    exprs: &[LuaExpr],
    value_idx: usize,
) -> Result<Option<LuaType>, InferFailReason> {
    let exprs_len = exprs.len();
    if exprs_len == 0 {
        Ok(None)
    } else if value_idx < exprs_len {
        Ok(
            infer_expr_list_types(db, cache, &exprs[value_idx..], Some(1), infer_expr)?
                .first()
                .map(|(ty, _)| ty.clone()),
        )
    } else {
        let last_idx = exprs_len - 1;
        if !crate::compilation::analyzer::expr_expands_to_fill_slots(&exprs[last_idx]) {
            return Ok(None);
        }
        let offset = value_idx - last_idx;
        Ok(
            infer_expr_list_types(db, cache, &exprs[last_idx..], Some(offset + 1), infer_expr)?
                .get(offset)
                .map(|(ty, _)| ty.clone()),
        )
    }
}

pub fn infer_call_arg_expr_list_types(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    call_expr: LuaCallExpr,
    var_count: Option<usize>,
) -> Arc<[(LuaType, TextRange)]> {
    let key = (call_expr.get_syntax_id(), var_count);
    if let Some(types) = cache.tracked_get(|cache| &mut cache.call_arg_types_cache, &key) {
        return types;
    }
    if let Some(var_count) = var_count {
        let full_key = (call_expr.get_syntax_id(), None);
        if let Some(types) = cache.tracked_get(|cache| &mut cache.call_arg_types_cache, &full_key)
            && types.len() >= var_count
        {
            return Arc::from(&types[..var_count]);
        }
    }

    let frame = crate::db_index::derivation::open_frame();
    let types = call_expr
        .get_args_list()
        .and_then(|args| {
            let exprs = args.get_args().collect::<Vec<_>>();
            infer_expr_list_types(db, cache, &exprs, var_count, |db, cache, expr| {
                Ok(infer_expr(db, cache, expr).unwrap_or(LuaType::Unknown))
            })
            .ok()
        })
        .unwrap_or_default();
    let shared: Arc<[(LuaType, TextRange)]> = Arc::from(types);
    cache.tracked_insert(
        |cache| &mut cache.call_arg_types_cache,
        key,
        shared.clone(),
        frame,
    );
    shared
}

pub fn infer_expr_list_types<F>(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    exprs: &[LuaExpr],
    var_count: Option<usize>,
    mut infer: F,
) -> Result<Vec<(LuaType, TextRange)>, InferFailReason>
where
    F: FnMut(&DbIndex, &mut LuaInferCache, LuaExpr) -> InferResult,
{
    let mut value_types = Vec::new();
    for (idx, expr) in exprs.iter().enumerate() {
        if let Some(var_count) = var_count
            && value_types.len() >= var_count
        {
            break;
        }

        let expr_type = infer(db, cache, expr.clone())?;
        // Lua truncates every expression but the last to its first value.
        if idx + 1 != exprs.len() {
            value_types.push((first_value(db, expr_type), expr.get_range()));
            continue;
        }
        match expr_type {
            LuaType::Variadic(variadic) => {
                if let Some(var_count) = var_count {
                    if idx < var_count {
                        for i in idx..var_count {
                            if let Some(typ) = variadic.get_type(i - idx) {
                                value_types.push((typ.clone(), expr.get_range()));
                            } else {
                                break;
                            }
                        }
                    }
                } else {
                    match variadic.deref() {
                        // The last expression in the list forwards every value
                        // it produces: `f(g())`, `f(...)` and `return f()` all
                        // pass the whole pack on.
                        VariadicType::Base(_) => {
                            value_types
                                .push((LuaType::Variadic(variadic.clone()), expr.get_range()));
                        }
                        VariadicType::Multi(vecs) => {
                            for typ in vecs {
                                value_types.push((typ.clone(), expr.get_range()));
                            }
                        }
                    }
                }

                break;
            }
            // A union that carries a multi-return still spreads, slot by
            // slot. An `unknown` arm - what an unannotated recursive function
            // leaves behind, since its own return cannot inform itself - says
            // nothing about arity or about any slot, so the informative arms
            // decide both.
            LuaType::Union(ref union)
                if union.types().any(|typ| matches!(typ, LuaType::Variadic(_))) =>
            {
                let arms = union
                    .types()
                    .filter_map(|typ| match typ {
                        LuaType::Variadic(variadic) => Some(variadic.clone()),
                        _ => None,
                    })
                    .collect::<Vec<_>>();
                // A `Base` arm answers every slot, so its arity bounds nothing.
                // That is only safe while the caller has asked for a fixed
                // number of values; with no arity to fill it contributes one
                // value, exactly as a bare `Variadic` does.
                let slots = arms
                    .iter()
                    .map(|variadic| match variadic.deref() {
                        VariadicType::Multi(types) => types.len(),
                        VariadicType::Base(_) if var_count.is_some() => usize::MAX,
                        VariadicType::Base(_) => 1,
                    })
                    .max()
                    .unwrap_or(0);
                let wanted = match var_count {
                    Some(var_count) => var_count.saturating_sub(value_types.len()),
                    None => slots,
                };
                for slot in 0..wanted.min(slots) {
                    let slot_type = arms
                        .iter()
                        .filter_map(|variadic| variadic.get_type(slot).cloned())
                        .reduce(|left, right| crate::TypeOps::Union.apply(db, &left, &right));
                    let Some(slot_type) = slot_type else {
                        break;
                    };
                    value_types.push((slot_type, expr.get_range()));
                }

                break;
            }
            LuaType::Unknown if matches!(expr, LuaExpr::CallExpr(_)) && var_count.is_some() => {
                let remaining = var_count
                    .unwrap_or(value_types.len())
                    .saturating_sub(value_types.len());
                value_types.extend(std::iter::repeat_n(
                    (LuaType::Unknown, expr.get_range()),
                    remaining,
                ));
                break;
            }
            _ => value_types.push((expr_type, expr.get_range())),
        }
    }

    Ok(value_types)
}

/// The value an expression of type `typ` gives where Lua keeps only its first:
/// the first slot of a multi-return, `nil` when it returns nothing. As where
/// a union spreads, only its multi-return arms decide the slot.
fn first_value(db: &DbIndex, typ: LuaType) -> LuaType {
    let first_slot =
        |variadic: &VariadicType| variadic.get_type(0).cloned().unwrap_or(LuaType::Nil);
    match typ {
        LuaType::Variadic(variadic) => first_slot(&variadic),
        LuaType::Union(union) if union.types().any(|typ| matches!(typ, LuaType::Variadic(_))) => {
            union
                .types()
                .filter_map(|typ| match typ {
                    LuaType::Variadic(variadic) => Some(first_slot(variadic)),
                    _ => None,
                })
                .reduce(|left, right| crate::TypeOps::Union.apply(db, &left, &right))
                .unwrap_or(LuaType::Nil)
        }
        typ => typ,
    }
}

/// Infers the type a value is already bound to (not the type of the value itself). For example, inferring the left value type from the right value, or the function parameter type from call arguments
/// Whether the local `target` names was declared as a copy of the variable
/// `expr` reads (`local value = argument` ... `value = argument`): what it holds
/// then came from that variable, so storing the variable back into it is the
/// variable deriving itself, not evidence of its type.
fn declared_as_copy_of(
    db: &DbIndex,
    file_id: crate::FileId,
    target: &LuaNameExpr,
    expr: &LuaExpr,
) -> bool {
    let LuaExpr::NameExpr(source) = expr else {
        return false;
    };
    let references = db.get_reference_index();
    let Some(source_decl) = references.get_var_reference_decl(&file_id, source.get_range()) else {
        return false;
    };
    references
        .get_var_reference_decl(&file_id, target.get_range())
        .and_then(|target_decl| db.get_decl_index().get_decl(&target_decl))
        .and_then(|decl| decl.get_value_syntax_id())
        .filter(|value| value.get_kind() == LuaSyntaxKind::NameExpr)
        .and_then(|value| references.get_var_reference_decl(&file_id, value.get_range()))
        == Some(source_decl)
}

/// Whether `target` names a local declared with neither a value nor a type:
/// what it holds is the merge of the values stored into it, the one `expr`
/// stores included, so reading it back is the stored value deriving itself,
/// not evidence of its type.
fn typed_only_by_stores(db: &DbIndex, file_id: crate::FileId, target: &LuaNameExpr) -> bool {
    let Some(decl_id) = db
        .get_reference_index()
        .get_var_reference_decl(&file_id, target.get_range())
    else {
        return false;
    };
    db.get_decl_index().get_decl(&decl_id).is_some_and(|decl| {
        matches!(decl.extra, crate::LuaDeclExtra::Local { .. })
            && decl.get_value_syntax_id().is_none()
    }) && !db
        .get_type_index()
        .get_type_cache(&decl_id.into())
        .is_some_and(|cache| cache.is_doc())
}

pub fn infer_bind_value_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    expr: LuaExpr,
) -> Option<LuaType> {
    infer_bind_value_type_for(db, cache, expr, BindTypePurpose::Expression)
}

/// Whether `name_expr` stands where [`infer_local_context_value_type`] may find
/// a type for it. It finds none anywhere else, whatever the types are.
pub(crate) fn stands_in_bind_context(name_expr: &LuaNameExpr) -> bool {
    matches!(
        name_expr.syntax().parent().and_then(LuaAst::cast),
        Some(
            LuaAst::LuaAssignStat(_)
                | LuaAst::LuaFuncStat(_)
                | LuaAst::LuaTableField(_)
                | LuaAst::LuaCallArgList(_)
        )
    )
}

pub(crate) fn infer_local_context_value_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    expr: LuaExpr,
) -> Option<LuaType> {
    infer_bind_value_type_for(db, cache, expr, BindTypePurpose::UnresolvedLocal)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum BindTypePurpose {
    Expression,
    UnresolvedLocal,
}

fn infer_bind_value_type_for(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    expr: LuaExpr,
    purpose: BindTypePurpose,
) -> Option<LuaType> {
    let parent_node = expr.syntax().parent().and_then(LuaAst::cast)?;

    match parent_node {
        LuaAst::LuaAssignStat(assign) => {
            let (vars, exprs) = assign.get_var_and_expr_list();
            let mut typ = None;

            for (idx, var) in vars.iter().enumerate() {
                let var_expr: LuaExpr = var.clone().into();
                if expr != var_expr {
                    continue;
                }

                let Some(assign_expr) = exprs.get(idx) else {
                    return Some(LuaType::Nil);
                };
                return infer_expr(db, cache, assign_expr.clone()).ok();
            }

            for (idx, assign_expr) in exprs.iter().enumerate() {
                if expr == *assign_expr {
                    let var = vars.get(idx);
                    if let Some(var) = var {
                        if let LuaVarExpr::NameExpr(target) = var
                            && (declared_as_copy_of(db, cache.get_file_id(), target, &expr)
                                || typed_only_by_stores(db, cache.get_file_id(), target))
                        {
                            return None;
                        }
                        if let LuaVarExpr::IndexExpr(index_expr) = var {
                            let prefix_expr = index_expr.get_prefix_expr()?;
                            let prefix_type = infer_expr(db, cache, prefix_expr).ok()?;
                            // If the prefix type is a definition type, there is no left-value binding
                            if let LuaType::Def(_) = prefix_type {
                                return None;
                            }
                            // An inferred container's element type is the merge
                            // of every store into the slot -- this one included
                            // -- plus the slot's own bootstrap placeholder, so
                            // it reads back as `Union({}, local, ...)`. That is
                            // the local deriving itself, not evidence of its
                            // type, so it cannot pin the stored local.
                            if matches!(prefix_type, LuaType::TableConst(_)) {
                                return None;
                            }
                        }
                        typ = Some(infer_expr(db, cache, var.clone().into()).ok()?);
                        break;
                    }
                }
            }
            typ
        }
        LuaAst::LuaFuncStat(func_stat) => {
            let func_name = func_stat.get_func_name()?;
            let func_expr: LuaExpr = func_name.into();
            if expr != func_expr {
                return None;
            }

            let signature_id =
                LuaSignatureId::from_closure(cache.get_file_id(), &func_stat.get_closure()?);
            Some(LuaType::Signature(signature_id))
        }
        LuaAst::LuaTableField(table_field) => {
            let field_key = table_field.get_field_key()?;
            let table_expr = table_field.get_parent::<LuaTableExpr>()?;
            let table_type = infer_table_should_be(db, cache, table_expr.clone()).ok()?;
            let member_key = match LuaMemberKey::from_index_key(db, cache, &field_key) {
                Ok(key) => key,
                Err(_) => return None,
            };
            match infer_raw_member_type_with_cache(db, cache, &table_type, &member_key) {
                Ok(typ) => Some(typ),
                Err(InferFailReason::FieldNotFound) => None,
                Err(_) => Some(LuaType::Unknown),
            }
        }
        LuaAst::LuaCallArgList(call_arg_list) => {
            let call_expr = call_arg_list.get_parent::<LuaCallExpr>()?;
            let mut param_pos = 0;
            for (idx, arg) in call_arg_list.get_args().enumerate() {
                if arg == expr {
                    param_pos = idx;
                    break;
                }
            }
            let is_colon_call = call_expr.is_colon_call();

            let callee = call_expr.get_prefix_expr()?;
            let expr_type = infer_expr(db, cache, callee.clone()).ok()?;
            if purpose == BindTypePurpose::UnresolvedLocal
                && let LuaType::Union(branches) = &expr_type
                && receiver_has_heuristic_branch_union(db, cache, callee)
            {
                return agreed_heuristic_call_slot(db, branches, param_pos, is_colon_call);
            }
            let func_type = infer_call_expr_func(
                db,
                cache,
                call_expr.clone(),
                expr_type.clone(),
                &InferGuard::new(),
                None,
            )
            .ok()?;

            match (func_type.is_colon_define(), is_colon_call) {
                (true, false) => {
                    if param_pos == 0 {
                        return None;
                    }
                    param_pos -= 1;
                }
                (false, true) => {
                    param_pos += 1;
                }
                _ => {}
            }

            let param_info = func_type.get_params().get(param_pos)?;
            let mut param_type = param_info.1.clone();

            if let Some(typ) = &param_type {
                if matches!(typ, LuaType::Function | LuaType::Any) {
                    let file_id = cache.get_file_id();
                    if let Some(gmod_func) = crate::compilation::analyzer::unresolve::resolve_gmod_hook_add_callback_doc_function(
                        db,
                        &call_expr,
                        param_pos,
                        None,
                        file_id,
                    ) {
                        param_type = Some(LuaType::DocFunction(gmod_func));
                    }
                }
            }

            param_type
        }
        _ => None,
    }
}

/// A guessed choice of child is enough to propose members of the receiver,
/// but a method call through several such children cannot lend one chosen
/// overload's argument contract to an unrelated local. A direct immutable
/// local has just one reaching definition; its tracked inference fact gives
/// the origin without walking predecessor graphs or scanning file events.
fn receiver_has_heuristic_branch_union(
    db: &DbIndex,
    cache: &LuaInferCache,
    callee: LuaExpr,
) -> bool {
    let LuaExpr::IndexExpr(member) = callee else {
        return false;
    };
    let Some(LuaExpr::NameExpr(receiver)) = member.get_prefix_expr() else {
        return false;
    };
    let file = cache.get_file_id();
    let refs = db.get_reference_index();
    let Some(decl) = refs
        .get_local_reference(&file)
        .and_then(|local| local.get_decl_id(&receiver.get_range()))
    else {
        return false;
    };
    if !refs
        .get_decl_references(&file, &decl)
        .is_some_and(|references| !references.mutable)
    {
        return false;
    }
    let node = crate::LuaInferenceNodeId::Definition(crate::LuaDefinitionId::Declaration(decl));
    db.get_inference_fact(&node).is_some_and(|fact| {
        matches!(fact.typ(), LuaType::Union(_))
            && fact
                .provenance()
                .iter()
                .any(|step| step.event.kind == crate::LuaInferenceProvenanceKind::UnguardedChild)
    })
}

fn agreed_heuristic_call_slot(
    db: &DbIndex,
    branches: &crate::LuaUnionType,
    syntactic_slot: usize,
    colon_call: bool,
) -> Option<LuaType> {
    let mut agreed = None;
    let form_slot = |colon_define| match (colon_define, colon_call) {
        (true, false) => syntactic_slot.checked_sub(1),
        (false, true) => syntactic_slot.checked_add(1),
        _ => Some(syntactic_slot),
    };
    for branch in branches.types() {
        let (typ, optional) = match branch {
            LuaType::Signature(id) => {
                let signature = db.get_signature_index().get(id)?;
                if signature.is_generic()
                    || signature.is_vararg
                    || !signature.overloads().is_empty()
                {
                    return None;
                }
                let param =
                    signature.get_param_info_by_id(form_slot(signature.is_colon_define)?)?;
                (&param.type_ref, param.default_value.is_some())
            }
            LuaType::DocFunction(doc) if !doc.is_variadic() && !doc.contain_tpl() => {
                let i = form_slot(doc.is_colon_define())?;
                let typ = doc.get_params().get(i)?.1.as_ref()?;
                (
                    typ,
                    doc.get_optional_params().get(i).copied().unwrap_or(false),
                )
            }
            _ => return None,
        };
        if typ.is_unknown() || typ.is_any() || typ.is_never() || typ.contain_tpl() {
            return None;
        }
        let proposal = (typ, optional);
        if agreed.is_some_and(|prior| prior != proposal) {
            return None;
        }
        agreed = Some(proposal);
    }
    agreed.map(|(typ, _)| typ.clone())
}
