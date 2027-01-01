use std::cell::{LazyCell, OnceCell};
use std::ops::Deref;
use std::sync::Arc;

// Every set below is a cycle guard for a graph walk: membership only, never
// iterated, so the hasher cannot reach a result.
use rustc_hash::FxHashMap;
use rustc_hash::FxHashSet as HashSet;
use smol_str::SmolStr;

use glua_parser::{
    BinaryOperator, LuaAssignStat, LuaAstNode, LuaAstPtr, LuaBlock, LuaCallExpr, LuaChunk,
    LuaClosureExpr, LuaExpr, LuaFuncStat, LuaIndexExpr, LuaIndexKey, LuaLiteralToken,
    LuaLocalFuncStat, LuaStat, LuaVarExpr, NumberResult, PathTrait, UnaryOperator,
};
use rowan::{TextRange, TextSize};

use crate::{
    AssignVarHint, CacheEntry, DbIndex, FileId, FlowAntecedent, FlowId, FlowNode, FlowNodeKind,
    FlowTree, GlobalId, GmodRealm, InferFailReason, LuaArrayType, LuaDeclId, LuaInferCache,
    LuaMemberId, LuaMemberKey, LuaMemberOwner, LuaSemanticDeclId, LuaSignatureId, LuaType,
    LuaTypeCache, LuaTypeDeclId, LuaTypeOwner, LuaUnionType, TypeOps,
    compilation::analyzer::gmod::realm_from_condition,
    infer_expr,
    semantic::cache::{FlowOrigin, VarRefCacheKey},
    semantic::gmod_call_effect::{GmodCallWriteEffect, gmod_call_write_effect},
    semantic::infer::{
        InferResult, VarRefId, infer_expr_list_value_type_at,
        infer_name::infer_global_type_cached,
        infer_param_with_cache,
        narrow::{
            ResultTypeOrContinue,
            condition_flow::{
                InferConditionFlow, asserted_call_type, get_type_after_asserting_call,
                get_type_at_condition_flow,
            },
            flow_skip::{FlowSkip, condition_reaches_var_ref},
            get_single_antecedent,
            get_type_at_cast_flow::get_type_at_cast_flow,
            get_var_ref_type, narrow_direct_name_false_or_nil, narrow_down_type,
            remove_false_or_nil,
            var_ref_id::{
                get_var_expr_var_ref_id, is_immutable_direct_lexical_decl,
                is_untyped_param_rooted_index,
            },
            var_ref_passed_to_call,
        },
    },
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum FlowWalkMode {
    Normal,
    ClosureBaseline,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct FlowWalkPolicy {
    origin: FlowOrigin,
    mode: FlowWalkMode,
}

impl FlowWalkPolicy {
    pub(super) fn normal(origin: FlowOrigin) -> Self {
        Self {
            origin,
            mode: FlowWalkMode::Normal,
        }
    }

    fn with_mode(self, mode: FlowWalkMode) -> Self {
        Self { mode, ..self }
    }

    pub(super) fn memo_policy(self) -> (FlowOrigin, bool) {
        (self.origin, self.is_closure_baseline())
    }

    fn is_normal(self) -> bool {
        self.mode == FlowWalkMode::Normal
    }

    fn is_closure_baseline(self) -> bool {
        self.mode == FlowWalkMode::ClosureBaseline
    }
}

pub fn get_type_at_flow(
    db: &DbIndex,
    tree: &FlowTree,
    cache: &mut LuaInferCache,
    root: &LuaChunk,
    var_ref_id: &VarRefId,
    flow_id: FlowId,
) -> InferResult {
    get_type_at_flow_with_origin(db, tree, cache, root, var_ref_id, flow_id, FlowOrigin::Real)
}

const FLOW_VALUE_SLOTS: usize = 64;

thread_local! {
    // This is only a flyweight for immutable payloads. The actual flow memo
    // keeps its own key, analysis origin and dependency witness.
    static FLOW_VALUE_PAYLOADS: std::cell::RefCell<[Option<Arc<LuaType>>; FLOW_VALUE_SLOTS]> =
        const { std::cell::RefCell::new([const { None }; FLOW_VALUE_SLOTS]) };
    static FLOW_NO_RESULT: Arc<InferFailReason> = Arc::new(InferFailReason::None);
    static FLOW_ABSENT_FIELD: Arc<InferFailReason> = Arc::new(InferFailReason::FieldNotFound);
}

fn flow_value_payload(ty: &LuaType) -> Arc<LuaType> {
    // Cheap exact identity and bounded retention. In particular do not hash
    // or retain large structural values, and do not coalesce float literals.
    if !matches!(
        ty,
        LuaType::Unknown
            | LuaType::Any
            | LuaType::Nil
            | LuaType::Table
            | LuaType::Userdata
            | LuaType::Function
            | LuaType::Thread
            | LuaType::Boolean
            | LuaType::String
            | LuaType::Integer
            | LuaType::Number
            | LuaType::Io
            | LuaType::SelfInfer
            | LuaType::Global
            | LuaType::Never
            | LuaType::BooleanConst(_)
            | LuaType::IntegerConst(_)
            | LuaType::Ref(_)
            | LuaType::Def(_)
    ) {
        return Arc::new(ty.clone());
    }
    use std::hash::BuildHasher;
    let slot = rustc_hash::FxBuildHasher.hash_one(ty) as usize % FLOW_VALUE_SLOTS;
    FLOW_VALUE_PAYLOADS.with_borrow_mut(|values| {
        let cell = &mut values[slot];
        if let Some(cached) = cell
            && cached.as_ref() == ty
        {
            return Arc::clone(cached);
        }
        let payload = Arc::new(ty.clone());
        *cell = Some(Arc::clone(&payload));
        payload
    })
}

fn flow_error_payload(reason: &InferFailReason) -> Arc<InferFailReason> {
    match reason {
        InferFailReason::None => FLOW_NO_RESULT.with(Arc::clone),
        InferFailReason::FieldNotFound => FLOW_ABSENT_FIELD.with(Arc::clone),
        other => Arc::new(other.clone()),
    }
}

#[test]
fn flow_payloads_share_exact_values_only() {
    for ty in [LuaType::Nil, LuaType::Unknown, LuaType::IntegerConst(0)] {
        let first = flow_value_payload(&ty);
        let again = flow_value_payload(&ty);
        assert!(Arc::ptr_eq(&first, &again));
        assert_eq!(&*first, &ty);
    }
    for ty in [LuaType::FloatConst(-0.0), LuaType::FloatConst(0.0)] {
        let first = flow_value_payload(&ty);
        let again = flow_value_payload(&ty);
        assert!(!Arc::ptr_eq(&first, &again));
        let (LuaType::FloatConst(left), LuaType::FloatConst(right)) = (&*first, ty) else {
            unreachable!("float payload changed variant");
        };
        assert_eq!(left.to_bits(), right.to_bits());
    }
}

pub fn get_type_at_flow_with_origin(
    db: &DbIndex,
    tree: &FlowTree,
    cache: &mut LuaInferCache,
    root: &LuaChunk,
    var_ref_id: &VarRefId,
    flow_id: FlowId,
    flow_origin: FlowOrigin,
) -> InferResult {
    let policy = FlowWalkPolicy::normal(flow_origin);
    let query_realm = cache.query_realm().unwrap_or_else(|| {
        db.get_gmod_infer_index()
            .get_realm_at_offset(&cache.get_file_id(), var_ref_id.get_position())
    });
    // Build once per query: the walk below touches the cache at every node.
    let cache_key = VarRefCacheKey::from(var_ref_id);
    let flow_id = FlowSkip::new(db, cache.get_file_id(), tree, root, var_ref_id).next_stop(flow_id);
    cache.watch_reuse();
    // Check cache for both success and error results. The shared entries
    // only bump a refcount here; the owned type is cloned once on return.
    match cache.get_flow_cache_with_origin_by_key(&cache_key, flow_id, query_realm, policy.origin) {
        Some(CacheEntry::Cache(narrow_type)) => {
            let narrow_type = narrow_type.as_ref().clone();
            cache.check_reuse((var_ref_id, flow_id), &narrow_type, |fresh| {
                get_type_at_flow_with_origin(
                    db,
                    tree,
                    fresh,
                    root,
                    var_ref_id,
                    flow_id,
                    flow_origin,
                )
                .ok()
            });
            return Ok(narrow_type);
        }
        Some(CacheEntry::Error(reason)) => {
            if !crate::db_index::derivation::recording()
                && let InferFailReason::UnResolveDeclType(decl_id) = &**reason
                && db
                    .get_type_index()
                    .get_type_cache(&(*decl_id).into())
                    .is_some()
            {
                // Stale error outside a tracked derivation run: fall through to re-walk.
            } else {
                return Err(InferFailReason::clone(reason));
            }
        }
        _ => {}
    }
    crate::profile::work::computed(crate::profile::work::Work::Flow, || {
        (
            cache.get_file_id(),
            flow_id,
            &cache_key,
            query_realm,
            policy.origin,
            cache.keyed_origin(&cache_key),
        )
    });
    // Reuse allocations across queries, including nested walks through merge
    // points.
    let mut visited_flow_ids = cache.take_flow_walk_scratch();
    let frame = crate::db_index::derivation::open_frame_absorbing(LuaInferCache::flow_context_key(
        &cache_key,
    ));
    if policy.is_normal() {
        cache.begin_normal_flow_walk(cache_key.clone(), query_realm, policy.origin);
    }
    let result = get_type_at_flow_walk(
        db,
        tree,
        cache,
        root,
        var_ref_id,
        &cache_key,
        query_realm,
        flow_id,
        &mut visited_flow_ids,
        policy.clone(),
        true,
    );
    if policy.is_normal() {
        cache.end_normal_flow_walk(&visited_flow_ids);
    }
    let provenance = cache.close_frame(frame);
    // RecursiveInfer errors are transient (cycle detection) and must NOT be
    // cached — they'd poison future non-recursive queries.
    match &result {
        Ok(ty) => {
            // One deep clone into a shared entry; the fan-out below only
            // bumps the refcount instead of cloning the type per node.
            let entry = CacheEntry::Cache(flow_value_payload(ty));
            cache.set_flow_cache_batch_with_origin_by_key(
                &cache_key,
                &visited_flow_ids,
                flow_id,
                query_realm,
                policy.origin,
                entry,
                provenance,
            );
        }
        Err(InferFailReason::RecursiveInfer) => {
            // Don't cache — this is a transient cycle-detection signal.
        }
        Err(reason) => {
            let entry = CacheEntry::Error(flow_error_payload(reason));
            cache.set_flow_cache_batch_with_origin_by_key(
                &cache_key,
                &visited_flow_ids,
                flow_id,
                query_realm,
                policy.origin,
                entry,
                provenance,
            );
        }
    }

    cache.return_flow_walk_scratch(visited_flow_ids);
    result
}

#[cfg(test)]
thread_local! {
    /// Flow nodes evaluated one by one, on this thread.
    pub(crate) static FLOW_NODES_EVALUATED: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// Closure-baseline walks that missed the memo, on this thread.
    ///
    /// The memo turns a per-path derivation into a per-merge-point one, and the
    /// difference is a count, not a duration — asserting on the count instead of
    /// on wall-clock keeps the guard immune to how loaded the machine is. A
    /// single-file `VirtualWorkspace` analyses inline, so the walks land on the
    /// thread that asked for them and one test cannot see another's.
    pub(crate) static BASELINE_FLOW_WALKS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

pub(super) fn get_type_at_flow_in_mode(
    db: &DbIndex,
    tree: &FlowTree,
    cache: &mut LuaInferCache,
    root: &LuaChunk,
    var_ref_id: &VarRefId,
    flow_id: FlowId,
    policy: FlowWalkPolicy,
) -> InferResult {
    match policy.mode {
        FlowWalkMode::Normal => {
            get_type_at_flow_with_origin(db, tree, cache, root, var_ref_id, flow_id, policy.origin)
        }
        FlowWalkMode::ClosureBaseline => {
            let query_realm = cache.query_realm().unwrap_or_else(|| {
                db.get_gmod_infer_index()
                    .get_realm_at_offset(&cache.get_file_id(), var_ref_id.get_position())
            });
            let memo_key = (
                VarRefCacheKey::from(var_ref_id),
                (flow_id, query_realm, policy.origin),
            );
            if cache.baseline_flow_depth != 0 && cache.baseline_root.as_ref() != Some(&memo_key.0) {
                let suspended = cache.suspend_baseline();
                let result =
                    get_type_at_flow_in_mode(db, tree, cache, root, var_ref_id, flow_id, policy);
                cache.resume_baseline(suspended);
                return result;
            }
            if let Some(cached) = cache.baseline_flow_memo.get(&memo_key) {
                crate::db_index::derivation::consult_scope(cache.baseline_scope);
                return cached.clone();
            }

            #[cfg(test)]
            BASELINE_FLOW_WALKS.with(|walks| walks.set(walks.get() + 1));

            if cache.baseline_flow_depth == 0 {
                cache.baseline_scope = crate::db_index::derivation::scope_mark();
                cache.baseline_root = Some(memo_key.0.clone());
            }
            cache.baseline_flow_depth += 1;
            let mut visited_flow_ids = Vec::new();
            let result = get_type_at_flow_walk(
                db,
                tree,
                cache,
                root,
                var_ref_id,
                &memo_key.0,
                query_realm,
                flow_id,
                &mut visited_flow_ids,
                policy,
                false,
            );
            if !matches!(&result, Err(InferFailReason::RecursiveInfer)) {
                cache.baseline_flow_memo.insert(memo_key, result.clone());
            }
            cache.baseline_flow_depth -= 1;
            if cache.baseline_flow_depth == 0 {
                cache.baseline_flow_memo.clear();
                cache.baseline_root = None;
            }
            result
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn get_type_at_immutable_closure_condition(
    db: &DbIndex,
    tree: &FlowTree,
    cache: &mut LuaInferCache,
    root: &LuaChunk,
    var_ref_id: &VarRefId,
    flow_id: FlowId,
    flow_node: &FlowNode,
    mut condition: LuaExpr,
    mut condition_flow: InferConditionFlow,
    policy: FlowWalkPolicy,
) -> Result<Option<LuaType>, InferFailReason> {
    if !is_immutable_direct_lexical_decl(db, var_ref_id) {
        return Ok(None);
    }

    loop {
        condition = strip_condition_parens(condition)?;
        let LuaExpr::UnaryExpr(unary_expr) = condition else {
            break;
        };
        if unary_expr
            .get_op_token()
            .is_none_or(|token| token.get_op() != UnaryOperator::OpNot)
        {
            return Ok(None);
        }
        let Some(inner_expr) = unary_expr.get_expr() else {
            return Ok(None);
        };
        condition = inner_expr;
        condition_flow = condition_flow.get_negated();
    }

    match condition {
        LuaExpr::NameExpr(name_expr) => {
            if !condition_name_matches_var_ref(db, cache, name_expr, var_ref_id) {
                return Ok(None);
            }
            let antecedent_type = get_antecedent_type_for_flow_node(
                db, tree, cache, root, var_ref_id, flow_id, flow_node, policy,
            )?;
            Ok(Some(match condition_flow {
                InferConditionFlow::TrueCondition => remove_false_or_nil(antecedent_type),
                InferConditionFlow::FalseCondition => {
                    narrow_direct_name_false_or_nil(db, antecedent_type)
                }
            }))
        }
        LuaExpr::BinaryExpr(binary_expr) => {
            let Some(op_token) = binary_expr.get_op_token() else {
                return Ok(None);
            };
            let op = op_token.get_op();
            if !matches!(op, BinaryOperator::OpEq | BinaryOperator::OpNe) {
                return Ok(None);
            }
            let Some((left, right)) = binary_expr.get_exprs() else {
                return Ok(None);
            };
            let exact_type = if condition_expr_matches_var_ref(db, cache, left.clone(), var_ref_id)
            {
                falsey_condition_literal_type(right)
            } else if condition_expr_matches_var_ref(db, cache, right.clone(), var_ref_id) {
                falsey_condition_literal_type(left)
            } else {
                None
            };
            let Some(exact_type) = exact_type else {
                return Ok(None);
            };

            let antecedent_type = get_antecedent_type_for_flow_node(
                db, tree, cache, root, var_ref_id, flow_id, flow_node, policy,
            )?;
            let equality_holds = matches!(condition_flow, InferConditionFlow::TrueCondition)
                == matches!(op, BinaryOperator::OpEq);
            let narrowed = if equality_holds {
                TypeOps::Intersect.apply(db, &antecedent_type, &exact_type)
            } else {
                TypeOps::Remove.apply(db, &antecedent_type, &exact_type)
            };
            Ok(Some(narrowed))
        }
        LuaExpr::CallExpr(call_expr) => match get_type_at_condition_flow(
            db,
            tree,
            cache,
            root,
            var_ref_id,
            flow_id,
            flow_node,
            LuaExpr::CallExpr(call_expr),
            condition_flow,
            policy,
        )? {
            ResultTypeOrContinue::Result(condition_type) => Ok(Some(condition_type)),
            ResultTypeOrContinue::Continue => Ok(None),
        },
        _ => Ok(None),
    }
}

fn strip_condition_parens(mut expr: LuaExpr) -> Result<LuaExpr, InferFailReason> {
    while let LuaExpr::ParenExpr(paren_expr) = expr {
        expr = paren_expr.get_expr().ok_or(InferFailReason::None)?;
    }
    Ok(expr)
}

fn condition_name_matches_var_ref(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    name_expr: glua_parser::LuaNameExpr,
    var_ref_id: &VarRefId,
) -> bool {
    get_var_expr_var_ref_id(db, cache, LuaExpr::NameExpr(name_expr))
        .is_some_and(|condition_ref| condition_ref == *var_ref_id)
}

fn condition_expr_matches_var_ref(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    expr: LuaExpr,
    var_ref_id: &VarRefId,
) -> bool {
    let Ok(LuaExpr::NameExpr(name_expr)) = strip_condition_parens(expr) else {
        return false;
    };
    condition_name_matches_var_ref(db, cache, name_expr, var_ref_id)
}

fn falsey_condition_literal_type(expr: LuaExpr) -> Option<LuaType> {
    let Ok(LuaExpr::LiteralExpr(literal_expr)) = strip_condition_parens(expr) else {
        return None;
    };
    match literal_expr.get_literal()? {
        LuaLiteralToken::Nil(_) => Some(LuaType::Nil),
        LuaLiteralToken::Bool(token) if !token.is_true() => Some(LuaType::BooleanConst(false)),
        _ => None,
    }
}

/// Inner walk loop for `get_type_at_flow`.
fn get_type_at_flow_walk(
    db: &DbIndex,
    tree: &FlowTree,
    cache: &mut LuaInferCache,
    root: &LuaChunk,
    var_ref_id: &VarRefId,
    cache_key: &VarRefCacheKey,
    query_realm: GmodRealm,
    initial_flow_id: FlowId,
    visited_flow_ids: &mut Vec<FlowId>,
    policy: FlowWalkPolicy,
    initial_missed: bool,
) -> InferResult {
    let mut antecedent_flow_id = initial_flow_id;
    // A missed start is a stop already.
    let mut skip_lookup = initial_missed;
    let numeric_index_query = OnceCell::new();
    let has_special_call_effect = OnceCell::new();
    let passed_to_call = OnceCell::new();
    let skip = FlowSkip::new(db, cache.get_file_id(), tree, root, var_ref_id);
    loop {
        let calls_passed = !skip_lookup;
        if calls_passed {
            antecedent_flow_id = skip.next_stop_past_calls(cache, antecedent_flow_id);
        }
        #[cfg(test)]
        FLOW_NODES_EVALUATED.with(|nodes| nodes.set(nodes.get() + 1));
        // Check cache for intermediate flow nodes (both success and error).
        // This is critical for performance in large files where many walks
        // share overlapping flow chains. The caller has already missed on the
        // initial node when `initial_missed` is set.
        if policy.is_normal() && !std::mem::take(&mut skip_lookup) {
            match cache.get_flow_cache_with_origin_by_key(
                cache_key,
                antecedent_flow_id,
                query_realm,
                policy.origin,
            ) {
                Some(CacheEntry::Cache(cached_type)) => {
                    return Ok(cached_type.as_ref().clone());
                }
                Some(CacheEntry::Error(reason)) => {
                    if !crate::db_index::derivation::recording()
                        && let InferFailReason::UnResolveDeclType(decl_id) = &**reason
                        && db
                            .get_type_index()
                            .get_type_cache(&(*decl_id).into())
                            .is_some()
                    {
                        // Stale error outside a tracked derivation run: continue walking.
                    } else {
                        return Err(InferFailReason::clone(reason));
                    }
                }
                _ => {}
            }
        }
        if policy.is_normal() {
            if !cache.mark_normal_flow_visited(antecedent_flow_id) {
                crate::db_index::derivation::taint();
                return Err(InferFailReason::RecursiveInfer);
            }
            visited_flow_ids.push(antecedent_flow_id);
        }

        let flow_node = &tree
            .get_flow_node(antecedent_flow_id)
            .ok_or(InferFailReason::None)?;
        match &flow_node.kind {
            FlowNodeKind::Start | FlowNodeKind::Unreachable => {
                return get_var_ref_type(db, cache, var_ref_id);
            }
            FlowNodeKind::ClosureEntry(position) => {
                // Route through the modal entry so the closure-baseline memo
                // survives nested merge walks.
                let antecedent_flow_id = get_single_antecedent(tree, flow_node)?;
                let baseline = get_type_at_flow_in_mode(
                    db,
                    tree,
                    cache,
                    root,
                    var_ref_id,
                    antecedent_flow_id,
                    policy.with_mode(FlowWalkMode::ClosureBaseline),
                )?;
                return captured_local_baseline(db, cache, root, var_ref_id, *position, baseline);
            }
            FlowNodeKind::LoopLabel | FlowNodeKind::Break | FlowNodeKind::Return => {
                if let Some(merged_type) = try_get_multi_antecedent_type(
                    db,
                    tree,
                    cache,
                    root,
                    var_ref_id,
                    antecedent_flow_id,
                    flow_node,
                    policy,
                )? {
                    return Ok(merged_type);
                }
                antecedent_flow_id = get_single_antecedent(tree, flow_node)?;
            }
            FlowNodeKind::BranchLabel | FlowNodeKind::NamedLabel => {
                if matches!(flow_node.kind, FlowNodeKind::BranchLabel)
                    && let Some(info) = tree.get_branch_label_info(antecedent_flow_id)
                {
                    let can_skip = !branch_can_narrow_var_ref(db, info, var_ref_id);

                    if can_skip
                        && all_branch_antecedents_alive(tree, flow_node)
                        && !branch_has_relevant_special_call_effects(
                            db, tree, cache, root, flow_node, info, var_ref_id,
                        )
                    {
                        antecedent_flow_id = info.common_predecessor;
                        continue;
                    }
                }

                return merge_antecedent_types(
                    db,
                    tree,
                    cache,
                    root,
                    var_ref_id,
                    antecedent_flow_id,
                    flow_node,
                    policy,
                );
            }
            FlowNodeKind::DeclPosition(position) => {
                if var_ref_id
                    .position_in(cache.get_file_id())
                    .is_some_and(|own| *position <= own)
                {
                    if var_ref_id.is_self_ref()
                        && cache
                            .self_base_seed
                            .as_ref()
                            .is_some_and(|(seed_ref, _)| seed_ref == var_ref_id)
                    {
                        return get_var_ref_type(db, cache, var_ref_id);
                    }
                    if let Some(decl_id) = var_ref_id.get_decl_id_ref()
                        && should_defer_uninitialized_local_decl_type(db, decl_id)
                    {
                        if policy.is_closure_baseline() {
                            let baseline_type = get_var_ref_type(db, cache, var_ref_id)
                                .map(|typ| TypeOps::Union.apply(db, &typ, &LuaType::Nil));
                            return baseline_type;
                        }
                        return Err(InferFailReason::UnResolveDeclType(decl_id));
                    }

                    match get_decl_position_var_ref_type(db, cache, var_ref_id) {
                        Ok(var_type) => {
                            if var_ref_id
                                .get_decl_id_ref()
                                .map(|decl_id| decl_id.into())
                                .and_then(|owner| db.get_type_index().get_type_cache(&owner))
                                .is_some_and(|type_cache| type_cache.is_doc())
                            {
                                return Ok(var_type);
                            }

                            if should_retry_decl_initializer_type(&var_type)
                                && let Ok(Some(init_type)) =
                                    try_infer_decl_initializer_type(db, cache, root, var_ref_id)
                                && !should_retry_decl_initializer_type(&init_type)
                            {
                                return Ok(init_type);
                            }

                            if !policy.is_closure_baseline()
                                && let Some(init_type) = initializer_type_a_later_write_displaced(
                                    db, cache, root, var_ref_id, &var_type,
                                )
                            {
                                return Ok(init_type);
                            }

                            return Ok(var_type);
                        }
                        Err(err) => {
                            if let Some(init_type) =
                                try_infer_decl_initializer_type(db, cache, root, var_ref_id)?
                            {
                                return Ok(init_type);
                            }

                            return Err(err);
                        }
                    }
                } else {
                    if let Some(merged_type) = try_get_multi_antecedent_type(
                        db,
                        tree,
                        cache,
                        root,
                        var_ref_id,
                        antecedent_flow_id,
                        flow_node,
                        policy,
                    )? {
                        return Ok(merged_type);
                    }
                    antecedent_flow_id = get_single_antecedent(tree, flow_node)?;
                }
            }
            FlowNodeKind::Assignment(assign_ptr, assign_hint) => {
                if let Some(decl_id) = var_ref_id.get_decl_id_ref()
                    && let Some(target) = tree
                        .get_assignment_flow_info(antecedent_flow_id)
                        .and_then(|info| {
                            info.name_targets
                                .iter()
                                .find(|target| target.decl_id == decl_id)
                        })
                    && let Some(fact) = db.get_type_index().get_definition_fact(
                        &crate::LuaDefinitionId::Assignment {
                            file_id: decl_id.file_id,
                            assignment: assign_ptr.get_syntax_id(),
                            target_idx: target.target_idx,
                        },
                    )
                {
                    return Ok(fact.typ().clone());
                }

                let can_match_assignment = matches!(
                    (assign_hint, var_ref_id),
                    (AssignVarHint::Mixed, _)
                        | (AssignVarHint::NameOnly, VarRefId::VarRef(_))
                        | (AssignVarHint::NameOnly, VarRefId::GlobalName(_, _))
                        | (AssignVarHint::NameOnly, VarRefId::SelfRef(_))
                        | (AssignVarHint::NameOnly, VarRefId::IndexRef(_, _))
                        | (AssignVarHint::IndexOnly, VarRefId::IndexRef(_, _))
                ) || (matches!(assign_hint, AssignVarHint::IndexOnly)
                    && numeric_index_query
                        .get_or_init(|| {
                            numeric_table_index_query(db, cache, root, var_ref_id, cache_key)
                        })
                        .is_some());

                if !can_match_assignment {
                    if let Some(merged_type) = try_get_multi_antecedent_type(
                        db,
                        tree,
                        cache,
                        root,
                        var_ref_id,
                        antecedent_flow_id,
                        flow_node,
                        policy,
                    )? {
                        return Ok(merged_type);
                    }
                    antecedent_flow_id = get_single_antecedent(tree, flow_node)?;
                    continue;
                }

                if assignment_flow_info_cannot_match(tree, antecedent_flow_id, var_ref_id)
                    && numeric_index_query
                        .get_or_init(|| {
                            numeric_table_index_query(db, cache, root, var_ref_id, cache_key)
                        })
                        .is_none()
                {
                    if let Some(merged_type) = try_get_multi_antecedent_type(
                        db,
                        tree,
                        cache,
                        root,
                        var_ref_id,
                        antecedent_flow_id,
                        flow_node,
                        policy,
                    )? {
                        return Ok(merged_type);
                    }
                    antecedent_flow_id = get_single_antecedent(tree, flow_node)?;
                    continue;
                }

                let assign_stat = tree
                    .node_for_ptr(antecedent_flow_id, assign_ptr, root)
                    .ok_or(InferFailReason::None)?;
                let result_or_continue = get_type_at_assign_stat(
                    db,
                    tree,
                    cache,
                    root,
                    var_ref_id,
                    antecedent_flow_id,
                    flow_node,
                    assign_stat,
                    &numeric_index_query,
                    cache_key,
                    policy,
                )?;

                if let ResultTypeOrContinue::Result(assign_type) = result_or_continue {
                    if policy.origin == FlowOrigin::WithInstalledAlternatives
                        && let Some(CacheEntry::Cache(installed)) =
                            cache.get_index_ref_origin_type_cache(var_ref_id)
                    {
                        return Ok(TypeOps::Union.apply(db, &assign_type, installed));
                    }
                    return Ok(assign_type);
                } else {
                    if let Some(merged_type) = try_get_multi_antecedent_type(
                        db,
                        tree,
                        cache,
                        root,
                        var_ref_id,
                        antecedent_flow_id,
                        flow_node,
                        policy,
                    )? {
                        return Ok(merged_type);
                    }
                    antecedent_flow_id = get_single_antecedent(tree, flow_node)?;
                }
            }
            FlowNodeKind::Call(call_ptr) => {
                if !calls_passed {
                    let next = skip.next_stop_past_calls(cache, antecedent_flow_id);
                    if next != antecedent_flow_id {
                        antecedent_flow_id = next;
                        continue;
                    }
                }
                if call_returns_never(db, tree, cache, root, antecedent_flow_id, call_ptr) {
                    return Ok(LuaType::Never);
                }
                let call_expr = tree
                    .node_for_ptr(antecedent_flow_id, call_ptr, root)
                    .ok_or(InferFailReason::None)?;

                // Statement form only: a `setmetatable` in value position
                // (`return setmetatable(t, mt), t.field`) binds through the
                // call's own return type, and narrowing the local there picks
                // one backing literal for reads that still see every write.
                if policy.origin != FlowOrigin::WithoutStatementMetatable
                    && crate::compilation::analyzer::is_bound_setmetatable_call(
                        db,
                        cache.get_file_id(),
                        &call_expr,
                    )
                    && call_expr
                        .syntax()
                        .parent()
                        .and_then(glua_parser::LuaCallExprStat::cast)
                        .is_some()
                    && let Some(target) = call_expr
                        .get_args_list()
                        .and_then(|args| args.get_args().next())
                    && get_var_expr_var_ref_id(db, cache, target).as_ref() == Some(var_ref_id)
                    && let Some(statement) =
                        crate::semantic::infer::infer_call::infer_setmetatable_statement_type(
                            db, cache, &call_expr,
                        )
                {
                    return Ok(match statement {
                        crate::semantic::infer::infer_call::StatementMetatableType::Narrowed(
                            narrowed,
                        ) => narrowed,
                        // A later binding with no usable `__index` replaces the
                        // metatable: inheritance from an earlier one stops here.
                        crate::semantic::infer::infer_call::StatementMetatableType::NoIndex => {
                            // Follow reaching writes, not the declared type or
                            // an earlier statement-derived prototype.
                            let antecedent = get_single_antecedent(tree, flow_node)?;
                            let own = get_type_at_flow_in_mode(
                                db,
                                tree,
                                cache,
                                root,
                                var_ref_id,
                                antecedent,
                                FlowWalkPolicy {
                                    origin: FlowOrigin::WithoutStatementMetatable,
                                    ..policy
                                },
                            )?;
                            match own {
                                LuaType::Instance(instance) => {
                                    LuaType::TableConst(instance.get_range().clone())
                                }
                                _ => own,
                            }
                        }
                    });
                }

                // Only an argument can be asserted, and the binder records
                // what call statements pass: a call passing nothing naming the
                // variable is passed by without resolving what it calls.
                if (policy.is_normal() || is_immutable_direct_lexical_decl(db, var_ref_id))
                    && *passed_to_call.get_or_init(|| {
                        var_ref_passed_to_call(db, tree.get_narrowing_capability(), var_ref_id)
                    })
                    && let Some(asserted_type) = get_type_after_asserting_call(
                        db,
                        tree,
                        cache,
                        root,
                        var_ref_id,
                        flow_node,
                        &call_expr,
                        policy.clone(),
                    )?
                {
                    return Ok(asserted_type);
                }

                let file_id = cache.get_file_id();
                if *has_special_call_effect.get_or_init(|| {
                    db.get_flow_index()
                        .has_special_call_effect_for(&file_id, var_ref_id)
                }) && let Some(effects) = db
                    .get_flow_index()
                    .get_special_call_effects(&file_id, call_expr.get_position())
                {
                    let mut effect_type = None;
                    for effect in effects {
                        if effect.narrows(var_ref_id) {
                            effect_type = Some(match effect_type {
                                Some(current_type) => {
                                    TypeOps::Union.apply(db, &current_type, &effect.type_ref)
                                }
                                None => effect.type_ref.clone(),
                            });
                        }
                    }
                    if let Some(effect_type) = effect_type {
                        return Ok(effect_type);
                    }
                }

                let numeric_query = numeric_index_query.get_or_init(|| {
                    numeric_table_index_query(db, cache, root, var_ref_id, cache_key)
                });
                if let Some(populated_type) = try_get_numeric_range_table_arg_population_type(
                    db,
                    cache,
                    root,
                    var_ref_id,
                    call_expr.clone(),
                    numeric_query.as_ref(),
                )? {
                    return Ok(populated_type);
                }

                if numeric_query.is_some() {
                    return get_var_ref_type(db, cache, var_ref_id);
                }

                if let Some(merged_type) = try_get_multi_antecedent_type(
                    db,
                    tree,
                    cache,
                    root,
                    var_ref_id,
                    antecedent_flow_id,
                    flow_node,
                    policy,
                )? {
                    return Ok(merged_type);
                }
                antecedent_flow_id = get_single_antecedent(tree, flow_node)?;
            }
            FlowNodeKind::ImplFunc(func_ptr) => {
                let func_stat = tree
                    .node_for_ptr(antecedent_flow_id, func_ptr, root)
                    .ok_or(InferFailReason::None)?;
                let Some(func_name) = func_stat.get_func_name() else {
                    if let Some(merged_type) = try_get_multi_antecedent_type(
                        db,
                        tree,
                        cache,
                        root,
                        var_ref_id,
                        antecedent_flow_id,
                        flow_node,
                        policy,
                    )? {
                        return Ok(merged_type);
                    }
                    antecedent_flow_id = get_single_antecedent(tree, flow_node)?;
                    continue;
                };

                let Some(ref_id) = get_var_expr_var_ref_id(db, cache, func_name.to_expr()) else {
                    if let Some(merged_type) = try_get_multi_antecedent_type(
                        db,
                        tree,
                        cache,
                        root,
                        var_ref_id,
                        antecedent_flow_id,
                        flow_node,
                        policy,
                    )? {
                        return Ok(merged_type);
                    }
                    antecedent_flow_id = get_single_antecedent(tree, flow_node)?;
                    continue;
                };

                if ref_id == *var_ref_id {
                    if matches!(var_ref_id, VarRefId::VarRef(_)) {
                        let Some(closure) = func_stat.get_closure() else {
                            return Err(InferFailReason::None);
                        };

                        return Ok(LuaType::Signature(LuaSignatureId::from_closure(
                            cache.get_file_id(),
                            &closure,
                        )));
                    }

                    // Only use the func-stat's signature when the member isn't
                    // already declared (origin type is Nil). For Def types with
                    // @field annotations, let the flow continue so the declared
                    // type is preserved instead of being overridden by the
                    // implementation signature.
                    let is_undeclared = cache
                        .get_index_ref_origin_type_cache(var_ref_id)
                        .is_some_and(|entry| matches!(entry, CacheEntry::Cache(t) if t.is_nil()));

                    if is_undeclared {
                        let Some(closure) = func_stat.get_closure() else {
                            return Err(InferFailReason::None);
                        };

                        return Ok(LuaType::Signature(LuaSignatureId::from_closure(
                            cache.get_file_id(),
                            &closure,
                        )));
                    }

                    antecedent_flow_id = get_single_antecedent(tree, flow_node)?;
                } else {
                    if let Some(merged_type) = try_get_multi_antecedent_type(
                        db,
                        tree,
                        cache,
                        root,
                        var_ref_id,
                        antecedent_flow_id,
                        flow_node,
                        policy,
                    )? {
                        return Ok(merged_type);
                    }
                    antecedent_flow_id = get_single_antecedent(tree, flow_node)?;
                }
            }
            FlowNodeKind::TrueCondition(condition_ptr) => {
                let cond_info = tree.get_condition_info(antecedent_flow_id);
                let can_narrow_var = cond_info.is_none_or(|info| {
                    info.may_narrow_never || condition_can_narrow_var_ref(db, info, var_ref_id)
                });
                if !can_narrow_var && cond_info.is_some_and(|info| !info.may_narrow_realm) {
                    if let Some(merged_type) = try_get_multi_antecedent_type(
                        db,
                        tree,
                        cache,
                        root,
                        var_ref_id,
                        antecedent_flow_id,
                        flow_node,
                        policy,
                    )? {
                        return Ok(merged_type);
                    }
                    antecedent_flow_id = get_single_antecedent(tree, flow_node)?;
                    continue;
                }
                let condition = tree.node_for_ptr(antecedent_flow_id, condition_ptr, root);
                if let Some(realm_type) = get_type_under_condition_realm(
                    db,
                    tree,
                    cache,
                    root,
                    var_ref_id,
                    antecedent_flow_id,
                    condition.as_ref(),
                    InferConditionFlow::TrueCondition,
                    query_realm,
                    policy,
                ) {
                    return realm_type;
                }
                if !can_narrow_var {
                    if let Some(merged_type) = try_get_multi_antecedent_type(
                        db,
                        tree,
                        cache,
                        root,
                        var_ref_id,
                        antecedent_flow_id,
                        flow_node,
                        policy,
                    )? {
                        return Ok(merged_type);
                    }
                    antecedent_flow_id = get_single_antecedent(tree, flow_node)?;
                    continue;
                }
                if policy.is_closure_baseline() {
                    if let Some(condition) = condition
                        && let Ok(Some(condition_type)) = get_type_at_immutable_closure_condition(
                            db,
                            tree,
                            cache,
                            root,
                            var_ref_id,
                            antecedent_flow_id,
                            flow_node,
                            condition,
                            InferConditionFlow::TrueCondition,
                            policy,
                        )
                    {
                        return Ok(condition_type);
                    }
                    if let Some(merged_type) = try_get_multi_antecedent_type(
                        db,
                        tree,
                        cache,
                        root,
                        var_ref_id,
                        antecedent_flow_id,
                        flow_node,
                        policy,
                    )? {
                        return Ok(merged_type);
                    }
                    antecedent_flow_id = get_single_antecedent(tree, flow_node)?;
                    continue;
                }

                let condition = condition.ok_or(InferFailReason::None)?;
                // Errors in condition evaluation (e.g. method not found) must not
                // propagate and corrupt the type of unrelated variables.  Treat them
                // as "condition cannot be used for narrowing" and fall through.
                let result_or_continue = match get_type_at_condition_flow(
                    db,
                    tree,
                    cache,
                    root,
                    var_ref_id,
                    antecedent_flow_id,
                    flow_node,
                    condition,
                    InferConditionFlow::TrueCondition,
                    policy,
                ) {
                    Ok(r) => r,
                    Err(_) => ResultTypeOrContinue::Continue,
                };

                if let ResultTypeOrContinue::Result(condition_type) = result_or_continue {
                    return Ok(condition_type);
                } else {
                    if let Some(merged_type) = try_get_multi_antecedent_type(
                        db,
                        tree,
                        cache,
                        root,
                        var_ref_id,
                        antecedent_flow_id,
                        flow_node,
                        policy,
                    )? {
                        return Ok(merged_type);
                    }
                    antecedent_flow_id = get_single_antecedent(tree, flow_node)?;
                }
            }
            FlowNodeKind::FalseCondition(condition_ptr) => {
                let cond_info = tree.get_condition_info(antecedent_flow_id);
                let can_narrow_var = cond_info.is_none_or(|info| {
                    info.may_narrow_never || condition_can_narrow_var_ref(db, info, var_ref_id)
                });
                if !can_narrow_var && cond_info.is_some_and(|info| !info.may_narrow_realm) {
                    if let Some(merged_type) = try_get_multi_antecedent_type(
                        db,
                        tree,
                        cache,
                        root,
                        var_ref_id,
                        antecedent_flow_id,
                        flow_node,
                        policy,
                    )? {
                        return Ok(merged_type);
                    }
                    antecedent_flow_id = get_single_antecedent(tree, flow_node)?;
                    continue;
                }
                let condition = tree.node_for_ptr(antecedent_flow_id, condition_ptr, root);
                if let Some(realm_type) = get_type_under_condition_realm(
                    db,
                    tree,
                    cache,
                    root,
                    var_ref_id,
                    antecedent_flow_id,
                    condition.as_ref(),
                    InferConditionFlow::FalseCondition,
                    query_realm,
                    policy,
                ) {
                    return realm_type;
                }
                if !can_narrow_var {
                    if let Some(merged_type) = try_get_multi_antecedent_type(
                        db,
                        tree,
                        cache,
                        root,
                        var_ref_id,
                        antecedent_flow_id,
                        flow_node,
                        policy,
                    )? {
                        return Ok(merged_type);
                    }
                    antecedent_flow_id = get_single_antecedent(tree, flow_node)?;
                    continue;
                }
                if policy.is_closure_baseline() {
                    if let Some(condition) = condition
                        && let Ok(Some(condition_type)) = get_type_at_immutable_closure_condition(
                            db,
                            tree,
                            cache,
                            root,
                            var_ref_id,
                            antecedent_flow_id,
                            flow_node,
                            condition,
                            InferConditionFlow::FalseCondition,
                            policy,
                        )
                    {
                        return Ok(condition_type);
                    }
                    if let Some(merged_type) = try_get_multi_antecedent_type(
                        db,
                        tree,
                        cache,
                        root,
                        var_ref_id,
                        antecedent_flow_id,
                        flow_node,
                        policy,
                    )? {
                        return Ok(merged_type);
                    }
                    antecedent_flow_id = get_single_antecedent(tree, flow_node)?;
                    continue;
                }

                let condition = condition.ok_or(InferFailReason::None)?;
                // Same defensive handling as TrueCondition above.
                let result_or_continue = match get_type_at_condition_flow(
                    db,
                    tree,
                    cache,
                    root,
                    var_ref_id,
                    antecedent_flow_id,
                    flow_node,
                    condition,
                    InferConditionFlow::FalseCondition,
                    policy,
                ) {
                    Ok(r) => r,
                    Err(_) => ResultTypeOrContinue::Continue,
                };
                if let ResultTypeOrContinue::Result(condition_type) = result_or_continue {
                    return Ok(condition_type);
                } else {
                    if let Some(merged_type) = try_get_multi_antecedent_type(
                        db,
                        tree,
                        cache,
                        root,
                        var_ref_id,
                        antecedent_flow_id,
                        flow_node,
                        policy,
                    )? {
                        return Ok(merged_type);
                    }
                    antecedent_flow_id = get_single_antecedent(tree, flow_node)?;
                }
            }
            FlowNodeKind::ForIStat(_) => {
                // todo check for `for i = 1, 10 do end`
                if let Some(merged_type) = try_get_multi_antecedent_type(
                    db,
                    tree,
                    cache,
                    root,
                    var_ref_id,
                    antecedent_flow_id,
                    flow_node,
                    policy,
                )? {
                    return Ok(merged_type);
                }
                antecedent_flow_id = get_single_antecedent(tree, flow_node)?;
            }
            FlowNodeKind::TagCast(cast_ast_ptr) => {
                let tag_cast = tree
                    .node_for_ptr(antecedent_flow_id, cast_ast_ptr, root)
                    .ok_or(InferFailReason::None)?;
                let cast_or_continue = get_type_at_cast_flow(
                    db, tree, cache, root, var_ref_id, flow_node, tag_cast, policy,
                )?;

                if let ResultTypeOrContinue::Result(cast_type) = cast_or_continue {
                    return Ok(cast_type);
                } else {
                    if let Some(merged_type) = try_get_multi_antecedent_type(
                        db,
                        tree,
                        cache,
                        root,
                        var_ref_id,
                        antecedent_flow_id,
                        flow_node,
                        policy,
                    )? {
                        return Ok(merged_type);
                    }
                    antecedent_flow_id = get_single_antecedent(tree, flow_node)?;
                }
            }
        }
    }
}

fn get_decl_position_var_ref_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    var_ref_id: &VarRefId,
) -> InferResult {
    if let Some(decl_id) = var_ref_id.get_decl_id_ref()
        && let Some(decl) = db.get_decl_index().get_decl(&decl_id)
    {
        if decl.is_param()
            && let Some(child_type) = super::unguarded_child_decl_type(db, decl.get_id())
        {
            return Ok(child_type);
        }

        if decl.is_param()
            && let Ok(param_type) = infer_param_with_cache(db, cache, decl)
        {
            return Ok(param_type);
        }
    }

    get_var_ref_type(db, cache, var_ref_id)
}

/// A local's declared value, or a loop variable's iterated one, that a later write displaced from its slot.
fn initializer_type_a_later_write_displaced(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    root: &LuaChunk,
    var_ref_id: &VarRefId,
    slot_type: &LuaType,
) -> Option<LuaType> {
    let decl_id = var_ref_id.get_decl_id_ref()?;
    let decl = db.get_decl_index().get_decl(&decl_id)?;
    if !matches!(decl.extra, crate::LuaDeclExtra::Local { .. })
        || !crate::is_informative_type(slot_type)
        || !db
            .get_reference_index()
            .get_decl_references(&decl_id.file_id, &decl_id)
            .is_some_and(|references| references.mutable)
        || db
            .get_type_index()
            .holds_contextual_fallback(&decl_id.into())
    {
        return None;
    }
    match try_infer_decl_initializer_type(db, cache, root, var_ref_id) {
        Ok(Some(init_type)) if !crate::is_informative_type(&init_type) => Some(init_type),
        Ok(Some(init_type)) => {
            let widened_init = crate::compilation::analyzer::widen_mutable_decl_literal(
                db,
                &decl_id.into(),
                crate::LuaTypeCache::InferType(init_type.clone()),
            );
            let widened_init = widened_init.as_type();
            (widened_init != slot_type
                && (crate::compilation::analyzer::union_widens_cached_type(
                    slot_type,
                    widened_init,
                ) || crate::compilation::analyzer::settled_covers_cached_type(
                    slot_type,
                    widened_init,
                ) || crate::compilation::analyzer::settled_extends_cached_classes(
                    db,
                    slot_type,
                    widened_init,
                )))
            .then_some(init_type)
        }
        Err(InferFailReason::FieldNotFound) => Some(LuaType::Unknown),
        Ok(None) => {
            let name = root
                .syntax()
                .token_at_offset(decl_id.position)
                .right_biased()?
                .parent()?;
            crate::semantic::infer::try_infer_enclosing_for_range_iter_type(
                db, cache, &name, decl_id,
            )
            .filter(|iter_type| !crate::is_informative_type(iter_type))
        }
        _ => None,
    }
}

fn should_retry_decl_initializer_type(typ: &LuaType) -> bool {
    typ.is_unknown() || matches!(typ, LuaType::String) || typ.contain_tpl()
}

fn with_flow_query_realm<T>(
    cache: &mut LuaInferCache,
    query_realm: GmodRealm,
    f: impl FnOnce(&mut LuaInferCache) -> T,
) -> T {
    let previous = cache.set_query_realm(Some(query_realm));
    let result = f(cache);
    cache.restore_query_realm(previous);
    result
}

/// Whether `decl` is a local that holds no value at its declaration
/// position.
fn is_uninitialized_local(decl: &crate::LuaDecl) -> bool {
    matches!(
        &decl.extra,
        crate::LuaDeclExtra::Local { attrib, .. }
            if *attrib != Some(crate::LocalAttribute::IterConst)
    ) && !decl.has_initializer()
}

fn should_treat_unresolved_decl_as_nil(db: &DbIndex, decl_id: crate::LuaDeclId) -> bool {
    let Some(decl) = db.get_decl_index().get_decl(&decl_id) else {
        return false;
    };

    if !is_uninitialized_local(decl) {
        return false;
    }

    db.get_type_index()
        .get_type_cache(&decl_id.into())
        .is_none()
        || should_defer_uninitialized_local_decl_type(db, decl_id)
}

fn should_defer_uninitialized_local_decl_type(db: &DbIndex, decl_id: crate::LuaDeclId) -> bool {
    let Some(decl) = db.get_decl_index().get_decl(&decl_id) else {
        return false;
    };

    if !is_uninitialized_local(decl) {
        return false;
    }

    if db
        .get_property_index()
        .get_property(&LuaSemanticDeclId::LuaDecl(decl_id))
        .and_then(|property| property.find_attribute_use("lsp_optimization"))
        .and_then(|attr| attr.get_param_by_name("code"))
        .is_some_and(|param| matches!(param, LuaType::DocStringConst(code) if code.as_ref() == "delayed_definition"))
    {
        return false;
    }

    if !db
        .get_reference_index()
        .get_decl_references(&decl_id.file_id, &decl_id)
        .is_some_and(|decl_refs| decl_refs.mutable)
    {
        return false;
    }

    let Some(type_cache) = db.get_type_index().get_type_cache(&decl_id.into()) else {
        return false;
    };

    // Mutable uninitialized locals may get an inferred type from later assignments.
    // At the declaration point this type is not yet guaranteed, so keep the value
    // unresolved and let branch merge handling map it to nil when appropriate.
    type_cache.is_infer() && !type_cache.as_type().is_nil()
}

fn try_get_multi_antecedent_type(
    db: &DbIndex,
    tree: &FlowTree,
    cache: &mut LuaInferCache,
    root: &LuaChunk,
    var_ref_id: &VarRefId,
    flow_id: FlowId,
    flow_node: &FlowNode,
    policy: FlowWalkPolicy,
) -> Result<Option<LuaType>, InferFailReason> {
    match flow_node.antecedent {
        Some(crate::FlowAntecedent::Multiple(_)) => Ok(Some(merge_antecedent_types(
            db, tree, cache, root, var_ref_id, flow_id, flow_node, policy,
        )?)),
        _ => Ok(None),
    }
}

fn get_antecedent_type_for_flow_node(
    db: &DbIndex,
    tree: &FlowTree,
    cache: &mut LuaInferCache,
    root: &LuaChunk,
    var_ref_id: &VarRefId,
    flow_id: FlowId,
    flow_node: &FlowNode,
    policy: FlowWalkPolicy,
) -> InferResult {
    if let Some(merged_type) = try_get_multi_antecedent_type(
        db, tree, cache, root, var_ref_id, flow_id, flow_node, policy,
    )? {
        return Ok(merged_type);
    }

    let antecedent_flow_id = get_single_antecedent(tree, flow_node)?;
    get_type_at_flow_in_mode(
        db,
        tree,
        cache,
        root,
        var_ref_id,
        antecedent_flow_id,
        policy,
    )
}

fn merge_antecedent_types(
    db: &DbIndex,
    tree: &FlowTree,
    cache: &mut LuaInferCache,
    root: &LuaChunk,
    var_ref_id: &VarRefId,
    flow_id: FlowId,
    flow_node: &FlowNode,
    policy: FlowWalkPolicy,
) -> InferResult {
    let single_antecedent;
    let antecedents = match &flow_node.antecedent {
        Some(FlowAntecedent::Single(id)) => {
            single_antecedent = [*id];
            &single_antecedent[..]
        }
        Some(FlowAntecedent::Multiple(multi_id)) => tree
            .get_multi_antecedents(*multi_id)
            .ok_or(InferFailReason::None)?,
        None => return Err(InferFailReason::None),
    };
    let target_realm = cache.query_realm().unwrap_or_else(|| {
        db.get_gmod_infer_index()
            .get_realm_at_offset(&cache.get_file_id(), var_ref_id.get_position())
    });

    let filter_realm = !matches!(target_realm, GmodRealm::Unknown | GmodRealm::Shared);
    let mut branch_types = FlowBranchTypes::default();
    for &flow_id in antecedents {
        let Some(ref antecedent_node) = tree.get_flow_node(flow_id) else {
            continue;
        };
        if matches!(
            antecedent_node.kind,
            FlowNodeKind::Unreachable | FlowNodeKind::Return | FlowNodeKind::Break
        ) || call_flow_node_returns_never(db, tree, cache, root, flow_id, antecedent_node)
        {
            continue;
        }

        // A shared or unknown target accepts every realm. Do not create
        // per-antecedent realm queries whose results cannot alter that join.
        if filter_realm {
            let antecedent_realm = get_flow_node_realm(db, cache.get_file_id(), antecedent_node);
            if !realms_can_reach(target_realm, antecedent_realm) {
                continue;
            }
        }

        let branch_type = with_flow_query_realm(cache, target_realm, |cache| {
            get_merged_flow_type_or_nil(db, tree, cache, root, var_ref_id, flow_id, policy)
        })?;
        branch_types.push(branch_type);
    }

    if filter_realm && matches!(branch_types, FlowBranchTypes::Empty) {
        // A realm-specific lookup with no compatible live arm keeps the
        // established realm-unfiltered fallback.
        for &flow_id in antecedents {
            let Some(ref antecedent_node) = tree.get_flow_node(flow_id) else {
                continue;
            };
            if matches!(
                antecedent_node.kind,
                FlowNodeKind::Unreachable | FlowNodeKind::Return | FlowNodeKind::Break
            ) || call_flow_node_returns_never(db, tree, cache, root, flow_id, antecedent_node)
            {
                continue;
            }

            let branch_type = with_flow_query_realm(cache, target_realm, |cache| {
                get_merged_flow_type_or_nil(db, tree, cache, root, var_ref_id, flow_id, policy)
            })?;
            branch_types.push(branch_type);
        }
    }

    // Arms that only narrow the value they split from are pieces of it: the
    // falsy piece of an unknown value merged with the rest of it is that
    // unknown value again, not `unknown|nil|false`.
    if branch_types.has_unknown()
        && let Some(entry) = split_entry(db, tree, cache, root, flow_id, flow_node, var_ref_id)
        && with_flow_query_realm(cache, target_realm, |cache| {
            get_merged_flow_type_or_nil(db, tree, cache, root, var_ref_id, entry, policy)
        })
        .is_ok_and(|entry_type| entry_type.is_unknown())
    {
        return Ok(LuaType::Unknown);
    }

    Ok(branch_types.merge(db, var_ref_id))
}

/// The node whose value every arm merged at `flow_node` narrows without
/// writing `var_ref_id`: a condition label's entry, or the split of an `if`
/// whose branches only test the variable.
fn split_entry(
    db: &DbIndex,
    tree: &FlowTree,
    cache: &mut LuaInferCache,
    root: &LuaChunk,
    flow_id: FlowId,
    flow_node: &FlowNode,
    var_ref_id: &VarRefId,
) -> Option<FlowId> {
    if let Some(entry) = tree.get_condition_label_entry(flow_id) {
        return Some(entry);
    }
    let info = tree.get_branch_label_info(flow_id)?;
    (!branch_can_write_var_ref(db, info, var_ref_id)
        && !branch_has_relevant_special_call_effects(
            db, tree, cache, root, flow_node, info, var_ref_id,
        ))
    .then_some(info.common_predecessor)
}

fn call_flow_node_returns_never(
    db: &DbIndex,
    tree: &FlowTree,
    cache: &mut LuaInferCache,
    root: &LuaChunk,
    flow_id: FlowId,
    flow_node: &FlowNode,
) -> bool {
    let FlowNodeKind::Call(call_ptr) = &flow_node.kind else {
        return false;
    };
    call_returns_never(db, tree, cache, root, flow_id, call_ptr)
}

/// The flow walk asks this of every call node it reaches, and the same call is
/// reached again by every later query that walks through it, so the answer is
/// memoised for as long as the types it reads hold still.
pub(super) fn call_returns_never(
    db: &DbIndex,
    tree: &FlowTree,
    cache: &mut LuaInferCache,
    root: &LuaChunk,
    flow_id: FlowId,
    call_ptr: &LuaAstPtr<LuaCallExpr>,
) -> bool {
    let syntax_id = call_ptr.get_syntax_id();
    if let Some(returns_never) =
        cache.tracked_get(|cache| &mut cache.call_returns_never_cache, &syntax_id)
    {
        return returns_never;
    }
    let Some(call_expr) = tree.node_for_ptr(flow_id, call_ptr, root) else {
        return false;
    };

    let frame = crate::db_index::derivation::open_frame();
    let returns_never = call_expr_returns_never_uncached(db, cache, call_expr);
    cache.tracked_insert(
        |cache| &mut cache.call_returns_never_cache,
        syntax_id,
        returns_never,
        frame,
    );
    returns_never
}

fn call_expr_returns_never_uncached(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    call_expr: glua_parser::LuaCallExpr,
) -> bool {
    if crate::calls_intrinsic_error(db, cache.get_file_id(), &call_expr) {
        return true;
    }

    match call_expr.get_prefix_expr() {
        Some(LuaExpr::NameExpr(name_expr)) => db
            .get_reference_index()
            .get_local_reference(&cache.get_file_id())
            .and_then(|local_ref| local_ref.get_decl_id(&name_expr.get_range()))
            .is_some_and(|decl_id| {
                semantic_decl_returns_never(db, LuaSemanticDeclId::LuaDecl(decl_id))
            }),
        Some(LuaExpr::IndexExpr(index_expr)) => {
            index_call_prefix_returns_never(db, cache, index_expr)
        }
        _ => false,
    }
}

fn index_call_prefix_returns_never(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    index_expr: LuaIndexExpr,
) -> bool {
    let Some(LuaExpr::NameExpr(prefix_name)) = index_expr.get_prefix_expr() else {
        return false;
    };
    if !name_expr_is_global_root(db, cache, &prefix_name) {
        return false;
    }

    let Some(global_name) = prefix_name.get_name_text() else {
        return false;
    };
    let Some(member_key) = index_expr
        .get_index_key()
        .and_then(|key| LuaMemberKey::from_index_key(db, cache, &key).ok())
    else {
        return false;
    };

    let owner = LuaMemberOwner::GlobalPath(GlobalId::new(&global_name));
    db.get_member_index()
        .get_member_item(&owner, &member_key)
        .and_then(|member_item| {
            member_item.resolve_semantic_decl_with_realm_at_offset(
                db,
                &cache.get_file_id(),
                index_expr.get_position(),
            )
        })
        .is_some_and(|semantic_decl| semantic_decl_returns_never(db, semantic_decl))
}

fn name_expr_is_global_root(
    db: &DbIndex,
    cache: &LuaInferCache,
    name_expr: &glua_parser::LuaNameExpr,
) -> bool {
    let Some(decl_id) = db
        .get_reference_index()
        .get_var_reference_decl(&cache.get_file_id(), name_expr.get_range())
    else {
        return true;
    };

    db.get_decl_index()
        .get_decl(&decl_id)
        .is_some_and(|decl| decl.is_global() || decl.is_module_scoped())
}

fn semantic_decl_returns_never(db: &DbIndex, semantic_decl: LuaSemanticDeclId) -> bool {
    if let Some(signature_id) = db.get_property_index().get_signature_owner(&semantic_decl) {
        return signature_returns_never(db, signature_id);
    }

    match semantic_decl {
        LuaSemanticDeclId::Signature(signature_id) => signature_returns_never(db, signature_id),
        LuaSemanticDeclId::LuaDecl(decl_id) => db
            .get_type_index()
            .get_type_cache(&decl_id.into())
            .is_some_and(|type_cache| type_returns_never(db, type_cache.as_type())),
        LuaSemanticDeclId::Member(member_id) => db
            .get_type_index()
            .get_type_cache(&member_id.into())
            .is_some_and(|type_cache| type_returns_never(db, type_cache.as_type())),
        LuaSemanticDeclId::TypeDecl(_) => false,
    }
}

fn signature_returns_never(db: &DbIndex, signature_id: LuaSignatureId) -> bool {
    db.get_signature_index().returns_never(&signature_id)
}

pub(crate) fn type_returns_never(db: &DbIndex, typ: &LuaType) -> bool {
    match typ {
        LuaType::Signature(signature_id) => signature_returns_never(db, *signature_id),
        LuaType::DocFunction(func) => func.get_ret().is_never(),
        _ => false,
    }
}

/// Keep the common one- and two-arm flow joins out of the allocator.
#[derive(Default)]
enum FlowBranchTypes {
    #[default]
    Empty,
    One(LuaType),
    Two(LuaType, LuaType),
    Many(Vec<LuaType>),
}

impl FlowBranchTypes {
    fn push(&mut self, next: LuaType) {
        if let Self::Many(values) = self {
            values.push(next);
            return;
        }
        *self = match std::mem::take(self) {
            Self::Empty => Self::One(next),
            Self::One(first) => Self::Two(first, next),
            Self::Two(first, second) => Self::Many(vec![first, second, next]),
            Self::Many(_) => unreachable!("non-inline flow arms handled above"),
        };
    }

    fn has_unknown(&self) -> bool {
        match self {
            Self::Empty => false,
            Self::One(typ) => typ.is_unknown(),
            Self::Two(left, right) => left.is_unknown() || right.is_unknown(),
            Self::Many(values) => values.iter().any(LuaType::is_unknown),
        }
    }

    fn merge(self, db: &DbIndex, var_ref_id: &VarRefId) -> LuaType {
        match self {
            Self::Empty => LuaType::Never,
            Self::One(typ) => typ,
            Self::Two(left, right) => {
                // The same bare-any suppression as the multi-arm join.
                if is_bare_any_branch(&left)
                    && is_table_shape_type(&right)
                    && !var_ref_has_explicit_any(db, var_ref_id)
                {
                    return right;
                }
                if is_bare_any_branch(&right)
                    && is_table_shape_type(&left)
                    && !var_ref_has_explicit_any(db, var_ref_id)
                {
                    return left;
                }
                // union_all's exact semantics are the ordered fold from
                // Never; its first step returns the first arm unchanged.
                if !matches!(left, LuaType::Ref(_)) && left == right {
                    return left;
                }
                TypeOps::Union.apply(db, &left, &right)
            }
            Self::Many(values) => merge_flow_branch_types(db, var_ref_id, values),
        }
    }
}

fn merge_flow_branch_types(
    db: &DbIndex,
    var_ref_id: &VarRefId,
    mut branch_types: Vec<LuaType>,
) -> LuaType {
    if branch_types.is_empty() {
        return LuaType::Never;
    }

    if branch_types.len() > 1
        && branch_types.iter().any(is_bare_any_branch)
        && !var_ref_has_explicit_any(db, var_ref_id)
        && branch_types.iter().any(is_table_shape_type)
        && branch_types
            .iter()
            .all(is_inferred_any_or_table_shape_branch)
    {
        branch_types.retain(|typ| !is_bare_any_branch(typ));
    }

    TypeOps::union_all(db, branch_types)
}

fn var_ref_has_explicit_any(db: &DbIndex, var_ref_id: &VarRefId) -> bool {
    let type_cache = var_ref_id
        .get_decl_id_ref()
        .map(|decl_id| decl_id.into())
        .or_else(|| {
            var_ref_id
                .get_member_id_ref()
                .map(|member_id| member_id.into())
        })
        .and_then(|owner| db.get_type_index().get_type_cache(&owner));

    type_cache.is_some_and(|cache| cache.is_doc() && type_contains_bare_any(cache.as_type()))
}

fn type_contains_bare_any(typ: &LuaType) -> bool {
    match typ {
        LuaType::Any => true,
        LuaType::Union(union) => union.types().any(type_contains_bare_any),
        LuaType::MultiLineUnion(union) => union
            .get_unions()
            .iter()
            .any(|(typ, _)| type_contains_bare_any(typ)),
        _ => false,
    }
}

fn is_bare_any_branch(typ: &LuaType) -> bool {
    matches!(typ, LuaType::Any)
}

fn is_inferred_any_or_table_shape_branch(typ: &LuaType) -> bool {
    is_bare_any_branch(typ)
        || typ.is_nil()
        || typ.is_never()
        || is_table_shape_type(typ)
        || matches!(typ, LuaType::Union(union) if union
            .types()
            .all(is_inferred_any_or_table_shape_branch))
}

fn is_table_shape_type(typ: &LuaType) -> bool {
    typ.is_table() || matches!(typ, LuaType::Object(_) | LuaType::Instance(_))
}

fn get_merged_flow_type_or_nil(
    db: &DbIndex,
    tree: &FlowTree,
    cache: &mut LuaInferCache,
    root: &LuaChunk,
    var_ref_id: &VarRefId,
    flow_id: FlowId,
    policy: FlowWalkPolicy,
) -> InferResult {
    match get_type_at_flow_in_mode(db, tree, cache, root, var_ref_id, flow_id, policy) {
        Ok(t) => Ok(t),
        Err(InferFailReason::UnResolveDeclType(decl_id))
            if should_treat_unresolved_decl_as_nil(db, decl_id) =>
        {
            Ok(LuaType::Nil)
        }
        Err(e) => Err(e),
    }
}

fn get_flow_node_realm(db: &DbIndex, file_id: FileId, flow_node: &FlowNode) -> GmodRealm {
    let position = match &flow_node.kind {
        FlowNodeKind::DeclPosition(position) | FlowNodeKind::ClosureEntry(position) => *position,
        FlowNodeKind::Assignment(ptr, _) => ptr.get_syntax_id().get_range().start(),
        FlowNodeKind::Call(ptr) => ptr.get_syntax_id().get_range().start(),
        FlowNodeKind::TrueCondition(ptr) | FlowNodeKind::FalseCondition(ptr) => {
            ptr.get_syntax_id().get_range().start()
        }
        FlowNodeKind::ImplFunc(ptr) => ptr.get_syntax_id().get_range().start(),
        FlowNodeKind::ForIStat(ptr) => ptr.get_syntax_id().get_range().start(),
        FlowNodeKind::TagCast(ptr) => ptr.get_syntax_id().get_range().start(),
        FlowNodeKind::Start
        | FlowNodeKind::Unreachable
        | FlowNodeKind::BranchLabel
        | FlowNodeKind::LoopLabel
        | FlowNodeKind::NamedLabel
        | FlowNodeKind::Break
        | FlowNodeKind::Return => TextSize::new(0),
    };
    db.get_gmod_infer_index()
        .get_realm_at_offset(&file_id, position)
}

/// Walks on from a condition outcome that proves which realm runs the code.
/// `CLIENT` and `SERVER` are never both true nor both false, so the rest of
/// the path runs in the proven realm, and a path whose proven realm
/// contradicts the realm already known on it is never taken.
#[allow(clippy::too_many_arguments)]
fn get_type_under_condition_realm(
    db: &DbIndex,
    tree: &FlowTree,
    cache: &mut LuaInferCache,
    root: &LuaChunk,
    var_ref_id: &VarRefId,
    flow_id: FlowId,
    condition: Option<&LuaExpr>,
    outcome: InferConditionFlow,
    query_realm: GmodRealm,
    policy: FlowWalkPolicy,
) -> Option<InferResult> {
    if !db.get_emmyrc().gmod.enabled {
        return None;
    }
    let proven_realm = condition_outcome_realm(condition?, outcome)?;
    match narrow_path_realm(query_realm, proven_realm) {
        None => Some(Ok(LuaType::Never)),
        Some(realm) if realm == query_realm => None,
        Some(realm) => Some(with_flow_query_realm(cache, realm, |cache| {
            get_type_at_flow_in_mode(db, tree, cache, root, var_ref_id, flow_id, policy)
        })),
    }
}

/// Whether `condition` is a realm test the code at its position never passes.
pub(crate) fn realm_condition_never_holds(
    db: &DbIndex,
    file_id: FileId,
    condition: &LuaExpr,
) -> bool {
    db.get_emmyrc().gmod.enabled
        && realm_from_condition(condition).is_some_and(|proven| {
            let path_realm = db
                .get_gmod_infer_index()
                .get_realm_at_offset(&file_id, condition.get_position());
            narrow_path_realm(path_realm, proven).is_none()
        })
}

fn condition_outcome_realm(condition: &LuaExpr, outcome: InferConditionFlow) -> Option<GmodRealm> {
    let realm = realm_from_condition(condition)?;
    match outcome {
        InferConditionFlow::TrueCondition => Some(realm),
        InferConditionFlow::FalseCondition => match realm {
            GmodRealm::Client => Some(GmodRealm::Server),
            GmodRealm::Server => Some(GmodRealm::Client),
            _ => None,
        },
    }
}

/// The realm a path runs in once a condition on it proves `proven`, or `None`
/// when no realm satisfies both.
fn narrow_path_realm(path_realm: GmodRealm, proven: GmodRealm) -> Option<GmodRealm> {
    match (path_realm, proven) {
        (GmodRealm::Unknown | GmodRealm::Shared, proven) => Some(proven),
        (path_realm, GmodRealm::Unknown | GmodRealm::Shared) => Some(path_realm),
        (path_realm, proven) if path_realm == proven => Some(path_realm),
        // The menu state runs with `CLIENT` set.
        (GmodRealm::Client, GmodRealm::Menu) | (GmodRealm::Menu, GmodRealm::Client) => {
            Some(GmodRealm::Menu)
        }
        _ => None,
    }
}

fn realms_can_reach(target: GmodRealm, source: GmodRealm) -> bool {
    match target {
        GmodRealm::Unknown | GmodRealm::Shared => true,
        GmodRealm::Server => matches!(
            source,
            GmodRealm::Server | GmodRealm::Shared | GmodRealm::Unknown
        ),
        GmodRealm::Client => matches!(
            source,
            GmodRealm::Client | GmodRealm::Shared | GmodRealm::Unknown
        ),
        GmodRealm::Menu => matches!(source, GmodRealm::Menu | GmodRealm::Unknown),
    }
}

fn all_branch_antecedents_alive(tree: &FlowTree, flow_node: &FlowNode) -> bool {
    match &flow_node.antecedent {
        Some(FlowAntecedent::Multiple(idx)) => {
            if let Some(antecedents) = tree.get_multi_antecedents(*idx) {
                antecedents.iter().all(|&fid| {
                    tree.get_flow_node(fid).is_some_and(|n| {
                        !matches!(
                            n.kind,
                            FlowNodeKind::Unreachable | FlowNodeKind::Return | FlowNodeKind::Break
                        )
                    })
                })
            } else {
                false
            }
        }
        _ => false,
    }
}

fn branch_has_relevant_special_call_effects(
    db: &DbIndex,
    tree: &FlowTree,
    cache: &mut LuaInferCache,
    root: &LuaChunk,
    flow_node: &FlowNode,
    info: &crate::BranchLabelInfo,
    var_ref_id: &VarRefId,
) -> bool {
    let Some(FlowAntecedent::Multiple(idx)) = &flow_node.antecedent else {
        return false;
    };
    let Some(antecedents) = tree.get_multi_antecedents(*idx) else {
        return false;
    };
    let stop_at = info.common_predecessor;
    // Without a special-call effect on the reference in the file or a call
    // statement passing it in the branch, no region of it holds either.
    let passed_to_call = var_ref_passed_to_call(db, &info.narrowing_capability, var_ref_id);
    let effects = SpecialCallSearch {
        asserted: passed_to_call,
        indexed: db
            .get_flow_index()
            .has_special_call_effect_for(&cache.get_file_id(), var_ref_id),
        began: crate::db_index::derivation::scope_mark(),
    };
    if !effects.asserted && !effects.indexed {
        return false;
    }

    // One key per query: the walk below re-enters this for every branch label
    // on the path, and each re-entry used to re-walk the whole region.
    let var_key = VarRefCacheKey::from(var_ref_id);
    let mut visited = HashSet::default();
    antecedents.iter().copied().any(|flow_id| {
        antecedent_has_relevant_special_call_effect(
            db,
            tree,
            cache,
            root,
            flow_id,
            stop_at,
            var_ref_id,
            effects,
            &var_key,
            &mut visited,
        )
    })
}

fn branch_can_narrow_var_ref(
    db: &DbIndex,
    info: &crate::BranchLabelInfo,
    var_ref_id: &VarRefId,
) -> bool {
    if let VarRefId::IndexRef(root, path) = var_ref_id
        && !info.has_casts_or_implfunc
        && !info
            .narrowing_capability
            .places
            .index_path_can_be_narrowed(path)
    {
        return root
            .as_decl_id()
            .and_then(|decl_id| db.get_decl_index().get_decl(&decl_id))
            .is_some_and(|decl| {
                let name = decl.get_name();
                info.narrowing_capability.places.has_opaque_name_target
                    || (info
                        .narrowing_capability
                        .places
                        .name_str_can_be_narrowed(name)
                        && (info.field_root_names.contains_str(name)
                            || info.split_has_opaque_index
                            || info.split_index_paths.contains(path)
                            || info.written_places.references_prefix_of(path)))
            });
    }
    branch_places_reach_var_ref(db, info, &info.narrowing_capability.places, var_ref_id)
}

fn condition_can_narrow_var_ref(
    db: &DbIndex,
    info: &crate::ConditionNarrowingInfo,
    var_ref_id: &VarRefId,
) -> bool {
    condition_reaches_var_ref(info, var_ref_id, || {
        let decl_id = match var_ref_id {
            VarRefId::VarRef(decl_id)
            | VarRefId::IndexRef(crate::VarRefRootId::Decl(decl_id), _) => decl_id,
            _ => return None,
        };
        db.get_decl_index()
            .get_decl(decl_id)
            .map(|decl| decl.get_name())
    })
}

fn branch_can_write_var_ref(
    db: &DbIndex,
    info: &crate::BranchLabelInfo,
    var_ref_id: &VarRefId,
) -> bool {
    branch_places_reach_var_ref(db, info, &info.written_places, var_ref_id)
}

fn branch_places_reach_var_ref(
    db: &DbIndex,
    info: &crate::BranchLabelInfo,
    places: &crate::NarrowedPlaces,
    var_ref_id: &VarRefId,
) -> bool {
    if info.has_casts_or_implfunc {
        return true;
    }

    match var_ref_id {
        VarRefId::VarRef(decl_id) => {
            let Some(decl) = db.get_decl_index().get_decl(decl_id) else {
                return info.has_name_assigns;
            };
            places.name_str_can_be_narrowed(decl.get_name())
        }
        VarRefId::SelfRef(_) => places.name_str_can_be_narrowed("self"),
        VarRefId::GlobalName(name, _) => places.name_can_be_narrowed(name),
        VarRefId::IndexRef(root, path) => {
            places.index_path_can_be_narrowed(path)
                || root
                    .as_decl_id()
                    .and_then(|decl_id| db.get_decl_index().get_decl(&decl_id))
                    .is_some_and(|decl| places.name_str_can_be_narrowed(decl.get_name()))
        }
    }
}

#[derive(Clone, Copy)]
struct SpecialCallSearch {
    asserted: bool,
    indexed: bool,
    /// Where the search began. It reads every node it cuts back to, so a cut
    /// leaves only the frames inside the search incomplete.
    began: crate::db_index::derivation::ScopeMark,
}

impl SpecialCallSearch {
    fn key(self) -> u8 {
        u8::from(self.asserted) | (u8::from(self.indexed) << 1)
    }
}

#[allow(clippy::too_many_arguments)]
fn antecedent_has_relevant_special_call_effect(
    db: &DbIndex,
    tree: &FlowTree,
    cache: &mut LuaInferCache,
    root: &LuaChunk,
    flow_id: FlowId,
    stop_at: FlowId,
    var_ref_id: &VarRefId,
    effects: SpecialCallSearch,
    var_key: &VarRefCacheKey,
    visited: &mut HashSet<FlowId>,
) -> bool {
    if flow_id == stop_at {
        return false;
    }

    // Sound to share across queries: the answer is a pure function of the
    // immutable flow graph plus the immutable special-effect index. Only
    // fully explored nodes are memoised — a node cut off by the cycle guard
    // below has no entry yet, so it still terminates the same way. (A
    // completed node revisited through another path always holds `false`
    // here: `true` short-circuits every `.any` above it, so no sibling is
    // ever explored afterwards.)
    let memo_key = (flow_id, stop_at, var_key.clone(), effects.key());
    let memo = &cache.branch_special_call_effect_cache;
    if visited.contains(&flow_id)
        && memo.provenance(&memo_key).is_none()
        && memo.peek(&memo_key) != Some(&true)
    {
        crate::db_index::derivation::consult_scope(effects.began);
        return false;
    }
    if let Some(cached) = cache.tracked_get(
        |cache| &mut cache.branch_special_call_effect_cache,
        &memo_key,
    ) {
        return cached;
    }
    if !visited.insert(flow_id) {
        // A cut: what lies past it was not read here.
        crate::db_index::derivation::consult_scope(effects.began);
        return false;
    }

    let frame = crate::db_index::derivation::open_frame();
    let result = branch_special_call_effect_uncached(
        db, tree, cache, root, flow_id, stop_at, var_ref_id, effects, var_key, visited,
    );
    cache.tracked_insert(
        |cache| &mut cache.branch_special_call_effect_cache,
        memo_key,
        result,
        frame,
    );
    result
}

#[allow(clippy::too_many_arguments)]
fn branch_special_call_effect_uncached(
    db: &DbIndex,
    tree: &FlowTree,
    cache: &mut LuaInferCache,
    root: &LuaChunk,
    flow_id: FlowId,
    stop_at: FlowId,
    var_ref_id: &VarRefId,
    effects: SpecialCallSearch,
    var_key: &VarRefCacheKey,
    visited: &mut HashSet<FlowId>,
) -> bool {
    let Some(mut flow_node) = tree.get_flow_node(flow_id) else {
        return false;
    };
    // Ordinary single-predecessor links read no inference facts. Keep a
    // tracked memo at the entry and at call/join boundaries, not at every
    // interior syntax node. Visiting the same nodes keeps the exact cut rule.
    while !matches!(flow_node.kind, FlowNodeKind::Call(_)) {
        let Some(FlowAntecedent::Single(prev)) = flow_node.antecedent else {
            break;
        };
        if prev == stop_at {
            return false;
        }
        let Some(next) = tree.get_flow_node(prev) else {
            return false;
        };
        if matches!(next.kind, FlowNodeKind::Call(_))
            || !matches!(next.antecedent, Some(FlowAntecedent::Single(_)))
        {
            break;
        }
        if !visited.insert(prev) {
            crate::db_index::derivation::consult_scope(effects.began);
            return false;
        }
        flow_node = next;
    }

    if let FlowNodeKind::Call(call_ptr) = &flow_node.kind
        && let Some(call_expr) = tree.node_for_ptr(flow_id, call_ptr, root)
        && ((effects.indexed
            && db
                .get_flow_index()
                .get_special_call_effects(&cache.get_file_id(), call_expr.get_position())
                .is_some_and(|effects| effects.iter().any(|effect| effect.narrows(var_ref_id))))
            || (effects.asserted
                && asserted_call_type(db, cache, root, var_ref_id, &call_expr).is_some()))
    {
        return true;
    }

    match &flow_node.antecedent {
        Some(FlowAntecedent::Single(prev)) => antecedent_has_relevant_special_call_effect(
            db, tree, cache, root, *prev, stop_at, var_ref_id, effects, var_key, visited,
        ),
        Some(FlowAntecedent::Multiple(idx)) => {
            tree.get_multi_antecedents(*idx).is_some_and(|prevs| {
                prevs.iter().copied().any(|prev| {
                    antecedent_has_relevant_special_call_effect(
                        db, tree, cache, root, prev, stop_at, var_ref_id, effects, var_key, visited,
                    )
                })
            })
        }
        None => false,
    }
}

/// The type an assignment writes, with a read of an undefined global counted as
/// the `nil` it is at runtime.
///
/// `infer_expr` reports an undefined global as `InferFailReason::None` rather
/// than a type, so propagating that failure abandons the whole flow walk and
/// the variable falls back to `unknown` — one unresolvable name erases what
/// every other branch established about it. `analyze_assign_stat` already
/// applies this rule when it binds the assignment's own cache ("undefined-global
/// RHS is `nil` at runtime, not unknown"); the flow walk has to agree with it,
/// or the same assignment means two different things depending on which path
/// asked.
fn infer_assigned_value_type_at(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    exprs: &[LuaExpr],
    value_idx: usize,
) -> Result<Option<LuaType>, InferFailReason> {
    let is_undefined_global = exprs
        .get(value_idx)
        .is_some_and(|expr| expr_reads_undefined_global(db, cache, expr));
    match infer_expr_list_value_type_at(db, cache, exprs, value_idx) {
        // Lua pads a complete but short RHS with nil. An empty expression
        // list is an unfinished edit, so don't replace its antecedent type.
        Ok(None) if !exprs.is_empty() => Ok(Some(LuaType::Nil)),
        Err(InferFailReason::None) if is_undefined_global => Ok(Some(LuaType::Nil)),
        Ok(Some(typ)) if typ.is_unknown() && is_undefined_global => Ok(Some(LuaType::Nil)),
        Err(InferFailReason::FieldNotFound)
            if cache.phase_is_diagnostics()
                && exprs.get(value_idx).is_some_and(
                    |expr| matches!(expr, LuaExpr::CallExpr(call) if call.is_colon_call()),
                ) =>
        {
            // Failure to resolve a method call does not tell us that a
            // successful call returned nil. Do not turn a later receiver
            // reading this assigned result into a definite nil diagnostic.
            // An actual nil return (or a plain missing field RHS) is unchanged.
            Ok(Some(LuaType::Unknown))
        }
        other => other,
    }
}

fn captured_local_baseline(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    root: &LuaChunk,
    var_ref_id: &VarRefId,
    closure_position: TextSize,
    mut baseline: LuaType,
) -> InferResult {
    let VarRefId::VarRef(decl_id) = var_ref_id else {
        return Ok(baseline);
    };
    let Some(decl) = db.get_decl_index().get_decl(decl_id) else {
        return Ok(baseline);
    };
    if !matches!(decl.extra, crate::LuaDeclExtra::Local { .. })
        || db
            .get_type_index()
            .get_type_cache(&(*decl_id).into())
            .is_some_and(|typ| typ.is_doc())
    {
        return Ok(baseline);
    }
    let Some(references) = db
        .get_reference_index()
        .decl_references(decl_id)
        .filter(|references| references.mutable)
    else {
        return Ok(baseline);
    };
    let declaration_scope = root
        .syntax()
        .token_at_offset(decl_id.position)
        .right_biased()
        .and_then(|token| token.parent_ancestors().find_map(LuaClosureExpr::cast))
        .map(|closure| closure.get_syntax_id());
    for reference in references
        .cells
        .iter()
        .filter(|reference| reference.is_write)
    {
        let Some(name) = root
            .syntax()
            .token_at_offset(reference.range.start())
            .right_biased()
            .and_then(|token| {
                token
                    .parent_ancestors()
                    .find_map(glua_parser::LuaNameExpr::cast)
            })
        else {
            continue;
        };
        let writer = name.ancestors::<LuaClosureExpr>().next();
        let writer_scope = writer.as_ref().map(LuaAstNode::get_syntax_id);
        if writer_scope == declaration_scope
            || writer.is_some_and(|closure| closure.get_position() == closure_position)
        {
            continue;
        }
        let Some(assignment) = name.get_parent::<LuaAssignStat>() else {
            continue;
        };
        let (vars, exprs) = assignment.get_var_and_expr_list();
        let Some(index) = vars
            .iter()
            .position(|var| var.get_range() == name.get_range())
        else {
            continue;
        };
        let Some(assigned) = infer_assigned_value_type_at(db, cache, &exprs, index)? else {
            continue;
        };
        // A value computed from the local itself (`count = count + 1`) reads
        // the baseline being built: unresolved, it adds nothing to it.
        if crate::db_index::is_unresolved_type(&assigned)
            && exprs
                .get(index)
                .is_some_and(|expr| expr_reads_decl(db, cache.get_file_id(), expr, *decl_id))
        {
            continue;
        }
        if crate::db_index::is_unresolved_type(&baseline)
            || crate::db_index::is_unresolved_type(&assigned)
            || assigned.contain_tpl()
        {
            return Ok(LuaType::Unknown);
        }
        baseline = TypeOps::Union.apply(db, &baseline, &assigned);
    }
    Ok(baseline)
}

/// Whether `expr` reads `decl_id` anywhere within it.
fn expr_reads_decl(db: &DbIndex, file_id: FileId, expr: &LuaExpr, decl_id: LuaDeclId) -> bool {
    std::iter::once(expr.syntax().clone())
        .chain(expr.syntax().descendants())
        .filter_map(glua_parser::LuaNameExpr::cast)
        .any(|name| {
            db.get_reference_index()
                .get_var_reference_decl(&file_id, name.get_range())
                == Some(decl_id)
        })
}

/// Whether `expr` is a bare name that resolves to no declaration at all.
fn expr_reads_undefined_global(db: &DbIndex, cache: &LuaInferCache, expr: &LuaExpr) -> bool {
    let LuaExpr::NameExpr(name_expr) = expr else {
        return false;
    };
    let Some(name) = name_expr.get_name_text() else {
        return false;
    };
    if name == "self" || name == "_G" || name == "_ENV" {
        return false;
    }
    let file_id = cache.get_file_id();
    let has_local = db
        .get_decl_index()
        .get_decl_tree(&file_id)
        .and_then(|tree| tree.find_local_decl(&name, name_expr.get_position()))
        .is_some();
    if has_local {
        return false;
    }
    db.get_global_index().get_global_decl_ids(&name).is_none()
}

/// Whether `typ` is `any|nil`, the type a read of an untyped table yields.
fn is_nullable_any(typ: &LuaType) -> bool {
    matches!(typ, LuaType::Union(union)
        if union.types().any(|member| member.is_any())
            && union.types().all(|member| member.is_any() || member.is_nil()))
}

fn get_type_at_assign_stat(
    db: &DbIndex,
    tree: &FlowTree,
    cache: &mut LuaInferCache,
    root: &LuaChunk,
    var_ref_id: &VarRefId,
    flow_id: FlowId,
    flow_node: &FlowNode,
    assign_stat: LuaAssignStat,
    numeric_index_query: &OnceCell<Option<NumericTableIndexQuery>>,
    cache_key: &VarRefCacheKey,
    policy: FlowWalkPolicy,
) -> Result<ResultTypeOrContinue, InferFailReason> {
    let (vars, exprs) = assign_stat.get_var_and_expr_list();
    let file_id = cache.get_file_id();
    let key_name = LazyCell::new(|| {
        numeric_table_index_query_key_name(var_ref_id)
            .map(smol_str::SmolStr::new)
            .or_else(|| {
                numeric_table_index_query_key_name_from_initializer(db, file_id, root, var_ref_id)
            })
    });
    for (i, var) in vars.iter().cloned().enumerate() {
        if let Some(prefix_collection_type) = maybe_get_collection_append_assignment_type(
            db, tree, cache, root, var_ref_id, flow_id, flow_node, &var, &exprs, i, policy,
        )? {
            return Ok(ResultTypeOrContinue::Result(prefix_collection_type));
        }

        let Some(maybe_ref_id) = get_var_expr_var_ref_id(db, cache, var.to_expr()) else {
            continue;
        };

        if key_name
            .as_ref()
            .is_some_and(|key_name| var_ref_is_name(db, &maybe_ref_id, key_name))
        {
            return Ok(ResultTypeOrContinue::Result(LuaType::Nil));
        }

        if let Some((query_root, _query_index)) = numeric_index_query
            .get_or_init(|| numeric_table_index_query(db, cache, root, var_ref_id, cache_key))
            .as_ref()
            && var_ref_matches_root(&maybe_ref_id, query_root)
        {
            return Ok(ResultTypeOrContinue::Result(get_var_ref_type(
                db, cache, var_ref_id,
            )?));
        }

        if let Some((query_root, query_index)) = numeric_index_query
            .get_or_init(|| numeric_table_index_query(db, cache, root, var_ref_id, cache_key))
            .as_ref()
            && let LuaVarExpr::IndexExpr(index_expr) = &var
            && let VarRefId::IndexRef(assign_root, _) = &maybe_ref_id
            && assign_root == query_root
            && index_expr_numeric_key_value(db, cache, index_expr) == Some(*query_index)
        {
            if assignment_vars_write_root(db, cache, &vars, query_root) {
                return Ok(ResultTypeOrContinue::Result(get_var_ref_type(
                    db, cache, var_ref_id,
                )?));
            }
            if key_name.as_ref().is_some_and(|key_name| {
                assignment_vars_write_dynamic_key_name(db, cache, &vars, key_name)
            }) {
                return Ok(ResultTypeOrContinue::Result(LuaType::Nil));
            }
            let Some(expr_type) = infer_assigned_value_type_at(db, cache, &exprs, i)? else {
                return Ok(ResultTypeOrContinue::Continue);
            };
            return Ok(ResultTypeOrContinue::Result(expr_type));
        }

        if maybe_ref_id != *var_ref_id {
            if var_ref_id.start_with(&maybe_ref_id) {
                let expr_type = infer_expr_list_value_type_at(db, cache, &exprs, i)?;
                if let Some(expr_type) = expr_type
                    && let Some(member_type) = assigned_prefix_member_type(
                        db,
                        cache,
                        var_ref_id,
                        &expr_type,
                        var.get_position(),
                    )?
                {
                    return Ok(ResultTypeOrContinue::Result(member_type));
                }
                return Ok(ResultTypeOrContinue::Result(get_var_ref_type(
                    db, cache, var_ref_id,
                )?));
            }

            continue;
        }

        if key_name.as_ref().is_some_and(|key_name| {
            assignment_vars_write_dynamic_key_name(db, cache, &vars, key_name)
        }) {
            return Ok(ResultTypeOrContinue::Result(LuaType::Nil));
        }

        let type_owner = match &var {
            LuaVarExpr::NameExpr(name_expr) => {
                Some(LuaDeclId::new(cache.get_file_id(), name_expr.get_position()).into())
            }
            LuaVarExpr::IndexExpr(index_expr) => {
                Some(LuaMemberId::new(index_expr.get_syntax_id(), cache.get_file_id()).into())
            }
        };

        let explicit_var_type = type_owner
            .as_ref()
            .and_then(|id| db.get_type_index().get_type_cache(id))
            .filter(|tc| tc.is_doc())
            .map(|tc| tc.as_type().clone());

        let guarded_global_type = exprs.get(i).and_then(|expr| {
            guarded_self_assignment_type(db, cache, type_owner.as_ref(), &maybe_ref_id, expr)
        });

        let expr_type = match guarded_global_type {
            Some(typ) => Some(typ),
            None => infer_assigned_value_type_at(db, cache, &exprs, i)?,
        };
        let Some(expr_type) = expr_type else {
            return Ok(ResultTypeOrContinue::Continue);
        };

        // An unresolved value says nothing of the variable beyond what its
        // annotation does, like `any` below.
        if explicit_var_type.is_none() && crate::db_index::is_unresolved_type(&expr_type) {
            return Ok(ResultTypeOrContinue::Result(
                annotated_var_type(db, var_ref_id).unwrap_or(expr_type),
            ));
        }

        if explicit_var_type.is_none()
            && expr_type.is_nil()
            && global_nil_placeholder_type(db, cache, &maybe_ref_id).is_some()
        {
            return Ok(ResultTypeOrContinue::Continue);
        }

        if explicit_var_type.is_none()
            && expr_type.is_nil()
            && is_untyped_param_rooted_index(db, &maybe_ref_id)
            && !cache.phase_is_diagnostics()
        {
            return Ok(ResultTypeOrContinue::Continue);
        }

        // Table literals and instance values replace the previous identity on assignment.
        let rhs_replaces_table_identity = explicit_var_type.is_none()
            && (matches!(expr_type, LuaType::Instance(_))
                || (matches!(expr_type, LuaType::TableConst(_))
                    && exprs.get(i).is_some_and(expr_is_table_constructor)));
        let rhs_is_string_literal = explicit_var_type.is_none()
            && matches!(
                expr_type,
                LuaType::StringConst(_) | LuaType::DocStringConst(_)
            );
        let rhs_is_class_instance =
            explicit_var_type.is_none() && is_class_instance_type(db, &expr_type);
        let rhs_replaces_special_call_effect = explicit_var_type.is_none()
            && antecedent_has_relevant_special_call_effect_before_node(
                db, tree, cache, root, flow_id, flow_node, var_ref_id,
            );
        let rhs_is_read_out_of_var = explicit_var_type.is_none()
            && exprs
                .get(i)
                .is_some_and(|expr| value_is_read_out_of_var(db, cache, var_ref_id, expr));

        let narrowed = if rhs_replaces_table_identity
            || rhs_is_string_literal
            || rhs_is_class_instance
            || rhs_replaces_special_call_effect
            || rhs_is_read_out_of_var
        {
            Some(expr_type.clone())
        } else {
            let source_type = if let Some(explicit) = explicit_var_type.clone() {
                Some(explicit)
            } else {
                let antecedent_type = match get_antecedent_type_for_flow_node(
                    db, tree, cache, root, var_ref_id, flow_id, flow_node, policy,
                ) {
                    Ok(ty) => ty,
                    Err(InferFailReason::UnResolveDeclType(decl_id))
                        if should_treat_unresolved_decl_as_nil(db, decl_id) =>
                    {
                        LuaType::Nil
                    }
                    Err(err) => return Err(err),
                };
                // An `any` value takes the type the variable is annotated with, and
                // is otherwise just `any`: the value it replaces says nothing about it.
                if expr_type.is_any() || is_nullable_any(&expr_type) {
                    annotated_var_type(db, var_ref_id)
                } else {
                    Some(antecedent_type)
                }
            };

            match source_type {
                Some(source_type) if source_type != LuaType::Nil => {
                    let declared = get_var_ref_type(db, cache, var_ref_id)
                        .ok()
                        .and_then(|decl| match decl {
                            LuaType::Def(_) | LuaType::Ref(_) => Some(decl),
                            _ => None,
                        });

                    narrow_down_type(db, source_type, expr_type.clone(), declared)
                }
                _ => None,
            }
        };

        let mut result_type = narrowed.unwrap_or(explicit_var_type.unwrap_or(expr_type));

        if let Some(expr) = exprs.get(i) {
            if is_self_coalescing_or_expr(db, cache, &maybe_ref_id, expr) {
                result_type = prefer_table_of_over_bare_table(db, result_type);
            }
        }

        return Ok(ResultTypeOrContinue::Result(result_type));
    }

    Ok(ResultTypeOrContinue::Continue)
}

/// The type `var_ref_id`'s declaration is annotated with: a local's
/// `---@type` or a parameter's `---@param`.
fn annotated_var_type(db: &DbIndex, var_ref_id: &VarRefId) -> Option<LuaType> {
    let decl_id = var_ref_id.get_decl_id_ref()?;
    db.get_type_index()
        .get_type_cache(&decl_id.into())
        .filter(|type_cache| type_cache.is_doc())
        .map(|type_cache| type_cache.as_type().clone())
}

fn try_get_numeric_range_table_arg_population_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    root: &LuaChunk,
    var_ref_id: &VarRefId,
    call_expr: LuaCallExpr,
    numeric_index_query: Option<&NumericTableIndexQuery>,
) -> Result<Option<LuaType>, InferFailReason> {
    let Some((query_root, access_index)) = numeric_index_query else {
        return Ok(None);
    };
    let file_id = cache.get_file_id();
    let key_name = numeric_table_index_query_key_name(var_ref_id)
        .map(smol_str::SmolStr::new)
        .or_else(|| {
            numeric_table_index_query_key_name_from_initializer(db, file_id, root, var_ref_id)
        });

    let args = call_expr
        .get_args_list()
        .map(|args| args.get_args().collect::<Vec<_>>())
        .unwrap_or_default();
    let Some((arg_index, _)) = args.iter().enumerate().find(|(_, arg)| {
        matches!(
            get_var_expr_var_ref_id(db, cache, (*arg).clone()),
            Some(VarRefId::VarRef(decl_id)) if query_root.as_decl_id() == Some(decl_id)
        )
    }) else {
        return Ok(None);
    };

    let Some(closure) = resolve_same_file_named_function_closure(db, cache, root, &call_expr)
    else {
        return Ok(None);
    };
    let Some(param_name) = closure
        .get_params_list()
        .and_then(|params| params.get_params().nth(arg_index))
        .and_then(|param| param.get_name_token())
        .map(|name| name.get_name_text().to_string())
    else {
        return Ok(None);
    };

    let Some(block) = closure.get_block() else {
        return Ok(None);
    };
    let stats = block.get_stats().collect::<Vec<_>>();
    let [LuaStat::ForStat(for_stat)] = stats.as_slice() else {
        return Ok(None);
    };
    if !numeric_for_bounds_cover_index(db, cache, for_stat, *access_index) {
        return Ok(None);
    }

    let Some(for_var_name) = for_stat
        .get_var_name()
        .map(|name| name.get_name_text().to_string())
    else {
        return Ok(None);
    };
    let Some(for_block) = for_stat.get_block() else {
        return Ok(None);
    };
    let for_stats = for_block.get_stats().collect::<Vec<_>>();
    let [LuaStat::AssignStat(assign_stat)] = for_stats.as_slice() else {
        return Ok(None);
    };
    let (vars, exprs) = assign_stat.get_var_and_expr_list();
    let ([LuaVarExpr::IndexExpr(index_expr)], [rhs_expr]) = (vars.as_slice(), exprs.as_slice())
    else {
        return Ok(None);
    };
    if !index_expr_writes_param_at_for_var(index_expr, &param_name, &for_var_name) {
        return Ok(None);
    }
    if expr_calls_may_write_numeric_population_identity(
        db,
        cache,
        root,
        rhs_expr,
        query_root,
        key_name.as_deref(),
        &mut HashSet::default(),
    ) {
        return Ok(None);
    }

    let rhs_type = infer_expr(db, cache, rhs_expr.clone())?;
    if rhs_type.is_nullable() || rhs_type.is_nil() {
        return Ok(None);
    }

    Ok(Some(rhs_type))
}

fn expr_calls_may_write_numeric_population_identity(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    root: &LuaChunk,
    expr: &LuaExpr,
    query_root: &crate::semantic::infer::narrow::var_ref_id::VarRefRootId,
    key_name: Option<&str>,
    active_closures: &mut HashSet<TextRange>,
) -> bool {
    let expr_range = expr.get_range();
    if let LuaExpr::CallExpr(call_expr) = expr
        && same_file_call_may_write_numeric_population_identity(
            db,
            cache,
            root,
            call_expr,
            query_root,
            key_name,
            active_closures,
        )
    {
        return true;
    }
    expr.descendants::<LuaCallExpr>().any(|call_expr| {
        call_is_inside_nested_closure_expr(&call_expr, expr_range)
            || same_file_call_may_write_numeric_population_identity(
                db,
                cache,
                root,
                &call_expr,
                query_root,
                key_name,
                active_closures,
            )
    })
}

fn same_file_call_may_write_numeric_population_identity(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    root: &LuaChunk,
    call_expr: &LuaCallExpr,
    query_root: &crate::semantic::infer::narrow::var_ref_id::VarRefRootId,
    key_name: Option<&str>,
    active_closures: &mut HashSet<TextRange>,
) -> bool {
    let Some(closure) = resolve_same_file_named_function_closure(db, cache, root, call_expr) else {
        return false;
    };
    let closure_range = closure.get_range();
    if !active_closures.insert(closure_range) {
        return true;
    }

    let may_write = closure_may_write_numeric_population_identity(
        db,
        cache,
        root,
        &closure,
        query_root,
        key_name,
        active_closures,
    );
    active_closures.remove(&closure_range);
    may_write
}

fn closure_may_write_numeric_population_identity(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    root: &LuaChunk,
    closure: &LuaClosureExpr,
    query_root: &crate::semantic::infer::narrow::var_ref_id::VarRefRootId,
    key_name: Option<&str>,
    active_closures: &mut HashSet<TextRange>,
) -> bool {
    let Some(block) = closure.get_block() else {
        return false;
    };

    for assign_stat in block.descendants::<LuaAssignStat>() {
        if node_is_inside_nested_closure(assign_stat.syntax(), block.syntax()) {
            continue;
        }
        let (vars, _) = assign_stat.get_var_and_expr_list();
        if assignment_vars_write_root(db, cache, &vars, query_root)
            || key_name.is_some_and(|key_name| {
                assignment_vars_write_dynamic_key_name(db, cache, &vars, key_name)
            })
        {
            return true;
        }
    }

    for nested_call in block.descendants::<LuaCallExpr>() {
        if node_is_inside_nested_closure(nested_call.syntax(), block.syntax()) {
            continue;
        }
        if same_file_call_may_write_numeric_population_identity(
            db,
            cache,
            root,
            &nested_call,
            query_root,
            key_name,
            active_closures,
        ) {
            return true;
        }
    }

    false
}

pub(crate) fn try_get_cross_file_numeric_range_population_type_for_index(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    index_expr: &LuaIndexExpr,
) -> Option<LuaType> {
    let (table_global, access_index, key_name) =
        numeric_global_table_index_query(db, cache, index_expr)?;
    let reader_file_id = cache.get_file_id();
    let access_position = index_expr.get_position();
    let query_realm = db
        .get_gmod_infer_index()
        .get_realm_at_offset(&reader_file_id, access_position);
    for population in db
        .get_numeric_range_population_index()
        .get_for_global(&table_global)
    {
        if population.file_id == reader_file_id {
            continue;
        }
        if access_index < population.start || access_index > population.end {
            continue;
        }
        if let Some(key_name) = key_name.as_deref()
            && population.write_roots.iter().any(|root| root == key_name)
        {
            continue;
        }
        let Some((pop_pos, reader_pos, roots)) =
            population_load_positions(db, population.file_id, reader_file_id, query_realm)
        else {
            continue;
        };
        if pop_pos >= reader_pos {
            continue;
        }
        let mut mutation_roots = Vec::with_capacity(1 + population.alias_roots.len());
        mutation_roots.push(population.table_global.as_str());
        mutation_roots.extend(population.alias_roots.iter().map(String::as_str));
        if load_ordered_file_between_has_global_table_uncertainty(
            db,
            &roots,
            pop_pos,
            reader_pos,
            &mutation_roots,
        ) {
            continue;
        }
        if file_has_global_table_uncertainty_after(
            db,
            population.file_id,
            &mutation_roots,
            population.call_range.end(),
        ) {
            continue;
        }
        if read_inside_nested_closure(index_expr)
            && current_file_has_any_top_level_global_table_uncertainty(
                db,
                cache,
                index_expr,
                &mutation_roots,
            )
        {
            continue;
        }
        if current_scope_has_prior_global_table_uncertainty(db, cache, index_expr, &mutation_roots)
        {
            continue;
        }
        return Some(population.value_type.clone());
    }
    None
}

fn numeric_global_table_index_query(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    index_expr: &LuaIndexExpr,
) -> Option<(smol_str::SmolStr, i64, Option<smol_str::SmolStr>)> {
    let LuaExpr::NameExpr(table_name) = index_expr.get_prefix_expr()? else {
        return None;
    };
    let table_global = table_name.get_name_text()?;
    if !db
        .get_numeric_range_population_index()
        .has_global(&table_global)
    {
        return None;
    }
    if !name_expr_is_global_root(db, cache, &table_name) {
        return None;
    }
    let access_index = index_expr_numeric_key_value(db, cache, index_expr)?;
    let key_name = match index_expr.get_index_key()? {
        LuaIndexKey::Expr(LuaExpr::NameExpr(name_expr)) => name_expr.get_name_text(),
        _ => None,
    };
    Some((table_global, access_index, key_name))
}

fn population_load_positions(
    db: &DbIndex,
    population_file_id: FileId,
    reader_file_id: FileId,
    query_realm: GmodRealm,
) -> Option<(
    usize,
    usize,
    Vec<(FileId, crate::GmodLoadRootKind, crate::GmodLoadOrderKey)>,
)> {
    let state = crate::GmodStateMask::from_realm(query_realm).as_caller_compatibility_mask();
    let roots = db.get_gmod_load_index().engine_roots_in_load_order(state);
    let pop_pos = roots
        .iter()
        .position(|(file_id, _, _)| *file_id == population_file_id);
    let reader_pos = roots
        .iter()
        .position(|(file_id, _, _)| *file_id == reader_file_id);
    Some((pop_pos?, reader_pos?, roots))
}

fn load_ordered_file_between_has_global_table_uncertainty(
    db: &DbIndex,
    roots: &[(FileId, crate::GmodLoadRootKind, crate::GmodLoadOrderKey)],
    pop_pos: usize,
    reader_pos: usize,
    mutation_roots: &[&str],
) -> bool {
    for (file_id, _, _) in &roots[pop_pos + 1..reader_pos] {
        let Some(tree) = db.get_vfs().get_syntax_tree(file_id) else {
            return true;
        };
        let Some(chunk) = LuaChunk::cast(tree.get_red_root()) else {
            return true;
        };
        let mut cache = LuaInferCache::new(*file_id, Default::default());
        if file_has_top_level_global_table_uncertainty(db, &mut cache, &chunk, mutation_roots) {
            return true;
        }
    }
    false
}

fn file_has_top_level_global_table_uncertainty(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    root: &LuaChunk,
    mutation_roots: &[&str],
) -> bool {
    let Some(block) = root.get_block() else {
        return true;
    };
    for stat in block.get_stats() {
        if top_level_stat_may_mutate_global_table(db, cache, &stat, mutation_roots) {
            return true;
        }
    }
    false
}

fn file_has_global_table_uncertainty_after(
    db: &DbIndex,
    file_id: FileId,
    mutation_roots: &[&str],
    after: TextSize,
) -> bool {
    let Some(tree) = db.get_vfs().get_syntax_tree(&file_id) else {
        return true;
    };
    let Some(chunk) = LuaChunk::cast(tree.get_red_root()) else {
        return true;
    };
    let Some(block) = chunk.get_block() else {
        return true;
    };
    for stat in block.get_stats().filter(|stat| stat.get_position() > after) {
        let mut cache = LuaInferCache::new(file_id, Default::default());
        if top_level_stat_may_mutate_global_table(db, &mut cache, &stat, mutation_roots) {
            return true;
        }
    }
    false
}

fn read_inside_nested_closure(index_expr: &LuaIndexExpr) -> bool {
    index_expr
        .syntax()
        .ancestors()
        .any(|ancestor| LuaClosureExpr::can_cast(ancestor.kind().into()))
}

fn current_file_has_any_top_level_global_table_uncertainty(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    index_expr: &LuaIndexExpr,
    mutation_roots: &[&str],
) -> bool {
    let Some(root) = LuaChunk::cast(index_expr.get_root()) else {
        return true;
    };
    file_has_top_level_global_table_uncertainty(db, cache, &root, mutation_roots)
}

fn current_scope_has_prior_global_table_uncertainty(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    index_expr: &LuaIndexExpr,
    mutation_roots: &[&str],
) -> bool {
    let mut before = index_expr.get_position();
    if enclosing_control_flow_has_prior_call(db, cache, index_expr, before, mutation_roots) {
        return true;
    }
    for block in index_expr.syntax().ancestors().filter_map(LuaBlock::cast) {
        for stat in block
            .get_stats()
            .take_while(|stat| stat.get_position() < before)
        {
            if top_level_stat_may_mutate_global_table(db, cache, &stat, mutation_roots) {
                return true;
            }
        }
        before = block.get_position();
    }
    false
}

fn enclosing_control_flow_has_prior_call(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    index_expr: &LuaIndexExpr,
    before: TextSize,
    mutation_roots: &[&str],
) -> bool {
    for stat in index_expr.syntax().ancestors().filter_map(LuaStat::cast) {
        if !matches!(
            stat,
            LuaStat::IfStat(_)
                | LuaStat::WhileStat(_)
                | LuaStat::RepeatStat(_)
                | LuaStat::ForStat(_)
                | LuaStat::ForRangeStat(_)
        ) {
            continue;
        }
        for call_expr in stat.descendants::<LuaCallExpr>() {
            if call_expr.get_position() < before
                && !node_is_inside_nested_closure(call_expr.syntax(), stat.syntax())
                && call_effect_overlaps_mutation_roots(db, cache, &call_expr, mutation_roots)
            {
                return true;
            }
        }
    }
    false
}

fn top_level_stat_may_mutate_global_table(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    stat: &LuaStat,
    mutation_roots: &[&str],
) -> bool {
    for call_expr in stat.descendants::<LuaCallExpr>() {
        if node_is_inside_nested_closure(call_expr.syntax(), stat.syntax()) {
            continue;
        }
        if call_effect_overlaps_mutation_roots(db, cache, &call_expr, mutation_roots) {
            return true;
        }
    }
    for assign_stat in stat.descendants::<LuaAssignStat>() {
        if node_is_inside_nested_closure(assign_stat.syntax(), stat.syntax()) {
            continue;
        }
        let (vars, _) = assign_stat.get_var_and_expr_list();
        if vars
            .iter()
            .any(|var| var_expr_may_mutate_global_table(var, mutation_roots))
        {
            return true;
        }
    }
    false
}

fn call_effect_overlaps_mutation_roots(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    call_expr: &LuaCallExpr,
    mutation_roots: &[&str],
) -> bool {
    let call_overlaps = match gmod_call_write_effect(db, cache, call_expr) {
        GmodCallWriteEffect::Globals(roots) => roots.iter().any(|root| {
            mutation_roots
                .iter()
                .any(|mutation_root| root == mutation_root)
        }),
        GmodCallWriteEffect::Unknown => same_file_call_effect_overlaps_mutation_roots(
            db,
            cache,
            call_expr,
            mutation_roots,
            &mut HashSet::default(),
        ),
    };
    call_overlaps
        || call_expr.get_args_list().is_some_and(|args| {
            args.get_args().any(|arg| {
                if let LuaExpr::CallExpr(ref nested_call) = arg
                    && call_effect_overlaps_mutation_roots(db, cache, &nested_call, mutation_roots)
                {
                    return true;
                }
                arg.descendants::<LuaCallExpr>().any(|nested_call| {
                    !node_is_inside_nested_closure(nested_call.syntax(), arg.syntax())
                        && call_effect_overlaps_mutation_roots(
                            db,
                            cache,
                            &nested_call,
                            mutation_roots,
                        )
                })
            })
        })
}

fn same_file_call_effect_overlaps_mutation_roots(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    call_expr: &LuaCallExpr,
    mutation_roots: &[&str],
    active_closures: &mut HashSet<TextRange>,
) -> bool {
    let Some(root) = LuaChunk::cast(call_expr.get_root()) else {
        return true;
    };
    let Some(closure) = resolve_same_file_named_function_closure(db, cache, &root, call_expr)
    else {
        return true;
    };
    let closure_range = closure.get_range();
    if !active_closures.insert(closure_range) {
        return true;
    }

    let overlaps = closure_effect_overlaps_mutation_roots(
        db,
        cache,
        &root,
        &closure,
        mutation_roots,
        active_closures,
    );
    active_closures.remove(&closure_range);
    overlaps
}

fn closure_effect_overlaps_mutation_roots(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    root: &LuaChunk,
    closure: &LuaClosureExpr,
    mutation_roots: &[&str],
    active_closures: &mut HashSet<TextRange>,
) -> bool {
    let Some(block) = closure.get_block() else {
        return true;
    };

    for assign_stat in block.descendants::<LuaAssignStat>() {
        if node_is_inside_nested_closure(assign_stat.syntax(), block.syntax()) {
            continue;
        }
        let (vars, _) = assign_stat.get_var_and_expr_list();
        if vars
            .iter()
            .any(|var| var_expr_may_mutate_global_table(var, mutation_roots))
        {
            return true;
        }
    }

    for nested_call in block.descendants::<LuaCallExpr>() {
        if node_is_inside_nested_closure(nested_call.syntax(), block.syntax()) {
            continue;
        }
        let call_overlaps = match gmod_call_write_effect(db, cache, &nested_call) {
            GmodCallWriteEffect::Globals(roots) => roots.iter().any(|root| {
                mutation_roots
                    .iter()
                    .any(|mutation_root| root == mutation_root)
            }),
            GmodCallWriteEffect::Unknown => {
                let Some(closure) =
                    resolve_same_file_named_function_closure(db, cache, root, &nested_call)
                else {
                    return true;
                };
                let closure_range = closure.get_range();
                if !active_closures.insert(closure_range) {
                    return true;
                }
                let overlaps = closure_effect_overlaps_mutation_roots(
                    db,
                    cache,
                    root,
                    &closure,
                    mutation_roots,
                    active_closures,
                );
                active_closures.remove(&closure_range);
                overlaps
            }
        };
        if call_overlaps {
            return true;
        }
    }

    false
}

fn node_is_inside_nested_closure(
    node: &glua_parser::LuaSyntaxNode,
    boundary: &glua_parser::LuaSyntaxNode,
) -> bool {
    node.ancestors()
        .take_while(|ancestor| ancestor != boundary)
        .any(|ancestor| LuaClosureExpr::can_cast(ancestor.kind().into()))
}

fn var_expr_may_mutate_global_table(var: &LuaVarExpr, mutation_roots: &[&str]) -> bool {
    match var {
        LuaVarExpr::NameExpr(name_expr) => name_expr
            .get_name_text()
            .is_some_and(|name| mutation_roots.iter().any(|root| *root == name)),
        LuaVarExpr::IndexExpr(index_expr) => index_expr_global_root_name(index_expr)
            .is_some_and(|name| mutation_roots.iter().any(|root| *root == name)),
    }
}

fn index_expr_global_root_name(index_expr: &LuaIndexExpr) -> Option<smol_str::SmolStr> {
    let mut prefix = index_expr.get_prefix_expr()?;
    while let LuaExpr::IndexExpr(parent_index) = prefix {
        prefix = parent_index.get_prefix_expr()?;
    }
    let LuaExpr::NameExpr(name_expr) = prefix else {
        return None;
    };
    name_expr.get_name_text()
}

type NumericTableIndexQuery = (
    crate::semantic::infer::narrow::var_ref_id::VarRefRootId,
    i64,
);

fn numeric_table_index_query(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    root: &LuaChunk,
    var_ref_id: &VarRefId,
    cache_key: &VarRefCacheKey,
) -> Option<NumericTableIndexQuery> {
    if !matches!(var_ref_id, VarRefId::IndexRef(..)) && var_ref_id.get_decl_id_ref().is_none() {
        return None;
    }
    // Reuse the query shape across walks in the same realm.
    let memo_key = (cache_key.clone(), cache.query_realm());
    if let Some(cached) = cache.tracked_get(
        |cache| &mut cache.numeric_table_index_query_cache,
        &memo_key,
    ) {
        return cached;
    }
    let frame = crate::db_index::derivation::open_frame();
    let result = numeric_table_index_query_uncached(db, cache, root, var_ref_id);
    cache.tracked_insert(
        |cache| &mut cache.numeric_table_index_query_cache,
        memo_key,
        result.clone(),
        frame,
    );
    result
}

fn numeric_table_index_query_uncached(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    root: &LuaChunk,
    var_ref_id: &VarRefId,
) -> Option<(
    crate::semantic::infer::narrow::var_ref_id::VarRefRootId,
    i64,
)> {
    if let VarRefId::IndexRef(query_root, query_path) = var_ref_id
        && let Some(index_name) = dynamic_bracket_index_name(query_path.deref())
        && let Some(index) = unambiguous_integer_const_name_value(
            db,
            cache,
            index_name,
            var_ref_id.position_in(cache.get_file_id()),
        )
    {
        return Some((query_root.clone(), index));
    }

    if let VarRefId::IndexRef(query_decl_root, _) = var_ref_id
        && let Some(decl_id) = query_decl_root.as_decl_id()
        && let Some(query) =
            numeric_table_index_query_from_decl_initializer(db, cache, root, decl_id)
    {
        return Some(query);
    }

    let decl_id = var_ref_id.get_decl_id_ref()?;
    numeric_table_index_query_from_decl_initializer(db, cache, root, decl_id)
}

fn numeric_table_index_query_from_decl_initializer(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    root: &LuaChunk,
    decl_id: LuaDeclId,
) -> Option<(
    crate::semantic::infer::narrow::var_ref_id::VarRefRootId,
    i64,
)> {
    let index_expr = own_index_initializer(db, cache.get_file_id(), root, decl_id)?;
    let access_index = index_expr_numeric_key_value(db, cache, &index_expr)?;
    let prefix_expr = index_expr.get_prefix_expr()?;
    let query_root = index_expr_root_id(db, cache, prefix_expr)?;
    Some((query_root, access_index))
}

fn index_expr_root_id(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    mut prefix_expr: LuaExpr,
) -> Option<crate::semantic::infer::narrow::var_ref_id::VarRefRootId> {
    while let LuaExpr::IndexExpr(index_expr) = prefix_expr {
        prefix_expr = index_expr.get_prefix_expr()?;
    }

    let LuaExpr::NameExpr(name_expr) = prefix_expr else {
        return None;
    };
    match get_var_expr_var_ref_id(db, cache, LuaExpr::NameExpr(name_expr))? {
        VarRefId::SelfRef(self_ref_id) => {
            Some(crate::semantic::infer::narrow::var_ref_id::VarRefRootId::SelfRef(self_ref_id))
        }
        VarRefId::VarRef(decl_id) => {
            Some(crate::semantic::infer::narrow::var_ref_id::VarRefRootId::Decl(decl_id))
        }
        _ => None,
    }
}

fn resolve_same_file_named_function_closure(
    db: &DbIndex,
    cache: &LuaInferCache,
    root: &LuaChunk,
    call_expr: &LuaCallExpr,
) -> Option<LuaClosureExpr> {
    let LuaExpr::NameExpr(name_expr) = call_expr.get_prefix_expr()? else {
        return None;
    };
    if let Some(decl_id) = db
        .get_reference_index()
        .get_var_reference_decl(&cache.get_file_id(), name_expr.get_range())
        && let Some(decl) = db.get_decl_index().get_decl(&decl_id)
        && let Some(token) = decl.get_syntax_id().to_token_from_root(root.syntax())
        && let Some(parent) = token.parent()
    {
        for ancestor in parent.ancestors() {
            if let Some(func_stat) = LuaFuncStat::cast(ancestor.clone()) {
                return func_stat.get_closure();
            }
            if let Some(local_func_stat) = LuaLocalFuncStat::cast(ancestor) {
                return local_func_stat.get_closure();
            }
        }
    }

    let name_text = name_expr.get_name_text()?;
    for block in call_expr.ancestors::<LuaBlock>() {
        let mut matched = block
            .get_stats()
            .take_while(|stat| stat.get_position() < call_expr.get_position())
            .filter_map(|stat| match stat {
                LuaStat::LocalFuncStat(local_func) => local_func
                    .get_local_name()
                    .and_then(|name| name.get_name_token())
                    .is_some_and(|token| token.get_name_text() == name_text)
                    .then(|| local_func.get_closure())
                    .flatten(),
                LuaStat::FuncStat(func_stat) => {
                    simple_func_stat_name_matches(&func_stat, &name_text)
                        .then(|| func_stat.get_closure())
                        .flatten()
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        let mut matched = matched.drain(..);
        let Some(closure) = matched.next() else {
            continue;
        };
        if matched.next().is_some() {
            return None;
        }
        return Some(closure);
    }
    None
}

fn simple_func_stat_name_matches(func_stat: &LuaFuncStat, name: &str) -> bool {
    let Some(LuaVarExpr::NameExpr(name_expr)) = func_stat.get_func_name() else {
        return false;
    };
    name_expr
        .get_name_text()
        .is_some_and(|name_text| name_text == name)
}

fn index_expr_writes_param_at_for_var(
    index_expr: &LuaIndexExpr,
    param_name: &str,
    for_var_name: &str,
) -> bool {
    let Some(prefix) = index_expr.get_prefix_expr() else {
        return false;
    };
    let LuaExpr::NameExpr(prefix_name) = prefix else {
        return false;
    };
    if prefix_name.get_name_text().as_deref() != Some(param_name) {
        return false;
    }

    let Some(LuaIndexKey::Expr(LuaExpr::NameExpr(key_name))) = index_expr.get_index_key() else {
        return false;
    };
    key_name.get_name_text().as_deref() == Some(for_var_name)
}

fn numeric_for_bounds_cover_index(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    for_stat: &glua_parser::LuaForStat,
    access_index: i64,
) -> bool {
    let iter_exprs = for_stat.get_iter_expr().collect::<Vec<_>>();
    let [start_expr, end_expr] = iter_exprs.as_slice() else {
        return false;
    };
    let Some(start) = integer_const_expr_value(db, cache, start_expr) else {
        return false;
    };
    let Some(end) = integer_const_expr_value(db, cache, end_expr) else {
        return false;
    };
    access_index >= start && access_index <= end
}

fn integer_const_expr_value(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    expr: &LuaExpr,
) -> Option<i64> {
    match infer_expr(db, cache, expr.clone()).ok()? {
        LuaType::IntegerConst(value) | LuaType::DocIntegerConst(value) => Some(value),
        _ => None,
    }
}

fn numeric_table_index_query_key_name(var_ref_id: &VarRefId) -> Option<&str> {
    let VarRefId::IndexRef(_, query_path) = var_ref_id else {
        return None;
    };
    dynamic_bracket_index_name(query_path.deref())
}

fn numeric_table_index_query_key_name_from_initializer(
    db: &DbIndex,
    file_id: FileId,
    root: &LuaChunk,
    var_ref_id: &VarRefId,
) -> Option<smol_str::SmolStr> {
    let decl_id = match var_ref_id {
        VarRefId::IndexRef(query_root, _) => query_root.as_decl_id(),
        _ => var_ref_id.get_decl_id_ref(),
    }?;
    let index_expr = own_index_initializer(db, file_id, root, decl_id)?;
    let LuaIndexKey::Expr(LuaExpr::NameExpr(name_expr)) = index_expr.get_index_key()? else {
        return None;
    };
    name_expr.get_name_text()
}

fn dynamic_bracket_index_name(path: &str) -> Option<&str> {
    path.rsplit('.')
        .next()?
        .strip_prefix('[')?
        .strip_suffix(']')
}

fn unambiguous_integer_const_name_value(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    name: &str,
    before: Option<TextSize>,
) -> Option<i64> {
    // The scan below walks the whole decl tree; each distinct (name,
    // position) pays it at most once per inference wave.
    let memo_key = (smol_str::SmolStr::new(name), before);
    if let Some(cached) = cache.unambiguous_int_const_cache.get(&memo_key) {
        return *cached;
    }
    let result = unambiguous_integer_const_name_value_uncached(db, cache, name, before);
    cache.unambiguous_int_const_cache.insert(memo_key, result);
    result
}

/// Per-file `name -> decls` lookup, built once from the decl tree on first
/// use. The integer-const scan below used to walk every decl in the file per
/// distinct (name, position) query; the index pays that walk once per wave
/// and each query then only visits its same-named decls. `LuaDeclId.position`
/// is the decl's range start, so filtering on it matches the old scan exactly.
fn file_decl_name_index<'a>(
    db: &DbIndex,
    cache: &'a mut LuaInferCache,
) -> Option<&'a FxHashMap<SmolStr, Vec<LuaDeclId>>> {
    let file_id = cache.get_file_id();
    let tree = db.get_decl_index().get_decl_tree(&file_id);
    if cache.decl_name_index.is_none() {
        let mut index: FxHashMap<SmolStr, Vec<LuaDeclId>> = FxHashMap::default();
        if let Some(tree) = tree {
            for decl in tree.get_decls().values() {
                index
                    .entry(SmolStr::new(decl.get_name()))
                    .or_default()
                    .push(decl.get_id());
            }
        }
        cache.decl_name_index = Some(index);
    }
    cache.decl_name_index.as_ref()
}

fn unambiguous_integer_const_name_value_uncached(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    name: &str,
    before: Option<TextSize>,
) -> Option<i64> {
    let decl_ids = file_decl_name_index(db, cache)?.get(&SmolStr::new(name))?;
    let mut value = None;
    for decl_id in decl_ids {
        if before.is_some_and(|before| decl_id.position > before) {
            continue;
        }
        let type_cache = db.get_type_index().get_type_cache(&(*decl_id).into())?;
        let decl_value = match type_cache.as_type() {
            LuaType::IntegerConst(value) | LuaType::DocIntegerConst(value) => *value,
            _ => return None,
        };
        match value {
            Some(existing) if existing != decl_value => return None,
            Some(_) => {}
            None => value = Some(decl_value),
        }
    }
    value
}

fn var_ref_matches_root(
    var_ref_id: &VarRefId,
    root: &crate::semantic::infer::narrow::var_ref_id::VarRefRootId,
) -> bool {
    match var_ref_id {
        VarRefId::VarRef(decl_id) => root.as_decl_id() == Some(*decl_id),
        VarRefId::SelfRef(self_ref_id) => root.receiver_eq(&self_ref_id.receiver),
        VarRefId::IndexRef(index_root, _) => index_root == root,
        _ => false,
    }
}

fn var_ref_is_name(db: &DbIndex, var_ref_id: &VarRefId, name: &str) -> bool {
    let Some(decl_id) = var_ref_id.get_decl_id_ref() else {
        return false;
    };
    db.get_decl_index()
        .get_decl(&decl_id)
        .is_some_and(|decl| decl.get_name() == name)
}

fn assignment_vars_write_root(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    vars: &[LuaVarExpr],
    root: &crate::semantic::infer::narrow::var_ref_id::VarRefRootId,
) -> bool {
    vars.iter().any(|var| {
        get_var_expr_var_ref_id(db, cache, var.to_expr())
            .is_some_and(|var_ref_id| var_ref_matches_root(&var_ref_id, root))
    })
}

fn assignment_vars_write_dynamic_key_name(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    vars: &[LuaVarExpr],
    key_name: &str,
) -> bool {
    vars.iter().any(|var| {
        if let LuaVarExpr::NameExpr(name_expr) = var
            && name_expr.get_name_text().as_deref() == Some(key_name)
        {
            return true;
        }

        get_var_expr_var_ref_id(db, cache, var.to_expr())
            .is_some_and(|var_ref_id| var_ref_is_name(db, &var_ref_id, key_name))
    })
}

fn call_is_inside_nested_closure_expr(call_expr: &LuaCallExpr, expr_range: TextRange) -> bool {
    call_expr.ancestors::<LuaClosureExpr>().any(|closure| {
        let closure_range = closure.get_range();
        closure_range.start() >= expr_range.start() && closure_range.end() <= expr_range.end()
    })
}

fn index_expr_numeric_key_value(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    index_expr: &LuaIndexExpr,
) -> Option<i64> {
    match index_expr.get_index_key()? {
        LuaIndexKey::Expr(key_expr) => integer_const_expr_value(db, cache, &key_expr),
        LuaIndexKey::Integer(number) => match number.get_number_value() {
            NumberResult::Int(value) => Some(value),
            _ => None,
        },
        LuaIndexKey::Idx(value) => Some(value as i64),
        _ => None,
    }
}

fn assigned_prefix_member_type(
    db: &DbIndex,
    cache: &LuaInferCache,
    query_ref_id: &VarRefId,
    assigned_type: &LuaType,
    assigned_at: TextSize,
) -> Result<Option<LuaType>, InferFailReason> {
    let VarRefId::IndexRef(_, path) = query_ref_id else {
        return Ok(None);
    };

    if path.contains('.') {
        return Ok(None);
    }

    let key = LuaMemberKey::name(path.to_string());
    let Some(type_id) = assigned_member_type_id(assigned_type) else {
        return Ok(None);
    };

    resolve_assigned_type_member(db, cache, &type_id, &key, assigned_at).map(Some)
}

fn assigned_member_type_id(assigned_type: &LuaType) -> Option<LuaTypeDeclId> {
    match assigned_type {
        LuaType::Instance(instance) => assigned_member_type_id(instance.get_base()),
        LuaType::Union(union) => {
            let mut resolved = None;
            for typ in union.types().filter(|typ| !typ.is_nil()) {
                let type_id = assigned_member_type_id(typ)?;
                if resolved
                    .as_ref()
                    .is_some_and(|existing| existing != &type_id)
                {
                    return None;
                }
                resolved = Some(type_id);
            }
            resolved
        }
        LuaType::Def(type_id) | LuaType::Ref(type_id) => Some(type_id.clone()),
        _ => None,
    }
}

fn is_class_instance_type(db: &DbIndex, typ: &LuaType) -> bool {
    let Some(type_id) = assigned_member_type_id(typ) else {
        return false;
    };

    db.get_type_index()
        .get_type_decl(&type_id)
        .is_some_and(|decl| decl.is_class())
}

fn resolve_assigned_type_member(
    db: &DbIndex,
    cache: &LuaInferCache,
    type_id: &LuaTypeDeclId,
    key: &LuaMemberKey,
    access_position: TextSize,
) -> InferResult {
    let type_index = db.get_type_index();
    let type_decl = type_index
        .get_type_decl(type_id)
        .ok_or(InferFailReason::None)?;

    let owner = LuaMemberOwner::Type(type_id.clone());
    if let Some(member_item) = db.get_member_index().get_member_item(&owner, key) {
        return member_item.resolve_type_with_realm_at_offset(
            db,
            &cache.get_file_id(),
            access_position,
        );
    }

    if let Some(global_owner) = type_id.global_member_owner(db)
        && let Some(member_item) = db.get_member_index().get_member_item(&global_owner, key)
    {
        return member_item.resolve_type_with_realm_at_offset(
            db,
            &cache.get_file_id(),
            access_position,
        );
    }

    if type_decl.is_class()
        && let Some(super_types) = type_index.get_super_types(type_id)
    {
        for super_type in super_types {
            let Some(super_type_id) = assigned_member_type_id(&super_type) else {
                continue;
            };
            match resolve_assigned_type_member(db, cache, &super_type_id, key, access_position) {
                Ok(member_type) => return Ok(member_type),
                Err(InferFailReason::FieldNotFound) | Err(InferFailReason::None) => {}
                Err(err) => return Err(err),
            }
        }
    }

    Err(InferFailReason::FieldNotFound)
}

fn antecedent_has_relevant_special_call_effect_before_node(
    db: &DbIndex,
    tree: &FlowTree,
    cache: &mut LuaInferCache,
    root: &LuaChunk,
    flow_id: FlowId,
    flow_node: &FlowNode,
    var_ref_id: &VarRefId,
) -> bool {
    let passed_to_call = var_ref_passed_to_call(db, tree.get_narrowing_capability(), var_ref_id);
    let effects = SpecialCallSearch {
        asserted: passed_to_call,
        indexed: db
            .get_flow_index()
            .has_special_call_effect_for(&cache.get_file_id(), var_ref_id),
        began: crate::db_index::derivation::scope_mark(),
    };
    if !effects.asserted && !effects.indexed {
        return false;
    }
    let var_key = VarRefCacheKey::from(var_ref_id);
    let mut visited = HashSet::default();
    match flow_node.antecedent {
        Some(FlowAntecedent::Single(prev)) => antecedent_has_relevant_special_call_effect(
            db,
            tree,
            cache,
            root,
            prev,
            flow_id,
            var_ref_id,
            effects,
            &var_key,
            &mut visited,
        ),
        Some(FlowAntecedent::Multiple(idx)) => {
            tree.get_multi_antecedents(idx).is_some_and(|prevs| {
                prevs.iter().copied().any(|prev| {
                    antecedent_has_relevant_special_call_effect(
                        db,
                        tree,
                        cache,
                        root,
                        prev,
                        flow_id,
                        var_ref_id,
                        effects,
                        &var_key,
                        &mut visited,
                    )
                })
            })
        }
        None => false,
    }
}

/// What a global cleared to `nil` here holds once other code has set it: the type its writers
/// give it, or `unknown` when they name no class between them.
pub(super) fn global_nil_placeholder_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    var_ref_id: &VarRefId,
) -> Option<LuaType> {
    let (name, position) = match var_ref_id {
        VarRefId::GlobalName(name, position) => (name.as_str(), Some(*position)),
        VarRefId::VarRef(decl_id) => {
            let decl = db.get_decl_index().get_decl(decl_id)?;
            decl.is_global().then(|| (decl.get_name(), None))?
        }
        _ => return None,
    };
    let file_id = cache.get_file_id();
    let stored_by_writers = || {
        let skips_untyped =
            db.stage_rule_holds(crate::db_index::derivation::StageRule::SkipUntypedWriters);
        let modules = db.get_module_index();
        let tiers = db.get_global_index().get_global_decl_id_priority_tiers(
            name,
            modules,
            modules.get_workspace_id(file_id)?,
        )?;
        let (_, writers) = tiers.into_iter().next()?;
        writers
            .into_iter()
            .filter_map(
                |decl_id| match db.get_type_index().get_type_cache(&decl_id.into()) {
                    Some(cache) => Some(cache.as_type().clone()),
                    None => skips_untyped.then_some(LuaType::Unknown),
                },
            )
            .filter(|typ| !typ.is_nil())
            .reduce(|stored, typ| TypeOps::Union.apply(db, &stored, &typ))
            .map(|stored| {
                if remove_false_or_nil(stored.clone()).is_custom_type() {
                    stored
                } else {
                    LuaType::Unknown
                }
            })
    };
    match infer_global_type_cached(db, cache, position, name) {
        Ok(LuaType::Nil) | Err(InferFailReason::None) => stored_by_writers(),
        Ok(LuaType::Any | LuaType::Unknown | LuaType::Never) | Err(_) => None,
        Ok(typ) => Some(typ),
    }
}

/// Returns true when `expr` is a table-constructor literal `{ ... }`, unwrapping
/// redundant parentheses (e.g. `({})`). Used to detect value-replacement
/// assignments where the RHS introduces a fresh table identity.
fn expr_is_table_constructor(expr: &LuaExpr) -> bool {
    match expr {
        LuaExpr::TableExpr(_) => true,
        LuaExpr::ParenExpr(paren_expr) => paren_expr
            .get_expr()
            .is_some_and(|inner| expr_is_table_constructor(&inner)),
        _ => false,
    }
}

/// The narrowed type of a `X = X or {}` bootstrap assignment.
fn guarded_self_assignment_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    type_owner: Option<&LuaTypeOwner>,
    var_ref_id: &VarRefId,
    expr: &LuaExpr,
) -> Option<LuaType> {
    if !is_self_coalescing_or_expr(db, cache, var_ref_id, expr) {
        return None;
    }

    match type_owner? {
        LuaTypeOwner::Decl(decl_id) => {
            let decl = db.get_decl_index().get_decl(decl_id)?;
            if !decl.is_global() {
                return None;
            }

            let type_cache = db
                .get_type_index()
                .get_type_cache(&LuaTypeOwner::Decl(*decl_id))?;
            if !type_cache.is_infer() || !type_cache.as_type().is_table() {
                return None;
            }

            Some(type_cache.as_type().clone())
        }
        // The member's own cache holds only this write's table. That table
        // is the live value only while nothing else replaces it, so when a
        // sibling assignment sits inside a function — which can run at any
        // time relative to this read — the aggregate over every writer is
        // read through the ordinary member resolution instead.
        type_owner @ LuaTypeOwner::Member(member_id) => {
            let type_cache = db.get_type_index().get_type_cache(type_owner)?;
            if !type_cache.is_infer() || !type_cache.as_type().is_table() {
                return None;
            }
            if !has_function_scoped_sibling_assignment(db, *member_id) {
                return None;
            }

            get_var_ref_type(db, cache, var_ref_id)
                .ok()
                .map(remove_false_or_nil)
        }
        _ => None,
    }
}

/// True when some other writer of the same owner and key assigns the whole
/// value from inside a function body, so its write is unordered with respect to
/// any read outside that body.
fn has_function_scoped_sibling_assignment(db: &DbIndex, member_id: LuaMemberId) -> bool {
    let member_index = db.get_member_index();
    let Some(owner) = member_index.get_current_owner(&member_id) else {
        return false;
    };
    let Some(member) = member_index.get_member(&member_id) else {
        return false;
    };

    member_index
        .get_members_for_owner_key(owner, member.get_key())
        .into_iter()
        .any(|sibling| {
            sibling.get_id() != member_id
                && sibling.get_feature().is_file_define()
                && sibling.get_syntax_id().get_kind() == glua_parser::LuaSyntaxKind::IndexExpr
                && member_index
                    .member_function_scope_range(sibling.get_id())
                    .is_some()
        })
}

fn assignment_flow_info_cannot_match(
    tree: &FlowTree,
    flow_id: FlowId,
    var_ref_id: &VarRefId,
) -> bool {
    matches!(var_ref_id, VarRefId::IndexRef(..))
        && tree
            .get_assignment_flow_info(flow_id)
            .is_some_and(|info| assignment_cannot_match(info, var_ref_id))
}

/// Whether no target of the assignment `info` describes writes the index
/// reference `var_ref_id` or a table it is read through.
pub(super) fn assignment_cannot_match(
    info: &crate::AssignmentFlowInfo,
    var_ref_id: &VarRefId,
) -> bool {
    let VarRefId::IndexRef(root, query_path) = var_ref_id else {
        return false;
    };
    if info.is_empty() {
        return false;
    }
    if info.has_unknown_index_target {
        return false;
    }
    let root_decl_id = match root {
        super::VarRefRootId::SelfRef(self_ref) => Some(self_ref.self_decl_id),
        root => root.as_decl_id(),
    };
    if info
        .name_targets
        .iter()
        .any(|target| Some(target.decl_id) == root_decl_id)
    {
        return false;
    }

    !info.index_paths.iter().any(|path| {
        let path = path.deref().as_str();
        let query_path = query_path.deref().as_str();
        query_path == path
            || query_path
                .strip_prefix(path)
                .is_some_and(|rest| rest.starts_with('.'))
    })
}

fn maybe_get_collection_append_assignment_type(
    db: &DbIndex,
    tree: &FlowTree,
    cache: &mut LuaInferCache,
    root: &LuaChunk,
    var_ref_id: &VarRefId,
    flow_id: FlowId,
    flow_node: &FlowNode,
    var: &LuaVarExpr,
    exprs: &[LuaExpr],
    idx: usize,
    policy: FlowWalkPolicy,
) -> Result<Option<LuaType>, InferFailReason> {
    let LuaVarExpr::IndexExpr(index_expr) = var else {
        return Ok(None);
    };
    if !is_collection_append_write(index_expr) {
        return Ok(None);
    }

    let Some(prefix_expr) = index_expr.get_prefix_expr() else {
        return Ok(None);
    };
    let LuaExpr::IndexExpr(prefix_index_expr) = prefix_expr else {
        return Ok(None);
    };
    let Some(prefix_var_ref_id) =
        get_var_expr_var_ref_id(db, cache, LuaExpr::IndexExpr(prefix_index_expr.clone()))
    else {
        return Ok(None);
    };
    if prefix_var_ref_id != *var_ref_id {
        return Ok(None);
    }
    if !is_inferred_member_collection_expr(db, cache, &prefix_index_expr)? {
        return Ok(None);
    }

    let source_type = match get_antecedent_type_for_flow_node(
        db, tree, cache, root, var_ref_id, flow_id, flow_node, policy,
    ) {
        Ok(ty) => ty,
        Err(InferFailReason::UnResolveDeclType(decl_id))
            if should_treat_unresolved_decl_as_nil(db, decl_id) =>
        {
            LuaType::Nil
        }
        Err(err) => return Err(err),
    };
    let Some(source_base) = infer_collection_base_type(db, &source_type) else {
        return Ok(None);
    };

    let value_type = infer_expr_list_value_type_at(db, cache, exprs, idx)?;
    let Some(value_type) = value_type else {
        return Ok(None);
    };

    let widened_base = TypeOps::Union.apply(db, &source_base, &value_type);
    Ok(Some(LuaType::Array(
        LuaArrayType::from_base_type(widened_base).into(),
    )))
}

fn is_collection_append_write(index_expr: &LuaIndexExpr) -> bool {
    let Some(prefix_expr) = index_expr.get_prefix_expr() else {
        return false;
    };
    let Some(LuaIndexKey::Expr(index_key_expr)) = index_expr.get_index_key() else {
        return false;
    };
    let LuaExpr::BinaryExpr(binary_expr) = index_key_expr else {
        return false;
    };
    if binary_expr
        .get_op_token()
        .is_none_or(|token| token.get_op() != BinaryOperator::OpAdd)
    {
        return false;
    }

    let Some((left, right)) = binary_expr.get_exprs() else {
        return false;
    };
    if !is_literal_integer_one(&right) {
        return false;
    }

    let LuaExpr::UnaryExpr(unary_expr) = left else {
        return false;
    };
    if unary_expr
        .get_op_token()
        .is_none_or(|token| token.get_op() != UnaryOperator::OpLen)
    {
        return false;
    }

    let Some(len_expr) = unary_expr.get_expr() else {
        return false;
    };
    expr_access_path(&prefix_expr) == expr_access_path(&len_expr)
}

fn is_inferred_member_collection_expr(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    index_expr: &LuaIndexExpr,
) -> Result<bool, InferFailReason> {
    let Some(prefix_expr) = index_expr.get_prefix_expr() else {
        return Ok(false);
    };
    let prefix_type = infer_expr(db, cache, prefix_expr)?;
    let Some(owner) = get_member_owner_for_prefix_type(prefix_type) else {
        return Ok(false);
    };
    let Some(index_key) = index_expr.get_index_key() else {
        return Ok(false);
    };
    let member_key = LuaMemberKey::from_index_key(db, cache, &index_key)?;
    let members = db
        .get_member_index()
        .get_members_for_owner_key(&owner, &member_key);
    if members.is_empty() {
        return Ok(false);
    }

    let mut saw_collection = false;
    for member in members {
        let Some(type_cache) = db.get_type_index().get_type_cache(&member.get_id().into()) else {
            continue;
        };
        if !type_cache.is_infer() {
            return Ok(false);
        }
        if normalize_infer_collection_type(db, type_cache.as_type()).is_none() {
            return Ok(false);
        }
        saw_collection = true;
    }

    Ok(saw_collection)
}

fn get_member_owner_for_prefix_type(prefix_type: LuaType) -> Option<LuaMemberOwner> {
    match prefix_type {
        LuaType::TableConst(in_file_range) => Some(LuaMemberOwner::Element(in_file_range)),
        LuaType::Def(def_id) | LuaType::Ref(def_id) => Some(LuaMemberOwner::Type(def_id)),
        LuaType::Instance(instance) => Some(LuaMemberOwner::Element(instance.get_range().clone())),
        _ => None,
    }
}

fn normalize_infer_collection_type(db: &DbIndex, typ: &LuaType) -> Option<()> {
    infer_collection_base_type(db, typ).map(|_| ())
}

fn infer_collection_base_type(db: &DbIndex, typ: &LuaType) -> Option<LuaType> {
    match typ {
        LuaType::Array(array) => Some(array.get_base().clone()),
        LuaType::Tuple(tuple) if tuple.is_infer_resolve() => Some(tuple.cast_down_array_base(db)),
        LuaType::TableConst(range) => crate::table_const_array_base(db, range),
        LuaType::TypeGuard(inner) => infer_collection_base_type(db, inner),
        LuaType::Union(union) => infer_collection_base_types(db, union.types()),
        LuaType::Intersection(intersection) => {
            infer_collection_base_types(db, intersection.get_types().iter())
        }
        LuaType::MergedTable(merged_table) => {
            infer_collection_base_types(db, merged_table.get_types().iter())
        }
        LuaType::MultiLineUnion(union) => {
            infer_collection_base_types(db, union.get_unions().iter().map(|(typ, _)| typ))
        }
        _ => None,
    }
}

fn infer_collection_base_types<'a>(
    db: &DbIndex,
    types: impl Iterator<Item = &'a LuaType>,
) -> Option<LuaType> {
    let mut base_type = None;
    for typ in types {
        if typ.is_never() {
            continue;
        }

        let collection_base = infer_collection_base_type(db, typ)?;
        base_type = Some(match base_type {
            Some(current) => TypeOps::Union.apply(db, &current, &collection_base),
            None => collection_base,
        });
    }

    base_type
}

fn expr_access_path(expr: &LuaExpr) -> Option<smol_str::SmolStr> {
    match expr {
        LuaExpr::NameExpr(name_expr) => name_expr.get_access_path(),
        LuaExpr::IndexExpr(index_expr) => index_expr.get_access_path(),
        _ => None,
    }
}

fn is_literal_integer_one(expr: &LuaExpr) -> bool {
    let LuaExpr::LiteralExpr(literal_expr) = expr else {
        return false;
    };

    matches!(
        literal_expr.get_literal(),
        Some(LuaLiteralToken::Number(number))
            if matches!(number.get_number_value(), NumberResult::Int(1))
    )
}

/// The index expression `decl_id` takes its value from, when `file_id`, which
/// `root` parses, declares it.
fn own_index_initializer(
    db: &DbIndex,
    file_id: FileId,
    root: &LuaChunk,
    decl_id: LuaDeclId,
) -> Option<LuaIndexExpr> {
    if decl_id.file_id != file_id {
        return None;
    }
    let initializer = db.get_decl_index().get_decl(&decl_id)?.get_initializer()?;
    if initializer.get_ret_idx() != 0 {
        return None;
    }
    let expr_id = initializer.get_expr_syntax_id();
    if !LuaIndexExpr::can_cast(expr_id.get_kind()) {
        return None;
    }
    expr_id
        .to_node_from_root(root.syntax())
        .and_then(LuaIndexExpr::cast)
}

fn try_infer_decl_initializer_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    root: &LuaChunk,
    var_ref_id: &VarRefId,
) -> Result<Option<LuaType>, InferFailReason> {
    let Some(decl_id) = var_ref_id.get_decl_id_ref() else {
        return Ok(None);
    };

    let decl = db
        .get_decl_index()
        .get_decl(&decl_id)
        .ok_or(InferFailReason::None)?;

    let Some(initializer) = decl.get_initializer() else {
        return Ok(None);
    };

    let Some(node) = initializer
        .get_expr_syntax_id()
        .to_node_from_root(root.syntax())
    else {
        return Ok(None);
    };

    let Some(expr) = LuaExpr::cast(node) else {
        return Ok(None);
    };

    let ret_idx = initializer.get_ret_idx();
    let initializer_is_call = matches!(&expr, LuaExpr::CallExpr(_));
    let init_type = match infer_expr(db, cache, expr)? {
        LuaType::Variadic(variadic) => variadic.get_type(ret_idx).cloned().unwrap_or(LuaType::Nil),
        ty if ret_idx == 0 => ty,
        LuaType::Unknown if initializer_is_call => LuaType::Unknown,
        _ => LuaType::Nil,
    };

    // A global's initializer is a stand-in for the declaration's own cache,
    // which widens a mutable declaration's primitive literals when its writes
    // bind. Skip the widen here and a walk that reaches this node before the
    // declaration bound answers `integerconst(0)` where the settled cache will
    // hold `integer` — which of the two a consumer sees then depends on
    // scheduling, not on the source. Locals keep literal precision instead:
    // their settled read is the flow merge of every write, so the substitute
    // stays raw.
    let init_type = if decl.is_global() {
        crate::compilation::analyzer::widen_mutable_decl_literal(
            db,
            &decl_id.into(),
            LuaTypeCache::InferType(init_type),
        )
        .as_type()
        .clone()
    } else {
        init_type
    };

    Ok(Some(init_type))
}

/// Whether `expr` reads its value out of `var_ref_id`'s current value and can
/// never be that value, as `node = node.parent`, `ent = ent.t or fallback` and
/// `ent = ent and ent.t` are: the variable then holds what its old value
/// stored, not a narrower view of the old value.
fn value_is_read_out_of_var(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    var_ref_id: &VarRefId,
    expr: &LuaExpr,
) -> bool {
    let mut reads_member = false;
    value_avoids_var(db, cache, var_ref_id, expr, &mut reads_member) && reads_member
}

/// Whether no value `expr` can produce is `var_ref_id`'s current value,
/// noting in `reads_member` a value read out of one of its members.
fn value_avoids_var(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    var_ref_id: &VarRefId,
    expr: &LuaExpr,
    reads_member: &mut bool,
) -> bool {
    match expr {
        LuaExpr::ParenExpr(paren_expr) => paren_expr
            .get_expr()
            .is_some_and(|inner| value_avoids_var(db, cache, var_ref_id, &inner, reads_member)),
        LuaExpr::BinaryExpr(binary_expr) => {
            let (Some(op), Some((left, right))) = (
                binary_expr.get_op_token().map(|token| token.get_op()),
                binary_expr.get_exprs(),
            ) else {
                return true;
            };
            match op {
                // The left operand of `and` is the value only when it is falsy.
                BinaryOperator::OpAnd => {
                    value_avoids_var(db, cache, var_ref_id, &right, reads_member)
                }
                BinaryOperator::OpOr => {
                    value_avoids_var(db, cache, var_ref_id, &left, reads_member)
                        && value_avoids_var(db, cache, var_ref_id, &right, reads_member)
                }
                _ => true,
            }
        }
        LuaExpr::IndexExpr(index_expr) => {
            let mut prefix = index_expr.get_prefix_expr();
            while let Some(LuaExpr::IndexExpr(parent)) = prefix {
                prefix = parent.get_prefix_expr();
            }
            if prefix.and_then(|root| get_var_expr_var_ref_id(db, cache, root))
                == Some(var_ref_id.clone())
            {
                *reads_member = true;
            }
            true
        }
        LuaExpr::NameExpr(_) => {
            get_var_expr_var_ref_id(db, cache, expr.clone()).is_none_or(|read| read != *var_ref_id)
        }
        _ => true,
    }
}

fn is_self_coalescing_or_expr(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    var_ref_id: &VarRefId,
    expr: &LuaExpr,
) -> bool {
    if let LuaExpr::BinaryExpr(bin_expr) = expr {
        if let Some(op_token) = bin_expr.get_op_token() {
            if op_token.get_op() == BinaryOperator::OpOr {
                if let Some(left) = bin_expr.get_left_expr() {
                    if let Some(left_ref_id) = get_var_expr_var_ref_id(db, cache, left) {
                        return left_ref_id == *var_ref_id;
                    }
                }
            }
        }
    }
    false
}

fn prefer_table_of_over_bare_table(_db: &DbIndex, ty: LuaType) -> LuaType {
    match ty {
        LuaType::Union(u) => {
            let mut types = u.into_vec();
            let has_table_of = types.iter().any(|t| matches!(t, LuaType::TableOf(_)));
            let has_bare_table = types.iter().any(|t| matches!(t, LuaType::Table));
            if has_table_of && has_bare_table {
                types.retain(|t| !matches!(t, LuaType::Table));
                if types.len() == 1 {
                    types.into_iter().next().unwrap_or(LuaType::Unknown)
                } else {
                    LuaUnionType::from_vec(types).into()
                }
            } else {
                LuaType::Union(u)
            }
        }
        _ => ty,
    }
}

/// Check whether an explicit `---@param x string = "literal"` default is
/// still live at a given use site by walking the flow graph backward.
///
/// Returns `true` only when the declaration origin for `decl_id` is reachable
/// from `use_flow_id` without passing through a killing assignment.  A
/// self-coalescing `x = x or ...` assignment is NOT a kill — it is a fallback
/// that the explicit default takes precedence over.  Any other assignment to
/// the same variable kills the explicit default.
pub fn explicit_param_string_default_reaches_flow(
    db: &DbIndex,
    tree: &FlowTree,
    cache: &mut LuaInferCache,
    root: &LuaChunk,
    decl_id: LuaDeclId,
    use_flow_id: FlowId,
) -> bool {
    let var_ref_id = VarRefId::VarRef(decl_id);
    let mut visited = HashSet::default();
    explicit_default_reaches_inner(
        db,
        tree,
        cache,
        root,
        &var_ref_id,
        use_flow_id,
        &mut visited,
    )
}

fn explicit_default_reaches_inner(
    db: &DbIndex,
    tree: &FlowTree,
    cache: &mut LuaInferCache,
    root: &LuaChunk,
    var_ref_id: &VarRefId,
    flow_id: FlowId,
    visited: &mut HashSet<FlowId>,
) -> bool {
    if !visited.insert(flow_id) {
        return false;
    }

    let Some(ref flow_node) = tree.get_flow_node(flow_id) else {
        return false;
    };

    match &flow_node.kind {
        // Reached the declaration origin for our target variable —
        // explicit default is proven valid.
        FlowNodeKind::DeclPosition(position) => {
            if var_ref_id.get_decl_id_ref() == Some(LuaDeclId::new(cache.get_file_id(), *position))
            {
                true
            } else {
                walk_antecedents_for_explicit_default(
                    db, tree, cache, root, var_ref_id, flow_node, visited,
                )
            }
        }
        // For parameters, the flow tree may not have a DeclPosition node;
        // reaching Start without encountering a killing assignment proves
        // the explicit default is still live.
        FlowNodeKind::Start => true,
        FlowNodeKind::Unreachable | FlowNodeKind::Return | FlowNodeKind::Break => false,
        FlowNodeKind::Assignment(assign_ptr, assign_hint) => {
            let can_match = matches!(
                (assign_hint, var_ref_id),
                (AssignVarHint::Mixed, _)
                    | (AssignVarHint::NameOnly, VarRefId::VarRef(_))
                    | (AssignVarHint::NameOnly, VarRefId::GlobalName(_, _))
                    | (AssignVarHint::NameOnly, VarRefId::SelfRef(_))
                    | (AssignVarHint::IndexOnly, VarRefId::IndexRef(_, _))
            );

            if can_match {
                if let Some(assign_stat) = assign_ptr.to_node(root) {
                    let (vars, _) = assign_stat.get_var_and_expr_list();
                    for var in vars.iter() {
                        if let Some(ref_id) = get_var_expr_var_ref_id(db, cache, var.to_expr()) {
                            if ref_id == *var_ref_id {
                                // Any assignment to the variable kills the
                                // explicit default — including self-coalescing
                                // assignments like `x = x or "literal"`.
                                // After such an assignment, the inferred-default
                                // path takes over for downstream use sites.
                                return false;
                            }
                        }
                    }
                }
            }

            walk_antecedents_for_explicit_default(
                db, tree, cache, root, var_ref_id, flow_node, visited,
            )
        }
        _ => walk_antecedents_for_explicit_default(
            db, tree, cache, root, var_ref_id, flow_node, visited,
        ),
    }
}

/// Walk backward through antecedents of a flow node, requiring the explicit
/// default to reach on ALL live paths (conjunction).
///
/// Mirrors the realm-filtering approach from `merge_antecedent_types`:
/// wrong-realm antecedents are skipped on the first pass.  If filtering
/// removes ALL live antecedents, a second pass without realm checks
/// preserves conservative behaviour.
fn walk_antecedents_for_explicit_default(
    db: &DbIndex,
    tree: &FlowTree,
    cache: &mut LuaInferCache,
    root: &LuaChunk,
    var_ref_id: &VarRefId,
    flow_node: &FlowNode,
    visited: &mut HashSet<FlowId>,
) -> bool {
    match &flow_node.antecedent {
        Some(FlowAntecedent::Single(antecedent_id)) => explicit_default_reaches_inner(
            db,
            tree,
            cache,
            root,
            var_ref_id,
            *antecedent_id,
            visited,
        ),
        Some(FlowAntecedent::Multiple(idx)) => {
            if let Some(antecedents) = tree.get_multi_antecedents(*idx) {
                let target_realm = cache.query_realm().unwrap_or_else(|| {
                    db.get_gmod_infer_index()
                        .get_realm_at_offset(&cache.get_file_id(), var_ref_id.get_position())
                });

                let base_visited = visited.clone();
                let mut any_live = false;
                for &antecedent_id in antecedents {
                    let Some(ref ante_node) = tree.get_flow_node(antecedent_id) else {
                        continue;
                    };
                    if ante_node.kind.is_unreachable() || ante_node.kind.is_change_flow() {
                        continue;
                    }

                    let ante_realm = get_flow_node_realm(db, cache.get_file_id(), ante_node);
                    if !realms_can_reach(target_realm, ante_realm) {
                        continue;
                    }

                    any_live = true;
                    let mut path_visited = base_visited.clone();
                    if !explicit_default_reaches_inner(
                        db,
                        tree,
                        cache,
                        root,
                        var_ref_id,
                        antecedent_id,
                        &mut path_visited,
                    ) {
                        return false;
                    }
                    visited.extend(path_visited);
                }

                if any_live {
                    return true;
                }

                let mut any_live = false;
                for &antecedent_id in antecedents {
                    let Some(ref ante_node) = tree.get_flow_node(antecedent_id) else {
                        continue;
                    };
                    if ante_node.kind.is_unreachable() || ante_node.kind.is_change_flow() {
                        continue;
                    }
                    any_live = true;
                    let mut path_visited = base_visited.clone();
                    if !explicit_default_reaches_inner(
                        db,
                        tree,
                        cache,
                        root,
                        var_ref_id,
                        antecedent_id,
                        &mut path_visited,
                    ) {
                        return false;
                    }
                    visited.extend(path_visited);
                }
                any_live
            } else {
                false
            }
        }
        None => false,
    }
}

/// Check whether an inferred string default (from `x = x or "literal"`) is
/// still live at a given use site by walking the flow graph backward.
///
/// Returns `true` only when the self-coalescing assignment at
/// `default_source_range` is the **last** assignment to `decl_id` that
/// dominates the use — any later write to the same variable kills it.
pub fn inferred_string_default_reaches_flow(
    db: &DbIndex,
    tree: &FlowTree,
    cache: &mut LuaInferCache,
    root: &LuaChunk,
    decl_id: LuaDeclId,
    use_flow_id: FlowId,
    default_source_range: rowan::TextRange,
) -> bool {
    let var_ref_id = VarRefId::VarRef(decl_id);
    let mut visited = HashSet::default();
    inferred_string_default_reaches_inner(
        db,
        tree,
        cache,
        root,
        &var_ref_id,
        use_flow_id,
        default_source_range,
        &mut visited,
    )
}

fn inferred_string_default_reaches_inner(
    db: &DbIndex,
    tree: &FlowTree,
    cache: &mut LuaInferCache,
    root: &LuaChunk,
    var_ref_id: &VarRefId,
    flow_id: FlowId,
    default_source_range: rowan::TextRange,
    visited: &mut HashSet<FlowId>,
) -> bool {
    if !visited.insert(flow_id) {
        return false;
    }

    let Some(ref flow_node) = tree.get_flow_node(flow_id) else {
        return false;
    };

    match &flow_node.kind {
        FlowNodeKind::Start => false,
        FlowNodeKind::Unreachable | FlowNodeKind::Return | FlowNodeKind::Break => false,
        FlowNodeKind::DeclPosition(_) => walk_antecedents_for_default(
            db,
            tree,
            cache,
            root,
            var_ref_id,
            flow_node,
            default_source_range,
            visited,
        ),
        FlowNodeKind::Assignment(assign_ptr, assign_hint) => {
            let can_match = matches!(
                (assign_hint, var_ref_id),
                (AssignVarHint::Mixed, _)
                    | (AssignVarHint::NameOnly, VarRefId::VarRef(_))
                    | (AssignVarHint::NameOnly, VarRefId::GlobalName(_, _))
                    | (AssignVarHint::NameOnly, VarRefId::SelfRef(_))
                    | (AssignVarHint::IndexOnly, VarRefId::IndexRef(_, _))
            );

            if can_match {
                if let Some(assign_stat) = assign_ptr.to_node(root) {
                    let (vars, _exprs) = assign_stat.get_var_and_expr_list();
                    for var in vars {
                        if let Some(ref_id) = get_var_expr_var_ref_id(db, cache, var.to_expr()) {
                            if ref_id == *var_ref_id {
                                let assign_range = assign_stat.get_range();
                                // Same range → matching assignment (default proven).
                                // Different range → later write kills the default.
                                return assign_range == default_source_range;
                            }
                        }
                    }
                }
            }

            walk_antecedents_for_default(
                db,
                tree,
                cache,
                root,
                var_ref_id,
                flow_node,
                default_source_range,
                visited,
            )
        }
        _ => walk_antecedents_for_default(
            db,
            tree,
            cache,
            root,
            var_ref_id,
            flow_node,
            default_source_range,
            visited,
        ),
    }
}

/// Walk backward through antecedents of a flow node, requiring the default
/// to reach on ALL live paths (conjunction).
///
/// Mirrors the realm-filtering approach from `merge_antecedent_types`:
/// wrong-realm antecedents are skipped on the first pass.  If filtering
/// removes ALL live antecedents, a second pass without realm checks
/// preserves conservative behaviour.
fn walk_antecedents_for_default(
    db: &DbIndex,
    tree: &FlowTree,
    cache: &mut LuaInferCache,
    root: &LuaChunk,
    var_ref_id: &VarRefId,
    flow_node: &FlowNode,
    default_source_range: rowan::TextRange,
    visited: &mut HashSet<FlowId>,
) -> bool {
    match &flow_node.antecedent {
        Some(FlowAntecedent::Single(antecedent_id)) => inferred_string_default_reaches_inner(
            db,
            tree,
            cache,
            root,
            var_ref_id,
            *antecedent_id,
            default_source_range,
            visited,
        ),
        Some(FlowAntecedent::Multiple(idx)) => {
            if let Some(antecedents) = tree.get_multi_antecedents(*idx) {
                let target_realm = cache.query_realm().unwrap_or_else(|| {
                    db.get_gmod_infer_index()
                        .get_realm_at_offset(&cache.get_file_id(), var_ref_id.get_position())
                });

                let base_visited = visited.clone();
                let mut any_live = false;
                for &antecedent_id in antecedents {
                    let Some(ref ante_node) = tree.get_flow_node(antecedent_id) else {
                        continue;
                    };
                    if ante_node.kind.is_unreachable() || ante_node.kind.is_change_flow() {
                        continue;
                    }

                    let ante_realm = get_flow_node_realm(db, cache.get_file_id(), ante_node);
                    if !realms_can_reach(target_realm, ante_realm) {
                        continue;
                    }

                    any_live = true;
                    let mut path_visited = base_visited.clone();
                    if !inferred_string_default_reaches_inner(
                        db,
                        tree,
                        cache,
                        root,
                        var_ref_id,
                        antecedent_id,
                        default_source_range,
                        &mut path_visited,
                    ) {
                        return false;
                    }
                    visited.extend(path_visited);
                }

                if any_live {
                    return true;
                }

                let mut any_live = false;
                for &antecedent_id in antecedents {
                    let Some(ref ante_node) = tree.get_flow_node(antecedent_id) else {
                        continue;
                    };
                    if ante_node.kind.is_unreachable() || ante_node.kind.is_change_flow() {
                        continue;
                    }
                    any_live = true;
                    let mut path_visited = base_visited.clone();
                    if !inferred_string_default_reaches_inner(
                        db,
                        tree,
                        cache,
                        root,
                        var_ref_id,
                        antecedent_id,
                        default_source_range,
                        &mut path_visited,
                    ) {
                        return false;
                    }
                    visited.extend(path_visited);
                }
                any_live
            } else {
                false
            }
        }
        None => {
            // No antecedents — reached the implicit start without ever
            // encountering the recorded assignment.  The default was NOT
            // proven on this path.
            false
        }
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;

    use glua_parser::{LuaNameExpr, LuaParser, ParserConfig};
    use internment::ArcIntern;
    use rowan::TextSize;
    use smol_str::SmolStr;

    use super::*;
    use crate::{AssignmentFlowInfo, FileNarrowingCapability};

    #[test]
    fn normal_recursive_antecedent_lookup_preserves_counterfactual_origin() {
        let file_id = FileId::new(1);
        let parser = LuaParser::parse("", ParserConfig::default());
        let root = parser.get_chunk_node();
        let db = DbIndex::new();
        let flow_tree = FlowTree::new(
            HashMap::default(),
            vec![
                FlowNode {
                    kind: FlowNodeKind::Start,
                    antecedent: None,
                },
                FlowNode {
                    kind: FlowNodeKind::Start,
                    antecedent: None,
                },
                FlowNode {
                    kind: FlowNodeKind::BranchLabel,
                    antecedent: Some(FlowAntecedent::Multiple(0)),
                },
            ],
            vec![vec![FlowId(0), FlowId(1)]],
            HashMap::default(),
            HashMap::default(),
            HashMap::default(),
            vec![AssignmentFlowInfo::default(); 3],
            FileNarrowingCapability::default(),
        );
        let var_ref_id =
            VarRefId::GlobalName(ArcIntern::from(SmolStr::new("value")), TextSize::new(0));
        let query_realm = GmodRealm::Shared;
        let mut cache = LuaInferCache::new(file_id, Default::default());
        cache.set_query_realm(Some(query_realm));

        for antecedent in [FlowId(0), FlowId(1)] {
            cache.set_flow_cache_with_origin(
                &var_ref_id,
                antecedent,
                query_realm,
                FlowOrigin::Real,
                CacheEntry::Cache(Arc::new(LuaType::String)),
            );
            cache.set_flow_cache_with_origin(
                &var_ref_id,
                antecedent,
                query_realm,
                FlowOrigin::NilCounterfactual,
                CacheEntry::Cache(Arc::new(LuaType::Number)),
            );
        }

        let counterfactual_result = get_type_at_flow_with_origin(
            &db,
            &flow_tree,
            &mut cache,
            &root,
            &var_ref_id,
            FlowId(2),
            FlowOrigin::NilCounterfactual,
        )
        .expect("counterfactual branch flow should resolve");
        let real_result = get_type_at_flow_with_origin(
            &db,
            &flow_tree,
            &mut cache,
            &root,
            &var_ref_id,
            FlowId(2),
            FlowOrigin::Real,
        )
        .expect("real branch flow should resolve");

        assert_eq!(
            (counterfactual_result, real_result),
            (LuaType::Number, LuaType::String)
        );
        assert!(matches!(
            cache.get_flow_cache_with_origin(
                &var_ref_id,
                FlowId(2),
                query_realm,
                FlowOrigin::NilCounterfactual,
            ),
            Some(CacheEntry::Cache(narrow_type)) if **narrow_type == LuaType::Number
        ));
        assert!(matches!(
            cache
                .get_flow_cache_with_origin(&var_ref_id, FlowId(2), query_realm, FlowOrigin::Real,),
            Some(CacheEntry::Cache(narrow_type)) if **narrow_type == LuaType::String
        ));
    }

    #[test]
    fn condition_recursive_antecedent_lookup_preserves_counterfactual_origin() {
        let file_id = FileId::new(2);
        let parser = LuaParser::parse("value", ParserConfig::default());
        let root = parser.get_chunk_node();
        let condition = root
            .clone()
            .descendants::<LuaNameExpr>()
            .next()
            .map(LuaExpr::NameExpr)
            .expect("condition name expression");
        let db = DbIndex::new();
        let flow_tree = FlowTree::new(
            HashMap::default(),
            vec![
                FlowNode {
                    kind: FlowNodeKind::Start,
                    antecedent: None,
                },
                FlowNode {
                    kind: FlowNodeKind::TrueCondition(condition.to_ptr()),
                    antecedent: Some(FlowAntecedent::Single(FlowId(0))),
                },
            ],
            Vec::new(),
            HashMap::default(),
            HashMap::default(),
            HashMap::default(),
            vec![AssignmentFlowInfo::default(); 2],
            FileNarrowingCapability::default(),
        );
        let var_ref_id =
            VarRefId::GlobalName(ArcIntern::from(SmolStr::new("value")), TextSize::new(0));
        let query_realm = GmodRealm::Shared;
        let mut cache = LuaInferCache::new(file_id, Default::default());
        cache.set_query_realm(Some(query_realm));
        cache.set_flow_cache_with_origin(
            &var_ref_id,
            FlowId(0),
            query_realm,
            FlowOrigin::Real,
            CacheEntry::Cache(Arc::new(LuaType::String)),
        );
        cache.set_flow_cache_with_origin(
            &var_ref_id,
            FlowId(0),
            query_realm,
            FlowOrigin::NilCounterfactual,
            CacheEntry::Cache(Arc::new(LuaType::Number)),
        );

        let counterfactual_result = get_type_at_flow_with_origin(
            &db,
            &flow_tree,
            &mut cache,
            &root,
            &var_ref_id,
            FlowId(1),
            FlowOrigin::NilCounterfactual,
        )
        .expect("counterfactual condition flow should resolve");
        let real_result = get_type_at_flow_with_origin(
            &db,
            &flow_tree,
            &mut cache,
            &root,
            &var_ref_id,
            FlowId(1),
            FlowOrigin::Real,
        )
        .expect("real condition flow should resolve");

        assert_eq!(
            (counterfactual_result, real_result),
            (LuaType::Number, LuaType::String)
        );
        assert!(matches!(
            cache.get_flow_cache_with_origin(
                &var_ref_id,
                FlowId(1),
                query_realm,
                FlowOrigin::NilCounterfactual,
            ),
            Some(CacheEntry::Cache(narrow_type)) if **narrow_type == LuaType::Number
        ));
        assert!(matches!(
            cache
                .get_flow_cache_with_origin(&var_ref_id, FlowId(1), query_realm, FlowOrigin::Real,),
            Some(CacheEntry::Cache(narrow_type)) if **narrow_type == LuaType::String
        ));
    }

    /// A closure-baseline query for another variable, started by an inference
    /// inside a walk, answers as it does on its own: the walk's memo holds
    /// answers to its own variable only.
    #[test]
    fn a_baseline_query_inside_another_walk_answers_as_on_its_own() {
        let mut ws = crate::VirtualWorkspace::new();
        let file_id = ws.def(
            r#"
            ---@class Entity
            local Entity = {}

            ---@return boolean
            ---@return_cast self Entity
            ---@[self_guard("gmod.entity")]
            function Entity:IsValid() end

            ---@return Entity
            function GetTarget() end

            local target = {}

            local function Use(entity)
                return { first = entity, second = entity }
            end

            local function OnPaint()
                if target.locked then
                    if not target.entity:IsValid() then return end
                else
                    local entity = GetTarget()
                    if not entity:IsValid() then return end
                    target.entity = entity
                end
                return Use(target.entity)
            end
            "#,
        );
        let db = ws.analysis.compilation.get_db();
        let arg = db
            .get_vfs()
            .get_syntax_tree(&file_id)
            .expect("syntax tree")
            .get_chunk_node()
            .descendants::<glua_parser::LuaCallExpr>()
            .filter_map(|call| call.get_args_list()?.get_args().next())
            .last()
            .expect("the call argument");
        let infer_at_depth = |depth: u32| {
            let mut cache = LuaInferCache::new(file_id, Default::default());
            cache.baseline_flow_depth = depth;
            crate::semantic::infer_expr(db, &mut cache, arg.clone())
        };

        assert_eq!(infer_at_depth(1), infer_at_depth(0));
    }

    /// A walk passes the statements that leave its variable alone without
    /// evaluating each, and a later read near an earlier one stops at its memo.
    #[test]
    fn a_walk_does_not_evaluate_the_statements_that_leave_its_variable_alone() {
        const STATEMENTS: u64 = 3 * 300;
        let mut body = String::from(
            "local function Touch(x) end\nlocal state = {}\nlocal other = 0\nlocal value = 1\nvalue = \"text\"\n",
        );
        for i in 0..STATEMENTS / 3 {
            body.push_str(&format!("other = {i}\nstate.count = {i}\nTouch(other)\n"));
        }
        body.push_str("local first = value\nother = 0\nlocal second = value\n");
        let mut ws = crate::VirtualWorkspace::new();
        let file_id = ws.def(&body);
        let db = ws.analysis.compilation.get_db();
        let reads = db
            .get_vfs()
            .get_syntax_tree(&file_id)
            .expect("syntax tree")
            .get_chunk_node()
            .descendants::<LuaNameExpr>()
            .filter(|name| name.get_name_text().as_deref() == Some("value"))
            .map(LuaExpr::NameExpr)
            .collect::<Vec<_>>();
        let [_, first, second] = &reads[..] else {
            panic!("one write and two reads of the variable");
        };
        let mut cache = LuaInferCache::new(file_id, Default::default());
        let mut evaluated = |expr: &LuaExpr| {
            FLOW_NODES_EVALUATED.with(|nodes| nodes.set(0));
            let typ = crate::semantic::infer_expr(db, &mut cache, expr.clone());
            assert!(matches!(typ, Ok(LuaType::StringConst(_))), "{typ:?}");
            FLOW_NODES_EVALUATED.with(|nodes| nodes.get())
        };

        let far = evaluated(first);
        let near = evaluated(second);

        assert!(far > 0 && far < STATEMENTS / 8, "evaluated {far} nodes");
        assert!(near <= 2, "evaluated {near} nodes after the first read");
    }

    /// C3-remnant guard: the `ClosureEntry` arm must route through
    /// `get_type_at_flow_in_mode` so the top-level baseline walk holds
    /// `baseline_flow_depth` and its memo survives the nested merges below.
    /// Counted, not timed: per-path re-derivation is exponential in the branch
    /// count while memoised is linear.
    #[test]
    fn closure_entry_baseline_memo_survives_nested_merges() {
        fn walks_and_result_for_merges(count: usize) -> (u64, String) {
            let mut body = String::from("local value = 1\n");
            for i in 0..count {
                body.push_str(&format!(
                    "if cond{i} then value = {i} else value = {} end\n",
                    i + 100
                ));
            }
            body.push_str("local read = function() return value end\nresult = value\n");

            crate::semantic::BASELINE_FLOW_WALKS.with(|walks| walks.set(0));
            let mut ws = crate::VirtualWorkspace::new();
            ws.def(&body);
            let walks = crate::semantic::BASELINE_FLOW_WALKS.with(|walks| walks.get());
            let result_type = ws.expr_ty("result");
            (walks, ws.humanize_type(result_type))
        }

        let (small_walks, small_ty) = walks_and_result_for_merges(6);
        let (large_walks, large_ty) = walks_and_result_for_merges(12);

        assert!(
            small_walks > 0,
            "no closure-baseline walk ran; the guard is vacuous"
        );
        assert_eq!(
            small_ty, large_ty,
            "baseline memo changed narrowing: 6 merges gave `{small_ty}`, 12 gave `{large_ty}`"
        );
        assert!(
            !small_ty.contains("unknown"),
            "closure-baseline narrowing erased to `{small_ty}`"
        );
        // Routing through the modal entry holds the memo across the nested
        // merges of one baseline walk (6 merges: 31 walks, 12 merges: 61).
        // Bypassing it clears the memo after each nested merge (55/115).
        // Counts are deterministic, so the bound sits between the two with
        // headroom for unrelated drift rather than at the exponential edge.
        assert!(
            small_walks <= 45,
            "closure-baseline walks for 6 merges grew to {small_walks} (expected <= 45); \
             the memo is cleared by nested merges"
        );
        assert!(
            large_walks <= 90,
            "closure-baseline walks for 12 merges grew to {large_walks} (expected <= 90); \
             the memo is cleared by nested merges"
        );
        assert!(
            large_walks <= small_walks * 4,
            "closure-baseline walks grew from {small_walks} to {large_walks} when the branch \
             count doubled; merge points are being re-derived once per path"
        );
    }
}
