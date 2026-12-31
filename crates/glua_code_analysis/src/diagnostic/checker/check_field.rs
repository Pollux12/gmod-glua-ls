use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use std::time::Duration;

use glua_parser::{
    LuaAssignStat, LuaAst, LuaAstNode, LuaAstToken, LuaBinaryExpr, LuaCallExpr,
    LuaElseIfClauseStat, LuaExpr, LuaForRangeStat, LuaForStat, LuaFuncStat, LuaIfStat,
    LuaIndexExpr, LuaIndexKey, LuaLiteralToken, LuaLocalStat, LuaNameExpr, LuaRepeatStat, LuaStat,
    LuaSyntaxKind, LuaSyntaxNode, LuaTokenKind, LuaUnaryExpr, LuaVarExpr, LuaWhileStat,
    NumberResult, PathTrait, UnaryOperator,
};
use smol_str::SmolStr;

use crate::{
    AssignVarHint, DbIndex, DiagnosticCode, FileId, FlowAntecedent, FlowNodeKind, GlobalId,
    InferFailReason, LuaAliasCallKind, LuaAliasCallType, LuaInferenceConfidence, LuaMemberKey,
    LuaMemberOwner, LuaType, LuaTypeDeclId, SemanticModel, check_type_compact,
    enum_variable_is_param, get_keyof_members, get_real_type,
    semantic::{
        AccessKeyMatcher, infer_owner_raw_member_type_with_realm, infer_param_is_weak,
        is_doc_tag_table_const, resolve_decl_backed_global_path_member_type,
    },
};

use super::{
    AssignmentPrefixEvents, Checker, DiagnosticContext, humanize_lint_type,
    is_initialized_assignment_access, is_initialized_assignment_prefix,
};

pub struct CheckFieldChecker;

impl Checker for CheckFieldChecker {
    const CODES: &[DiagnosticCode] = &[
        DiagnosticCode::InjectField,
        DiagnosticCode::UndefinedField,
        DiagnosticCode::UndefinedMethod,
        DiagnosticCode::InferUnguardedChild,
        DiagnosticCode::InferUnknown,
    ];
    const BY_PART: bool = true;

    fn check(context: &mut DiagnosticContext, semantic_model: &SemanticModel) {
        let root = semantic_model.get_root().clone();
        let assignment_prefixes = context.get_assignment_prefix_events(&root);
        let Some(buckets) = context.file_buckets() else {
            return;
        };
        let initialized_assignment_accesses =
            if has_reusable_table_literal_assignment(&assignment_prefixes) {
                collect_initialized_assignment_accesses(&buckets.assign_stats, &assignment_prefixes)
            } else {
                HashSet::default()
            };
        let mut state = CheckFieldState::default();
        let profile_enabled = log::log_enabled!(log::Level::Info);
        let mut profile = profile_enabled.then(CheckFieldProfile::default);
        let mut nodes = context.by_part(semantic_model, &buckets.all_nodes);
        while let Some(node) = nodes.next() {
            if context.is_cancelled() {
                return;
            }
            if nodes.entered_part() {
                state = CheckFieldState::default();
            }
            if let Some(profile) = profile.as_mut() {
                profile.nodes_scanned += 1;
            }
            match node {
                LuaAst::LuaAssignStat(assign) => {
                    if let Some(profile) = profile.as_mut() {
                        profile.assignment_nodes += 1;
                    }
                    let (vars, _) = assign.get_var_and_expr_list();
                    for var in vars.iter() {
                        if let LuaVarExpr::IndexExpr(index_expr) = var {
                            if is_initialized_assignment_prefix(
                                index_expr,
                                &assign,
                                &assignment_prefixes,
                            ) {
                                continue;
                            }
                            check_index_expr(
                                context,
                                semantic_model,
                                index_expr,
                                Access::Inject,
                                &mut state,
                                profile.as_mut(),
                            );
                        }
                    }
                }
                LuaAst::LuaFuncStat(func_stat) => {
                    if let Some(profile) = profile.as_mut() {
                        profile.func_name_nodes += 1;
                    }
                    if let Some(LuaVarExpr::IndexExpr(index_expr)) = func_stat.get_func_name() {
                        check_index_expr(
                            context,
                            semantic_model,
                            &index_expr,
                            Access::Inject,
                            &mut state,
                            profile.as_mut(),
                        );
                    }
                }
                LuaAst::LuaIndexExpr(index_expr) => {
                    if let Some(profile) = profile.as_mut() {
                        profile.index_expr_nodes += 1;
                    }
                    if is_written(&index_expr) {
                        if let Some(profile) = profile.as_mut() {
                            profile.prechecked_index_skips += 1;
                        }
                        continue;
                    }
                    if initialized_assignment_accesses.contains(index_expr.syntax()) {
                        if let Some(profile) = profile.as_mut() {
                            profile.prechecked_index_skips += 1;
                        }
                        continue;
                    }
                    check_index_expr(
                        context,
                        semantic_model,
                        &index_expr,
                        Access::Read,
                        &mut state,
                        profile.as_mut(),
                    );
                }
                _ => {}
            }
        }
        if let Some(profile) = profile {
            profile.log(semantic_model.get_file_id(), state.member_infer_cache.len());
        }
    }
}

/// Whether an assignment or a function statement writes `index_expr`, which is
/// checked with the statement.
fn is_written(index_expr: &LuaIndexExpr) -> bool {
    let Some(parent) = index_expr.syntax().parent() else {
        return false;
    };
    if let Some(assign) = LuaAssignStat::cast(parent.clone()) {
        let (vars, _) = assign.get_var_and_expr_list();
        return vars.iter().any(|var| var.syntax() == index_expr.syntax());
    }
    LuaFuncStat::cast(parent)
        .and_then(|func_stat| func_stat.get_func_name())
        .is_some_and(|name| name.syntax() == index_expr.syntax())
}

fn receiver_is_weak(semantic_model: &SemanticModel, index_expr: &LuaIndexExpr) -> bool {
    index_expr
        .get_prefix_expr()
        .is_some_and(|prefix| is_weak_receiver(semantic_model, &prefix))
}

fn is_weak_receiver(semantic_model: &SemanticModel, prefix_expr: &LuaExpr) -> bool {
    let decl = super::inference_trust::local_read_declaration(semantic_model, prefix_expr);
    let is_weak = match decl {
        Some(decl) if decl.is_param() => infer_param_is_weak(
            semantic_model.get_db(),
            &mut semantic_model.get_cache().borrow_mut(),
            decl,
        ),
        _ => {
            semantic_model
                .infer_expr_fact(prefix_expr.clone())
                .confidence()
                < LuaInferenceConfidence::Certain
        }
    };
    is_weak
        && decl.is_none_or(|decl| {
            super::inference_trust::param_read_rests_on_declaration(
                semantic_model,
                prefix_expr,
                decl,
            )
        })
}

fn has_reusable_table_literal_assignment(assignment_prefixes: &AssignmentPrefixEvents) -> bool {
    let table_literal_keys = assignment_prefixes
        .iter()
        .filter(|(_, events)| events.iter().any(|event| event.is_table_literal))
        .map(|((block_start, block_end, text), _)| (*block_start, *block_end, text.as_str()));

    for (table_block_start, table_block_end, table_text) in table_literal_keys {
        for (block_start, block_end, text) in assignment_prefixes.keys() {
            if *block_start != table_block_start || *block_end != table_block_end {
                continue;
            }
            let Some(rest) = text.strip_prefix(table_text) else {
                continue;
            };
            if rest.starts_with('.') || rest.starts_with('[') {
                return true;
            }
        }
    }

    false
}

fn collect_initialized_assignment_accesses(
    assign_stats: &[LuaAssignStat],
    assignment_prefixes: &AssignmentPrefixEvents,
) -> HashSet<LuaSyntaxNode> {
    let mut initialized_accesses = HashSet::default();
    for assign in assign_stats {
        let (vars, _) = assign.get_var_and_expr_list();
        for var in vars {
            let LuaVarExpr::IndexExpr(index_expr) = var else {
                continue;
            };
            for node in index_expr.syntax().descendants() {
                let Some(descendant_index_expr) = LuaIndexExpr::cast(node) else {
                    continue;
                };
                if is_initialized_assignment_access(&descendant_index_expr, assignment_prefixes) {
                    initialized_accesses.insert(descendant_index_expr.syntax().clone());
                }
            }
        }
    }

    initialized_accesses
}

#[derive(Default)]
struct CheckFieldState {
    member_infer_cache: HashMap<(LuaType, LuaMemberKey, bool), bool>,
    subtypes_with_member: crate::compilation::analyzer::SubtypesWithMember,
    unguarded_child_sources: Option<HashSet<crate::InFiled<glua_parser::LuaSyntaxId>>>,
}

#[derive(Default)]
struct CheckFieldProfile {
    nodes_scanned: usize,
    assignment_nodes: usize,
    func_name_nodes: usize,
    index_expr_nodes: usize,
    prechecked_index_skips: usize,
    index_expr_checked: usize,
    invalid_prefix_skips: usize,
    valid_member_hits: usize,
    dynamic_field_skips: usize,
    diagnostics_emitted: usize,
    prefix_infer_time: Duration,
    valid_member_time: Duration,
}

impl CheckFieldProfile {
    fn log(&self, file_id: crate::FileId, member_cache_entries: usize) {
        log::info!(
            "check field profile: file={:?} nodes={} assignments={} func_names={} index_nodes={} prechecked_skips={} checked={} invalid_prefix_skips={} valid_member_hits={} dynamic_skips={} diagnostics={} prefix_infer_time={:?} valid_member_time={:?} member_cache_entries={}",
            file_id,
            self.nodes_scanned,
            self.assignment_nodes,
            self.func_name_nodes,
            self.index_expr_nodes,
            self.prechecked_index_skips,
            self.index_expr_checked,
            self.invalid_prefix_skips,
            self.valid_member_hits,
            self.dynamic_field_skips,
            self.diagnostics_emitted,
            self.prefix_infer_time,
            self.valid_member_time,
            member_cache_entries,
        );
    }
}

/// How an index expression uses the member it names.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Access {
    /// Assigned or defined: a missing member is injected.
    Inject,
    /// Read: a colon call on a receiver whose type is certain reads as a
    /// method, anything else as a field.
    Read,
}

fn has_reaching_inferred_tuple_slot_write(
    model: &SemanticModel,
    prefix: &LuaType,
    index: &LuaIndexExpr,
    key: &LuaIndexKey,
) -> Option<()> {
    let LuaIndexKey::Integer(key) = key else {
        return None;
    };
    let NumberResult::Int(slot) = key.get_number_value() else {
        return None;
    };
    let offset = usize::try_from(slot.checked_sub(1)?).ok()?;
    let tuple = match prefix {
        LuaType::Tuple(tuple) => tuple,
        LuaType::Union(union) => match union.nullable_inner()? {
            LuaType::Tuple(tuple) => tuple,
            _ => return None,
        },
        _ => return None,
    };
    if !tuple.is_infer_resolve() || tuple.get_type(offset).is_some() {
        return None;
    }

    let LuaExpr::NameExpr(name) = index.get_prefix_expr()? else {
        return None;
    };
    let file = model.get_file_id();
    let db = model.get_db();
    let refs = db.get_reference_index().get_local_reference(&file)?;
    let decl = refs.get_decl_id(&name.get_range())?;
    if refs
        .get_decl_references(&decl)?
        .is_written_after_declaration(decl.position)
    {
        return None;
    }
    let root = model.get_root();
    let flow = db.get_flow_index().get_flow_tree(&file)?;
    let mut pending = vec![(flow.get_flow_id(index.get_syntax_id())?, false)];
    let mut seen = HashSet::default();
    while let Some((current, mut wrote)) = pending.pop() {
        if !seen.insert((current, wrote)) {
            continue;
        }
        // This diagnostic fallback is only for small, local flows. Ordinary
        // inference and exact declared tuples are unaffected.
        if seen.len() > 64 {
            return None;
        }
        let node = flow.get_flow_node(current)?;
        match &node.kind {
            FlowNodeKind::Start | FlowNodeKind::ClosureEntry(_) => {
                if wrote {
                    return Some(());
                }
                continue;
            }
            FlowNodeKind::DeclPosition(position) if *position == decl.position => {
                if wrote {
                    return Some(());
                }
                continue;
            }
            FlowNodeKind::Unreachable | FlowNodeKind::Return | FlowNodeKind::Break => continue,
            FlowNodeKind::TrueCondition(ptr) | FlowNodeKind::FalseCondition(ptr) => {
                let condition = ptr.to_node(root)?;
                if let LuaExpr::LiteralExpr(literal) = condition {
                    let truth = match literal.get_literal()? {
                        LuaLiteralToken::Nil(_) => Some(false),
                        LuaLiteralToken::Bool(token) => Some(token.is_true()),
                        LuaLiteralToken::Number(_) | LuaLiteralToken::String(_) => Some(true),
                        _ => None,
                    };
                    if truth.is_some_and(|truth| {
                        truth != matches!(&node.kind, FlowNodeKind::TrueCondition(_))
                    }) {
                        continue;
                    }
                }
            }
            FlowNodeKind::Assignment(ptr, hint) if !wrote && *hint != AssignVarHint::NameOnly => {
                let assign = ptr.to_node(root)?;
                if assign
                    .get_assign_op()
                    .is_some_and(|op| op.get_token_kind() == LuaTokenKind::TkAssign)
                {
                    let (vars, values) = assign.get_var_and_expr_list();
                    let matching = vars.iter().position(|var| {
                        let LuaVarExpr::IndexExpr(target) = var else {
                            return false;
                        };
                        target.get_position() < index.get_position()
                            && matches!(target.get_index_key(), Some(LuaIndexKey::Integer(token)) if matches!(token.get_number_value(), NumberResult::Int(value) if value == slot))
                            && matches!(target.get_prefix_expr(), Some(LuaExpr::NameExpr(receiver)) if refs.get_decl_id(&receiver.get_range()) == Some(decl))
                    });
                    if matching.is_some() {
                        let ([_], [value]) = (vars.as_slice(), values.as_slice()) else {
                            continue;
                        };
                        if matches!(value, LuaExpr::LiteralExpr(literal) if matches!(literal.get_literal(), Some(LuaLiteralToken::Nil(_))))
                            || model
                                .infer_expr(value.clone())
                                .is_ok_and(|typ| typ.is_nil())
                        {
                            continue;
                        }
                        wrote = true;
                    }
                }
            }
            _ => {}
        }
        match node.antecedent {
            Some(FlowAntecedent::Single(previous)) => pending.push((previous, wrote)),
            Some(FlowAntecedent::Multiple(i)) => {
                pending.extend(flow.get_multi_antecedents(i)?.iter().map(|id| (*id, wrote)));
            }
            None => {}
        }
    }
    None
}

fn check_index_expr(
    context: &mut DiagnosticContext,
    semantic_model: &SemanticModel,
    index_expr: &LuaIndexExpr,
    access: Access,
    state: &mut CheckFieldState,
    mut profile: Option<&mut CheckFieldProfile>,
) -> Option<()> {
    if context.is_cancelled() {
        return Some(());
    }

    let db = context.db;
    if let Some(profile) = profile.as_mut() {
        profile.index_expr_checked += 1;
    }
    let prefix_infer_start = profile.is_some().then(std::time::Instant::now);
    let prefix_typ = semantic_model
        .infer_expr(index_expr.get_prefix_expr()?)
        .unwrap_or(LuaType::Unknown);
    if let (Some(profile), Some(prefix_infer_start)) = (profile.as_mut(), prefix_infer_start) {
        profile.prefix_infer_time += prefix_infer_start.elapsed();
    }

    if is_invalid_prefix_type(&prefix_typ) {
        if let Some(profile) = profile.as_mut() {
            profile.invalid_prefix_skips += 1;
        }
        return Some(());
    }

    let index_key = index_expr.get_index_key()?;

    // A member valid as a method is valid as a field too, so a colon read
    // asks how sure its receiver is only when it is missing as a method.
    let colon = access == Access::Read && is_colon_method_call(index_expr);
    let first_code = match access {
        Access::Inject => DiagnosticCode::InjectField,
        Access::Read if colon => DiagnosticCode::UndefinedMethod,
        Access::Read => DiagnosticCode::UndefinedField,
    };
    let valid_member_start = profile.is_some().then(std::time::Instant::now);
    let mut valid_member = is_valid_member_with_state(
        context,
        semantic_model,
        &prefix_typ,
        index_expr,
        &index_key,
        first_code,
        state,
    )
    .is_some();
    let mut weak_receiver = None;
    if !valid_member && colon {
        let weak = receiver_is_weak(semantic_model, index_expr);
        weak_receiver = Some(weak);
        valid_member = weak
            && is_valid_member_with_state(
                context,
                semantic_model,
                &prefix_typ,
                index_expr,
                &index_key,
                DiagnosticCode::UndefinedField,
                state,
            )
            .is_some();
    }
    if let (Some(profile), Some(valid_member_start)) = (profile.as_mut(), valid_member_start) {
        profile.valid_member_time += valid_member_start.elapsed();
    }
    if valid_member {
        if let Some(profile) = profile.as_mut() {
            profile.valid_member_hits += 1;
        }
        // TableOf types allow dot-access to all members but flag colon method calls.
        // GetTable() returns a plain table with fields; colon calls pass the wrong self.
        if is_tableof_colon_access(&prefix_typ, index_expr) {
            context.add_diagnostic(
                DiagnosticCode::UndefinedMethod,
                index_key.get_range()?,
                format!(
                    "Cannot call methods via `:` on a table returned by GetTable(). Use dot-access `.{field}` instead. ",
                    field = index_key.get_path_part(),
                )
                .to_string(),
                None,
            );
        }
        return Some(());
    }

    let code = match access {
        Access::Inject => DiagnosticCode::InjectField,
        Access::Read if weak_receiver == Some(false) => DiagnosticCode::UndefinedMethod,
        Access::Read => DiagnosticCode::UndefinedField,
    };
    // Inferred positional literals describe their initial slots, not a sealed
    // tuple contract. A preceding same-local write may add a slot; that slot
    // can still be nil on other paths, which is checked independently.
    if code == DiagnosticCode::UndefinedField
        && has_reaching_inferred_tuple_slot_write(
            semantic_model,
            &prefix_typ,
            index_expr,
            &index_key,
        )
        .is_some()
    {
        return Some(());
    }
    let field_name = SmolStr::new(index_key.get_path_part());

    if code == DiagnosticCode::UndefinedField
        && db
            .get_dynamic_field_index()
            .has_unattributed_field(&field_name)
        && is_shapeless_table(db, &prefix_typ)
    {
        return Some(());
    }

    if is_dynamic_field(
        db,
        semantic_model.get_emmyrc(),
        semantic_model.get_file_id(),
        &prefix_typ,
        &field_name,
    ) {
        if let Some(profile) = profile.as_mut() {
            profile.dynamic_field_skips += 1;
        }
        return Some(());
    }

    if matches!(
        code,
        DiagnosticCode::UndefinedField | DiagnosticCode::UndefinedMethod
    ) && has_unresolved_metatable_index(
        context,
        semantic_model,
        &prefix_typ,
        Some(index_expr.get_position()),
    ) {
        return Some(());
    }

    if matches!(
        code,
        DiagnosticCode::UndefinedField | DiagnosticCode::UndefinedMethod
    ) && !is_enum_type(db, &prefix_typ)
        && (is_nil_guarded_in_scope(index_expr, || {
            weak_receiver.unwrap_or_else(|| receiver_is_weak(semantic_model, index_expr))
        }) || (allows_nil_safe_expr_undefined_field_suppression(
            semantic_model,
            &prefix_typ,
            &index_key,
        ) && crate::compilation::analyzer::is_member_path_presence_guarded(
            db,
            &mut semantic_model.get_cache().borrow_mut(),
            index_expr,
        )))
    {
        return Some(());
    }

    // Bracket access with non-literal expression keys (e.g., `tbl[entity]`) is a dynamic
    // table access pattern that cannot be statically validated. Suppress undefined-field
    // unless the prefix is an enum or a typed table (where key validation is meaningful).
    if matches!(code, DiagnosticCode::UndefinedField) {
        if let LuaIndexKey::Expr(expr) = &index_key {
            let key_type = semantic_model.infer_expr(expr.clone()).ok();
            let is_literal_key = key_type.as_ref().is_some_and(|t| {
                t.is_string() || t.is_integer() || matches!(t, LuaType::StringConst(_))
            });
            if !is_literal_key {
                let has_strict_key_type = match &prefix_typ {
                    LuaType::Ref(id) | LuaType::Def(id) => db
                        .get_type_index()
                        .get_type_decl(id)
                        .is_some_and(|decl| decl.is_enum()),
                    LuaType::TableGeneric(_) => true,
                    _ => false,
                };
                if !has_strict_key_type {
                    return Some(());
                }
            }
        }
    }

    let guessed_receiver =
        matches!(
            code,
            DiagnosticCode::UndefinedField | DiagnosticCode::UndefinedMethod
        ) && super::inference_trust::is_guessed_declaration_read(semantic_model, index_expr);

    // A member the receiver's class lacks but its children define is a read
    // that needs a guard, as when inference meets it on a local.
    if matches!(
        code,
        DiagnosticCode::UndefinedField | DiagnosticCode::UndefinedMethod
    ) && let Some(children) =
        class_union_partial_arms(semantic_model, state, &prefix_typ, index_expr).or_else(|| {
            crate::compilation::analyzer::unguarded_child_candidates(
                db,
                &mut semantic_model.get_cache().borrow_mut(),
                &mut state.subtypes_with_member,
                context.get_file_id(),
                index_expr,
                &placeholder_constraint(db, &prefix_typ).unwrap_or_else(|| prefix_typ.clone()),
                &LuaMemberKey::name(field_name.clone()),
            )
            .map(|children| children.to_vec())
        })
    {
        let mut children = children
            .iter()
            .map(|child| {
                crate::humanize_type(db, &LuaType::Ref(child.clone()), crate::RenderLevel::Simple)
            })
            .collect::<Vec<_>>();
        if is_covered_by_inference_event(context, semantic_model, state, index_expr) {
            return Some(());
        }
        if guessed_receiver {
            children.sort();
            context.add_diagnostic(
                DiagnosticCode::InferUnknown,
                index_expr.get_range(),
                super::inference_trust::inferred_from_usage_message(&children.join("|")),
                None,
            );
            return Some(());
        }
        let found = crate::humanize_type(db, &prefix_typ, crate::RenderLevel::Simple);
        let severity = super::inference_trust::unguarded_child_severity(
            context,
            semantic_model,
            index_expr,
            &prefix_typ,
        );
        context.add_diagnostic_with_severity(
            DiagnosticCode::InferUnguardedChild,
            index_expr.get_range(),
            super::inference_trust::unguarded_children_message(
                Some(field_name.as_str()),
                &found,
                &children,
            ),
            severity,
            None,
        );
        return Some(());
    }

    if guessed_receiver {
        if !is_covered_by_inference_event(context, semantic_model, state, index_expr) {
            context.add_diagnostic(
                DiagnosticCode::InferUnknown,
                index_expr.get_range(),
                super::inference_trust::inferred_from_usage_message(&crate::humanize_type(
                    db,
                    &prefix_typ,
                    crate::RenderLevel::Simple,
                )),
                None,
            );
        }
        return Some(());
    }

    match code {
        DiagnosticCode::InjectField => {
            if let Some(profile) = profile.as_mut() {
                profile.diagnostics_emitted += 1;
            }
            context.add_diagnostic(
                DiagnosticCode::InjectField,
                index_key.get_range()?,
                format!(
                    "Fields cannot be injected into the reference of `{class}` for `{field}`. ",
                    class = humanize_lint_type(db, &prefix_typ),
                    field = field_name,
                )
                .to_string(),
                None,
            );
        }
        DiagnosticCode::UndefinedField => {
            if let Some(profile) = profile.as_mut() {
                profile.diagnostics_emitted += 1;
            }
            context.add_diagnostic(
                DiagnosticCode::UndefinedField,
                index_key.get_range()?,
                format!("Undefined field `{field}`. ", field = field_name,).to_string(),
                None,
            );
        }
        DiagnosticCode::UndefinedMethod => {
            if let Some(profile) = profile.as_mut() {
                profile.diagnostics_emitted += 1;
            }
            context.add_diagnostic(
                DiagnosticCode::UndefinedMethod,
                index_key.get_range()?,
                format!("Undefined method `{field}`. ", field = field_name),
                None,
            );
        }
        _ => {}
    }

    Some(())
}

/// Whether an unguarded-child inference event already reports the read at `index_expr`,
/// which is then where its advisory is emitted.
fn is_covered_by_inference_event(
    context: &DiagnosticContext,
    semantic_model: &SemanticModel,
    state: &mut CheckFieldState,
    index_expr: &LuaIndexExpr,
) -> bool {
    let file_id = context.get_file_id();
    state
        .unguarded_child_sources
        .get_or_insert_with(|| {
            super::inference_trust::unguarded_child_event_sources(semantic_model, file_id)
        })
        .contains(&crate::InFiled::new(file_id, index_expr.get_syntax_id()))
}

/// The arms of the class union `arms` that have the member `index_expr` reads,
/// or `None` when the read's key is dynamic or unresolved.
fn class_union_arms_with_member(
    semantic_model: &SemanticModel,
    arms: &[LuaTypeDeclId],
    index_expr: &LuaIndexExpr,
) -> Option<Vec<LuaTypeDeclId>> {
    let db = semantic_model.get_db();
    let mut cache = semantic_model.get_cache().borrow_mut();
    let index_key = index_expr.get_index_key()?;
    if LuaMemberKey::index_key_is_dynamic(db, &mut cache, &index_key) {
        return None;
    }
    let member_key = LuaMemberKey::from_index_key(db, &mut cache, &index_key).ok()?;
    Some(crate::compilation::analyzer::class_union_arms_with_member(
        db,
        &mut cache,
        arms,
        &member_key,
        semantic_model.get_file_id(),
        index_expr.get_position(),
    ))
}

/// The classes a read through a class union receiver needs a guard to narrow
/// to, when some of its arms lack the member `index_expr` reads.
fn class_union_partial_arms(
    semantic_model: &SemanticModel,
    state: &mut CheckFieldState,
    prefix_typ: &LuaType,
    index_expr: &LuaIndexExpr,
) -> Option<Vec<LuaTypeDeclId>> {
    let db = semantic_model.get_db();
    let arms = crate::compilation::analyzer::class_union_arms(db, prefix_typ)?;
    let mut cache = semantic_model.get_cache().borrow_mut();
    let index_key = index_expr.get_index_key()?;
    if LuaMemberKey::index_key_is_dynamic(db, &mut cache, &index_key) {
        return None;
    }
    let member_key = LuaMemberKey::from_index_key(db, &mut cache, &index_key).ok()?;
    crate::compilation::analyzer::class_union_partial_arms(
        db,
        &mut cache,
        &mut state.subtypes_with_member,
        &arms,
        &member_key,
        semantic_model.get_file_id(),
        index_expr,
    )
}

fn is_invalid_prefix_type(typ: &LuaType) -> bool {
    let mut current_typ = typ;
    loop {
        match current_typ {
            LuaType::Any
            | LuaType::Unknown
            | LuaType::Table
            | LuaType::Never
            | LuaType::SelfInfer
            | LuaType::TplRef(_)
            | LuaType::StrTplRef(_) => return true,
            // TableConst needs normal member validation for InjectField checks.
            // Treating it as invalid suppresses diagnostics like typed-object key mismatches.
            LuaType::TableConst(_) => return false,
            LuaType::Union(union) => {
                return match union.nullable_inner() {
                    Some(typ) => typ.is_nil() || is_invalid_prefix_type(typ),
                    None => union
                        .types()
                        .all(|typ| typ.is_nil() || is_invalid_prefix_type(typ)),
                };
            }
            LuaType::Instance(instance_typ) => {
                current_typ = instance_typ.get_base();
            }
            LuaType::TableOf(inner) => {
                current_typ = inner;
            }
            _ => return false,
        }
    }
}

fn is_tableof_colon_access(prefix_typ: &LuaType, index_expr: &LuaIndexExpr) -> bool {
    let is_tableof = match prefix_typ {
        LuaType::TableOf(_) => true,
        LuaType::Union(union) => union.types().any(|t| matches!(t, LuaType::TableOf(_))),
        _ => false,
    };
    if !is_tableof {
        return false;
    }
    is_colon_method_call(index_expr)
}

fn is_colon_method_call(index_expr: &LuaIndexExpr) -> bool {
    index_expr
        .get_index_token()
        .is_some_and(|token| token.is_colon())
        && index_expr
            .syntax()
            .parent()
            .and_then(LuaCallExpr::cast)
            .is_some_and(|call| {
                call.get_prefix_expr()
                    .is_some_and(|prefix| prefix.syntax() == index_expr.syntax())
            })
}

/// Whether nothing is known about the metatable written as `expr`, so its `__index`
/// can provide any field at runtime. An entry picked by a computed key is one of
/// however many the registry holds.
fn metatable_expr_type_is_unknown(
    db: &DbIndex,
    semantic_model: &SemanticModel,
    expr: &crate::InFiled<rowan::TextRange>,
) -> bool {
    fn is_unknown_like(typ: &LuaType) -> bool {
        match typ {
            LuaType::Union(union) => union.types().any(is_unknown_like),
            _ => typ.is_unknown() || typ.is_any(),
        }
    }
    let Some(tree) = db.get_vfs().syntax_tree_around(&expr.file_id, expr.value) else {
        return false;
    };
    let Some(metatable) = tree
        .get_red_root()
        .token_at_offset(expr.value.start())
        .right_biased()
        .and_then(|token| {
            token
                .parent_ancestors()
                .filter_map(glua_parser::LuaExpr::cast)
                .find(|candidate| candidate.get_range() == expr.value)
        })
    else {
        return false;
    };
    if let glua_parser::LuaExpr::IndexExpr(index_expr) = &metatable
        && matches!(
            index_expr.get_index_key(),
            Some(glua_parser::LuaIndexKey::Expr(_))
        )
    {
        return true;
    }
    let inferred = if expr.file_id == semantic_model.get_file_id() {
        semantic_model.infer_expr(metatable)
    } else {
        let mut cache = crate::LuaInferCache::new(
            expr.file_id,
            semantic_model.get_cache().borrow_mut().get_config().clone(),
        );
        crate::infer_expr(db, &mut cache, metatable)
    };
    inferred.map_or(true, |typ| is_unknown_like(&typ))
}

/// Every metatable the table literal `table_range` was given, including those the files that
/// `include` it gave the table it returns.
fn table_metatables(
    db: &DbIndex,
    table_range: &crate::InFiled<rowan::TextRange>,
) -> Vec<crate::BoundMetatable> {
    let metatables = db.get_metatable_index();
    let mut bound = metatables.bound_metatables(table_range);
    let file_id = table_range.file_id;
    let returns_table = db
        .get_module_index()
        .get_module(file_id)
        .is_some_and(|module| module.export_type == Some(LuaType::TableConst(table_range.clone())));
    if !returns_table {
        return bound;
    }
    let static_includes = db
        .get_file_dependencies_index()
        .get_sites_loading(file_id)
        .filter(|site| site.kind == crate::LuaDependencyKind::Include)
        .map(|site| crate::InFiled::new(site.source_file_id, site.call_range));
    let dynamic_includes = db
        .get_gmod_load_index()
        .get_file_info(&file_id)
        .into_iter()
        .flat_map(|info| info.incoming_edges.iter())
        .filter(|edge| edge.original_expr.as_deref() == Some("gmod.file_find"))
        .filter_map(|edge| Some(crate::InFiled::new(edge.source_file_id, edge.range?)));
    for include_call in static_includes.chain(dynamic_includes) {
        bound.extend(metatables.bound_metatables(&include_call));
    }
    bound
}

/// Whether `metatable` can provide fields the table's own members do not name.
fn metatable_leaves_members_open(
    db: &DbIndex,
    semantic_model: &SemanticModel,
    receiver_type: &LuaType,
    metatable: &crate::BoundMetatable,
    position: Option<rowan::TextSize>,
) -> bool {
    let metatable = match metatable {
        crate::BoundMetatable::Opaque(expr) => {
            return metatable_expr_type_is_unknown(db, semantic_model, expr);
        }
        crate::BoundMetatable::Table(metatable) => metatable,
    };
    let index_member_key = LuaMemberKey::metatable_index();
    let meta_owner = crate::semantic::metatable_member_owner(db, metatable);
    let index_type = infer_owner_raw_member_type_with_realm(
        db,
        meta_owner,
        &index_member_key,
        semantic_model.get_file_id(),
        position,
        None,
    );

    // A present but unresolved Lua `__index`, or one that is a function, can provide any
    // field at runtime, so field absence cannot be proven. Known table `__index` types
    // still flow through normal checks. A summarized function whose sources are
    // fully known (no other returns) is finite: keys it cannot provide are
    // provably absent, so it does not leave members open.
    index_type.is_ok_and(|typ| {
        typ.is_unknown() || crate::semantic::index_function_is_open(db, Some(receiver_type), &typ)
    })
}

pub(super) fn has_unresolved_metatable_index(
    context: &DiagnosticContext,
    semantic_model: &SemanticModel,
    prefix_typ: &LuaType,
    position: Option<rowan::TextSize>,
) -> bool {
    let mut visited = rustc_hash::FxHashSet::default();
    has_unresolved_metatable_index_inner(
        context,
        semantic_model,
        prefix_typ,
        position,
        &mut visited,
    )
}

fn has_unresolved_metatable_index_inner(
    context: &DiagnosticContext,
    semantic_model: &SemanticModel,
    prefix_typ: &LuaType,
    position: Option<rowan::TextSize>,
    visited: &mut rustc_hash::FxHashSet<LuaType>,
) -> bool {
    if !visited.insert(prefix_typ.clone()) {
        return false;
    }
    match prefix_typ {
        LuaType::TableConst(table_range) => {
            table_metatables(context.db, table_range)
                .iter()
                .any(|metatable| {
                    metatable_leaves_members_open(
                        context.db,
                        semantic_model,
                        &LuaType::TableConst(table_range.clone()),
                        metatable,
                        position,
                    )
                })
        }
        LuaType::Instance(instance) => has_unresolved_metatable_index_inner(
            context,
            semantic_model,
            instance.get_base(),
            position,
            visited,
        ),
        LuaType::Ref(_) | LuaType::Def(_) => context.class_index_is_open(prefix_typ),
        LuaType::Union(union) => match union.nullable_inner() {
            Some(typ) => has_unresolved_metatable_index_inner(
                context,
                semantic_model,
                typ,
                position,
                visited,
            ),
            None => union.types().any(|typ| {
                !typ.is_nil()
                    && has_unresolved_metatable_index_inner(
                        context,
                        semantic_model,
                        typ,
                        position,
                        visited,
                    )
            }),
        },
        LuaType::MergedTable(merged) => merged.get_types().iter().any(|typ| {
            has_unresolved_metatable_index_inner(context, semantic_model, typ, position, visited)
        }),
        LuaType::MultiLineUnion(union) => union.get_unions().iter().any(|(typ, _)| {
            has_unresolved_metatable_index_inner(context, semantic_model, typ, position, visited)
        }),
        _ => false,
    }
}

pub(super) fn is_valid_member(
    context: &DiagnosticContext,
    semantic_model: &SemanticModel,
    prefix_typ: &LuaType,
    index_expr: &LuaIndexExpr,
    index_key: &LuaIndexKey,
    code: DiagnosticCode,
) -> Option<()> {
    is_valid_member_inner(
        context,
        semantic_model,
        prefix_typ,
        index_expr,
        index_key,
        code,
        None,
    )
}

fn is_valid_member_with_state(
    context: &DiagnosticContext,
    semantic_model: &SemanticModel,
    prefix_typ: &LuaType,
    index_expr: &LuaIndexExpr,
    index_key: &LuaIndexKey,
    code: DiagnosticCode,
    state: &mut CheckFieldState,
) -> Option<()> {
    is_valid_member_inner(
        context,
        semantic_model,
        prefix_typ,
        index_expr,
        index_key,
        code,
        Some(state),
    )
}

fn valid_member_cache_key(
    semantic_model: &SemanticModel,
    prefix_typ: &LuaType,
    index_key: &LuaIndexKey,
    code: DiagnosticCode,
) -> Option<(LuaType, LuaMemberKey, bool)> {
    if !is_cacheable_valid_member_prefix(semantic_model.get_db(), prefix_typ) {
        return None;
    }

    let member_key = LuaMemberKey::from_index_key(
        semantic_model.get_db(),
        &mut semantic_model.get_cache().borrow_mut(),
        index_key,
    )
    .ok()?;
    Some((
        prefix_typ.clone(),
        member_key,
        matches!(code, DiagnosticCode::InjectField),
    ))
}

fn is_cacheable_valid_member_prefix(db: &DbIndex, prefix_typ: &LuaType) -> bool {
    match prefix_typ {
        LuaType::Ref(id) | LuaType::Def(id) => db
            .get_type_index()
            .get_type_decl(id)
            .is_some_and(|decl| !decl.is_enum()),
        LuaType::String
        | LuaType::Io
        | LuaType::StringConst(_)
        | LuaType::DocStringConst(_)
        | LuaType::Language(_)
        | LuaType::Array(_)
        | LuaType::Tuple(_) => true,
        LuaType::TableOf(inner) => is_cacheable_valid_member_prefix(db, inner),
        _ => false,
    }
}

fn is_valid_member_inner(
    context: &DiagnosticContext,
    semantic_model: &SemanticModel,
    prefix_typ: &LuaType,
    index_expr: &LuaIndexExpr,
    index_key: &LuaIndexKey,
    code: DiagnosticCode,
    mut state: Option<&mut CheckFieldState>,
) -> Option<()> {
    if matches!(
        code,
        DiagnosticCode::UndefinedField | DiagnosticCode::UndefinedMethod
    ) && let Some(arms) =
        crate::compilation::analyzer::class_union_arms(semantic_model.get_db(), prefix_typ)
    {
        if let Some(with_member) = class_union_arms_with_member(semantic_model, &arms, index_expr) {
            if with_member.len() == arms.len() {
                return Some(());
            }
            if !with_member.is_empty() {
                return None;
            }
        }
    }
    match prefix_typ {
        LuaType::Global | LuaType::Userdata => return Some(()),
        // `type-not-found` already reports the missing class, so its members are not judged.
        LuaType::Ref(id)
            if matches!(
                code,
                DiagnosticCode::UndefinedField | DiagnosticCode::UndefinedMethod
            ) && semantic_model
                .get_db()
                .get_type_index()
                .get_type_decl(id)
                .is_none() =>
        {
            return Some(());
        }
        LuaType::Array(typ) => {
            if typ.get_base().is_unknown() {
                return Some(());
            }
            // For arrays with a known element type, any numeric index is valid.
            if matches!(index_key, LuaIndexKey::Integer(_) | LuaIndexKey::Idx(_)) {
                return Some(());
            }
            // Lua 5.1/GLua uses `number` for all numeric values, including integer indices.
            if let LuaIndexKey::Expr(expr) = index_key {
                match semantic_model.infer_expr(expr.clone()) {
                    Ok(key_type)
                        if key_type.is_integer() || matches!(key_type, LuaType::Number) =>
                    {
                        return Some(());
                    }
                    Err(_) => return Some(()),
                    _ => {}
                }
            }
        }
        LuaType::Tuple(_) => {
            // Tuple types are array-like; integer and number index access is always valid.
            if matches!(index_key, LuaIndexKey::Integer(_) | LuaIndexKey::Idx(_)) {
                return Some(());
            }
            if let LuaIndexKey::Expr(expr) = index_key {
                match semantic_model.infer_expr(expr.clone()) {
                    Ok(key_type)
                        if key_type.is_integer() || matches!(key_type, LuaType::Number) =>
                    {
                        return Some(());
                    }
                    Err(_) => return Some(()),
                    _ => {}
                }
            }
        }
        LuaType::TableConst(id) => {
            match check_table_const_member(semantic_model, index_expr, index_key, code, id) {
                TableConstMemberCheck::Valid => return Some(()),
                TableConstMemberCheck::Unresolvable => return None,
                TableConstMemberCheck::NotFound => {}
            }
        }
        LuaType::Instance(_) => {
            if any_table_const_component_valid(
                semantic_model,
                index_expr,
                index_key,
                code,
                std::iter::once(prefix_typ),
            ) {
                return Some(());
            }
        }
        // A composite of table literals is the set of shapes the value can
        // take; each `TableConst` component keeps its own member rules — a
        // field spelled by any literal writer is valid, and an empty literal
        // arm keeps the open numeric-index semantics.
        LuaType::MergedTable(merged_table) => {
            if any_table_const_component_valid(
                semantic_model,
                index_expr,
                index_key,
                code,
                merged_table.get_types().iter(),
            ) {
                return Some(());
            }
        }
        LuaType::MultiLineUnion(union) => {
            if any_table_const_component_valid(
                semantic_model,
                index_expr,
                index_key,
                code,
                union.get_unions().iter().map(|(component, _)| component),
            ) {
                return Some(());
            }
        }
        // In GMod mode, strings support numeric byte indexing (e.g. `str[2]`, `str[i]`).
        // This mirrors the inference behaviour in `infer_raw_member.rs`.
        LuaType::String
        | LuaType::Io
        | LuaType::StringConst(_)
        | LuaType::DocStringConst(_)
        | LuaType::Language(_) => {
            if semantic_model.get_db().get_emmyrc().gmod.enabled {
                if matches!(index_key, LuaIndexKey::Integer(_) | LuaIndexKey::Idx(_)) {
                    return Some(());
                }
                if let LuaIndexKey::Expr(expr) = index_key {
                    match semantic_model.infer_expr(expr.clone()) {
                        Ok(key_type)
                            if key_type.is_integer()
                                || key_type.is_number()
                                || matches!(key_type, LuaType::Number | LuaType::Integer) =>
                        {
                            return Some(());
                        }
                        Err(_) => return Some(()),
                        _ => {}
                    }
                }
            }
        }
        LuaType::Ref(_) => {
            // If the type is a Ref enum, check whether the variable is a parameter, since an enum used as a parameter is essentially a value rather than an enum
            if check_enum_is_param(semantic_model, prefix_typ, index_expr).is_some() {
                return None;
            }
        }
        LuaType::Union(union) => {
            // For union types (e.g., Player|number from realm merge), check if the
            // field exists as a member of ANY non-nil union member using the member index.
            // This handles cases where runtime type checks guard the field access.
            let db = semantic_model.get_db();
            let field_name = index_key.get_path_part();
            let key = LuaMemberKey::name(field_name);
            for member in union.types() {
                if member.is_nil() {
                    continue;
                }
                if let LuaType::Ref(id) | LuaType::Def(id) = member {
                    let owner = LuaMemberOwner::Type(id.clone());
                    if db
                        .get_member_index()
                        .get_member_item(&owner, &key)
                        .is_some()
                    {
                        return Some(());
                    }
                    let mut supers = Vec::new();
                    id.collect_super_types(db, &mut supers);
                    for st in &supers {
                        if let LuaType::Ref(sid) | LuaType::Def(sid) = st {
                            let sowner = LuaMemberOwner::Type(sid.clone());
                            if db
                                .get_member_index()
                                .get_member_item(&sowner, &key)
                                .is_some()
                            {
                                return Some(());
                            }
                        }
                    }
                }
            }
            // Literal arms keep their own member rules: a field spelled by any
            // literal writer is valid, and an empty literal arm keeps the open
            // numeric-index semantics of a lone `TableConst`.
            if any_table_const_component_valid(
                semantic_model,
                index_expr,
                index_key,
                code,
                union.types(),
            ) {
                return Some(());
            }
        }
        _ => {}
    }

    let direct_member_cache_key = state
        .as_ref()
        .and_then(|_| valid_member_cache_key(semantic_model, prefix_typ, index_key, code));
    if let Some(cache_key) = &direct_member_cache_key
        && let Some(valid) = state
            .as_deref_mut()
            .and_then(|state| state.member_infer_cache.get(cache_key).copied())
    {
        if valid {
            return Some(());
        }
    } else {
        let valid = semantic_model
            .infer_index_member_type(prefix_typ, index_expr)
            .is_ok();
        if let Some(state) = state.as_mut() {
            if let Some(cache_key) = direct_member_cache_key {
                state.member_infer_cache.insert(cache_key, valid);
            }
        }
        if valid {
            return Some(());
        }
    }

    let has_definitely_non_indexable_prefix = matches!(
        code,
        DiagnosticCode::UndefinedField | DiagnosticCode::UndefinedMethod
    )
        && all_runtime_components_are_non_indexable_primitives(semantic_model.get_db(), prefix_typ);

    // Check flow-based semantic info before expensive AST walks like
    // is_nil_safe_expr_context. Many ordinary member hits return above without
    // needing full declaration resolution.
    let need_add_diagnostic = if matches!(code, DiagnosticCode::InjectField) {
        // InjectField diagnostics run on assignment sites. At those locations,
        // declaration inference can resolve a non-unknown type from the assignment
        // value and incorrectly suppress legitimate InjectField reports.
        true
    } else if has_definitely_non_indexable_prefix {
        true
    } else {
        match semantic_model.get_semantic_info(index_expr.syntax().clone().into()) {
            Some(info) => {
                let mut need = info.semantic_decl.is_none();
                if need
                    && matches!(
                        code,
                        DiagnosticCode::UndefinedField | DiagnosticCode::UndefinedMethod
                    )
                {
                    // For UndefinedField, if flow analysis resolved the type to a
                    // Signature (func-stat method definitions on Ref-typed variables),
                    // the field is genuinely defined on this variable and no diagnostic
                    // should be reported. This is more targeted than checking for any
                    // non-Unknown type, which would suppress legitimate undefined-field
                    // diagnostics from condition narrowing.
                    if matches!(info.actual_typ(), Some(LuaType::Signature(_))) {
                        need = false;
                    }
                }
                if need {
                    let decl_type = semantic_model.get_index_decl_type(index_expr.clone());
                    if decl_type.is_some_and(|typ| !typ.is_unknown()) {
                        need = false;
                    };
                }

                need
            }
            None => true,
        }
    };

    if !need_add_diagnostic {
        return Some(());
    }

    // nil-safe context check (ancestor walk) — only needed when flow analysis
    // didn't already resolve the field above.
    if matches!(
        code,
        DiagnosticCode::UndefinedField | DiagnosticCode::UndefinedMethod
    ) && is_nil_safe_expr_context(semantic_model, index_expr)
    {
        if allows_nil_safe_expr_undefined_field_suppression(semantic_model, prefix_typ, &index_key)
        {
            return Some(());
        }

        for child in index_expr.syntax().children_with_tokens() {
            if child.kind() == LuaTokenKind::TkLeftBracket.into() {
                // This is a [] access; most types can pass directly
                match prefix_typ {
                    LuaType::Ref(id) | LuaType::Def(id) => {
                        if let Some(decl) =
                            semantic_model.get_db().get_type_index().get_type_decl(id)
                        {
                            // enum still needs checking
                            if decl.is_enum() {
                                break;
                            } else {
                                return Some(());
                            }
                        }
                    }
                    _ => {
                        return Some(());
                    }
                }
            }
        }
    }

    let key_type = if let LuaIndexKey::Expr(expr) = index_key {
        match semantic_model.infer_expr(expr.clone()) {
            Ok(
                LuaType::Any
                | LuaType::Unknown
                | LuaType::Table
                | LuaType::TplRef(_)
                | LuaType::StrTplRef(_),
            ) => {
                return Some(());
            }
            Ok(typ) => typ,
            // Treat as valid on resolution failure, since it may have no type annotation
            Err(InferFailReason::UnResolveDeclType(_)) => {
                return Some(());
            }
            Err(_) => {
                return None;
            }
        }
    } else {
        return None;
    };

    if let (LuaType::Ref(id) | LuaType::Def(id), _) = (prefix_typ, &key_type)
        && let Some(decl) = semantic_model.get_db().get_type_index().get_type_decl(id)
        && decl.is_class()
    {
        if matches!(prefix_typ, LuaType::Def(_)) && code == DiagnosticCode::InjectField {
            return Some(());
        }
        if index_key.is_string() || matches!(key_type, LuaType::String) {
            return Some(());
        }
    }

    /*
    This form is allowed
            ---@type string?
            local field
            local a = Class[field]
    */
    let key_types = get_key_types(context, &semantic_model.get_db(), &key_type);
    if key_types.is_empty() {
        return None;
    }

    let key_matchers: Vec<_> = key_types.iter().map(AccessKeyMatcher::new).collect();
    let prefix_types = get_prefix_types(context, prefix_typ);
    for prefix_type in prefix_types {
        if context.is_cancelled() {
            return Some(());
        }
        if let Some(members) = semantic_model.get_member_infos(&prefix_type) {
            for info in &members {
                if context.is_cancelled() {
                    return Some(());
                }
                for matcher in &key_matchers {
                    if matcher.matches(semantic_model.get_db(), &info.key) {
                        return Some(());
                    }
                }
            }
            if members.is_empty() {
                if check_enum_self_reference(semantic_model, &prefix_type, &key_types).is_some() {
                    return Some(());
                }
            }
        } else if check_enum_self_reference(semantic_model, &prefix_type, &key_types).is_some() {
            return Some(());
        }
    }

    None
}

fn all_runtime_components_are_non_indexable_primitives(db: &DbIndex, typ: &LuaType) -> bool {
    let typ = get_real_type(db, typ).unwrap_or(typ);
    match typ {
        LuaType::Nil
        | LuaType::Function
        | LuaType::Thread
        | LuaType::Boolean
        | LuaType::Integer
        | LuaType::Number
        | LuaType::BooleanConst(_)
        | LuaType::IntegerConst(_)
        | LuaType::FloatConst(_)
        | LuaType::DocFunction(_)
        | LuaType::Signature(_)
        | LuaType::DocIntegerConst(_)
        | LuaType::DocBooleanConst(_) => true,
        LuaType::Union(union) => union
            .types()
            .all(|typ| all_runtime_components_are_non_indexable_primitives(db, typ)),
        LuaType::MultiLineUnion(union) => union
            .get_unions()
            .iter()
            .all(|(typ, _)| all_runtime_components_are_non_indexable_primitives(db, typ)),
        _ => false,
    }
}

fn any_table_const_component_valid<'a>(
    semantic_model: &SemanticModel,
    index_expr: &LuaIndexExpr,
    index_key: &LuaIndexKey,
    code: DiagnosticCode,
    components: impl Iterator<Item = &'a LuaType>,
) -> bool {
    let mut cached_key: Option<Option<LuaMemberKey>> = None;
    any_table_const_component_valid_with_key(
        semantic_model,
        index_expr,
        index_key,
        code,
        components,
        &mut cached_key,
    )
}

fn any_table_const_component_valid_with_key<'a>(
    semantic_model: &SemanticModel,
    index_expr: &LuaIndexExpr,
    index_key: &LuaIndexKey,
    code: DiagnosticCode,
    mut components: impl Iterator<Item = &'a LuaType>,
    cached_key: &mut Option<Option<LuaMemberKey>>,
) -> bool {
    components.any(|component| match component {
        LuaType::TableConst(id) => matches!(
            check_table_const_member_with_key(
                semantic_model,
                index_expr,
                index_key,
                code,
                id,
                cached_key,
            ),
            TableConstMemberCheck::Valid
        ),
        LuaType::Instance(instance)
            if table_const_is_empty(semantic_model.get_db(), instance.get_range()) =>
        {
            any_table_const_component_valid_with_key(
                semantic_model,
                index_expr,
                index_key,
                code,
                std::iter::once(instance.get_base()),
                cached_key,
            )
        }
        _ => false,
    })
}

/// Outcome of checking an index key against one `TableConst` literal.
enum TableConstMemberCheck {
    /// The key is valid on this literal: the member was found, or one of the
    /// open-shape bail-outs applies (empty literal with a numeric key,
    /// expression-key access on a non-doc literal, a literal whose members are
    /// all dynamic-keyed, or a global-path member).
    Valid,
    /// The key cannot name a member at all. A lone literal reports this as an
    /// invalid access; composite callers keep checking their other components.
    Unresolvable,
    /// The literal neither proves nor disproves the member, so the caller may
    /// continue with the shared member-resolution fallbacks.
    NotFound,
}

fn check_table_const_member(
    semantic_model: &SemanticModel,
    index_expr: &LuaIndexExpr,
    index_key: &LuaIndexKey,
    code: DiagnosticCode,
    id: &crate::InFiled<rowan::TextRange>,
) -> TableConstMemberCheck {
    let mut cached_key = None;
    check_table_const_member_with_key(
        semantic_model,
        index_expr,
        index_key,
        code,
        id,
        &mut cached_key,
    )
}

fn check_table_const_member_with_key(
    semantic_model: &SemanticModel,
    index_expr: &LuaIndexExpr,
    index_key: &LuaIndexKey,
    code: DiagnosticCode,
    id: &crate::InFiled<rowan::TextRange>,
    cached_key: &mut Option<Option<LuaMemberKey>>,
) -> TableConstMemberCheck {
    if code == DiagnosticCode::UndefinedField
        && index_key_is_numeric(semantic_model, index_key)
        && !is_table_const_from_doc_tag(semantic_model, id)
        && table_const_is_empty(semantic_model.get_db(), id)
    {
        return TableConstMemberCheck::Valid;
    }

    if code == DiagnosticCode::UndefinedField
        && matches!(index_key, LuaIndexKey::Expr(_))
        && !is_table_const_from_doc_tag(semantic_model, id)
    {
        return TableConstMemberCheck::Valid;
    }

    let key = cached_key.get_or_insert_with(|| {
        LuaMemberKey::from_index_key(
            semantic_model.get_db(),
            &mut semantic_model.get_cache().borrow_mut(),
            index_key,
        )
        .ok()
    });
    let Some(key) = key.as_ref() else {
        return TableConstMemberCheck::Unresolvable;
    };
    let owner = LuaMemberOwner::Element(id.clone());
    match crate::semantic::has_owner_raw_member_with_realm(
        semantic_model.get_db(),
        &owner,
        key,
        semantic_model.get_file_id(),
        index_expr.get_position(),
    ) {
        Ok(()) => return TableConstMemberCheck::Valid,
        Err(InferFailReason::FieldNotFound)
            if code == DiagnosticCode::UndefinedField
                && is_table_const_from_doc_tag(semantic_model, id) =>
        {
            return TableConstMemberCheck::Valid;
        }
        Err(_) => {}
    }

    if code == DiagnosticCode::UndefinedField
        && table_const_has_only_dynamic_key_members(semantic_model.get_db(), id)
        && index_key_is_literal_member(index_key)
    {
        return TableConstMemberCheck::Valid;
    }

    if code == DiagnosticCode::UndefinedField
        && matches!(index_key, LuaIndexKey::Integer(_) | LuaIndexKey::Idx(_))
        && table_const_is_filled_by_index(semantic_model.get_db(), id)
    {
        return TableConstMemberCheck::Valid;
    }

    if is_valid_global_path_table_member(semantic_model, index_expr, key) {
        return TableConstMemberCheck::Valid;
    }

    if is_unresolved_panel_registration_table(semantic_model, id) {
        return TableConstMemberCheck::Valid;
    }

    TableConstMemberCheck::NotFound
}

/// Whether `id` is a table handed to a panel registration whose class could
/// not be resolved, such as a name built at runtime. The panel still takes
/// the members of its base, so the table's own members are not all it has.
fn is_unresolved_panel_registration_table(
    semantic_model: &SemanticModel,
    id: &crate::InFiled<rowan::TextRange>,
) -> bool {
    if id.file_id != semantic_model.get_file_id() {
        return false;
    }
    let db = semantic_model.get_db();
    let Some(metadata) = db
        .get_gmod_class_metadata_index()
        .get_file_metadata(&id.file_id)
    else {
        return false;
    };
    let Some(tree) = db.get_vfs().get_syntax_tree(&id.file_id) else {
        return false;
    };
    let root = tree.get_red_root();
    [
        (&metadata.vgui_register_calls, 1),
        (&metadata.vgui_register_table_calls, 0),
        (&metadata.derma_define_control_calls, 2),
    ]
    .into_iter()
    .flat_map(|(calls, default_table_arg_idx)| {
        calls.iter().map(move |call| {
            (
                call.vgui_panel_table_arg_source(default_table_arg_idx),
                call,
            )
        })
    })
    .filter(|(source, _)| !source.is_derived())
    .any(|(source, call)| {
        call.args
            .get(source.arg_idx)
            .and_then(|arg| arg.syntax_id.to_node_from_root(&root))
            .and_then(LuaExpr::cast)
            .is_some_and(|expr| {
                matches!(
                    semantic_model.infer_expr(expr),
                    Ok(LuaType::TableConst(table)) if &table == id
                )
            })
    })
}

fn table_const_is_empty(db: &DbIndex, id: &crate::InFiled<rowan::TextRange>) -> bool {
    db.get_member_index()
        .get_member_len(&LuaMemberOwner::Element(id.clone()))
        == 0
}

fn table_const_has_only_dynamic_key_members(
    db: &DbIndex,
    id: &crate::InFiled<rowan::TextRange>,
) -> bool {
    // Literal-key writes fold to `Name`/`Integer` in `LuaMemberKey::from_expr_type`.
    // An all-`ExprType` owner therefore has a fully dynamic key set, not a closed struct.
    let owner = LuaMemberOwner::Element(id.clone());
    let Some(members) = db.get_member_index().get_members(&owner) else {
        return false;
    };
    let mut has_open_dynamic_key = false;
    for member in members.iter() {
        let LuaMemberKey::ExprType(_) = member.get_key() else {
            return false;
        };
        let member_id = member.get_id();
        if crate::compilation::analyzer::function_summary::installer_effect_represented(
            db,
            member_id.file_id,
            member_id.get_syntax_id().get_range(),
        ) != Some(true)
        {
            has_open_dynamic_key = true;
        }
    }
    has_open_dynamic_key
}

/// Whether an element is written to the table by index, so the literal that built it does not
/// state which indexes it has.
fn table_const_is_filled_by_index(db: &DbIndex, id: &crate::InFiled<rowan::TextRange>) -> bool {
    let owner = LuaMemberOwner::Element(id.clone());
    db.get_member_index()
        .get_members(&owner)
        .is_some_and(|members| {
            members.iter().any(|member| {
                matches!(member.get_key(), LuaMemberKey::Integer(_))
                    && member.get_syntax_id().get_kind() == LuaSyntaxKind::IndexExpr
            })
        })
}

fn index_key_is_literal_member(index_key: &LuaIndexKey) -> bool {
    matches!(
        index_key,
        LuaIndexKey::Name(_)
            | LuaIndexKey::String(_)
            | LuaIndexKey::Integer(_)
            | LuaIndexKey::Idx(_)
    )
}

fn index_key_is_numeric(semantic_model: &SemanticModel, index_key: &LuaIndexKey) -> bool {
    match index_key {
        LuaIndexKey::Integer(_) | LuaIndexKey::Idx(_) => true,
        LuaIndexKey::Expr(expr) => semantic_model
            .infer_expr(expr.clone())
            .is_ok_and(|typ| typ.is_integer() || matches!(typ, LuaType::Number | LuaType::Integer)),
        _ => false,
    }
}

fn is_table_const_from_doc_tag(
    semantic_model: &SemanticModel,
    id: &crate::InFiled<rowan::TextRange>,
) -> bool {
    let Some(tree) = semantic_model
        .get_db()
        .get_vfs()
        .syntax_tree_around(&id.file_id, id.value)
    else {
        return false;
    };

    is_doc_tag_table_const(&tree.get_red_root(), id.value)
}

fn check_enum_self_reference(
    semantic_model: &SemanticModel,
    prefix_type: &LuaType,
    key_types: &HashSet<LuaType>,
) -> Option<()> {
    if let LuaType::Ref(id) | LuaType::Def(id) = prefix_type
        && let Some(decl) = semantic_model.get_db().get_type_index().get_type_decl(id)
        && decl.is_enum()
        && key_types.iter().any(|typ| match typ {
            LuaType::Ref(key_id) | LuaType::Def(key_id) => id == key_id,
            _ => false,
        })
    {
        return Some(());
    }
    None
}

fn get_prefix_types(context: &DiagnosticContext, prefix_typ: &LuaType) -> HashSet<LuaType> {
    let mut type_set = HashSet::default();
    let mut stack = vec![prefix_typ.clone()];
    let mut visited = HashSet::default();

    while let Some(current_type) = stack.pop() {
        if context.is_cancelled() {
            return type_set;
        }
        if visited.contains(&current_type) {
            continue;
        }
        visited.insert(current_type.clone());
        match &current_type {
            LuaType::Union(union_typ) => {
                for t in union_typ.types() {
                    stack.push(t.clone());
                }
            }
            LuaType::Any | LuaType::Unknown | LuaType::Nil => {}
            _ => {
                type_set.insert(current_type.clone());
            }
        }
    }
    type_set
}

fn get_key_types(context: &DiagnosticContext, db: &DbIndex, typ: &LuaType) -> HashSet<LuaType> {
    let mut type_set = HashSet::default();
    let mut stack = vec![typ.clone()];
    let mut visited = HashSet::default();

    while let Some(current_type) = stack.pop() {
        if context.is_cancelled() {
            return type_set;
        }
        if visited.contains(&current_type) {
            continue;
        }
        visited.insert(current_type.clone());
        match &current_type {
            LuaType::String | LuaType::Integer | LuaType::Number => {
                type_set.insert(current_type);
            }
            LuaType::Union(union_typ) => {
                for t in union_typ.types() {
                    stack.push(t.clone());
                }
            }
            LuaType::StrTplRef(_) | LuaType::Ref(_) => {
                type_set.insert(current_type);
            }
            LuaType::DocStringConst(_) | LuaType::DocIntegerConst(_) => {
                type_set.insert(current_type);
            }
            LuaType::Call(alias_call) => {
                if let Some(key_types) = get_keyof_keys(db, alias_call) {
                    for t in key_types {
                        stack.push(t.clone());
                    }
                }
            }
            _ => {}
        }
    }
    type_set
}

fn in_conditional_statement<T: LuaAstNode>(node: &T) -> bool {
    let node_range = node.get_range();

    for ancestor in node.syntax().ancestors() {
        match ancestor.kind().into() {
            LuaSyntaxKind::IfStat => {
                if let Some(if_stat) = LuaIfStat::cast(ancestor)
                    && let Some(condition_expr) = if_stat.get_condition_expr()
                    && condition_expr.get_range().contains_range(node_range)
                {
                    return true;
                }
            }
            LuaSyntaxKind::WhileStat => {
                if let Some(while_stat) = LuaWhileStat::cast(ancestor)
                    && let Some(condition_expr) = while_stat.get_condition_expr()
                    && condition_expr.get_range().contains_range(node_range)
                {
                    return true;
                }
            }
            LuaSyntaxKind::ForStat => {
                if let Some(for_stat) = LuaForStat::cast(ancestor) {
                    for iter_expr in for_stat.get_iter_expr() {
                        if iter_expr.get_range().contains_range(node_range) {
                            return true;
                        }
                    }
                }
            }
            LuaSyntaxKind::ForRangeStat => {
                if let Some(for_range_stat) = LuaForRangeStat::cast(ancestor) {
                    for expr in for_range_stat.get_expr_list() {
                        if expr.get_range().contains_range(node_range) {
                            return true;
                        }
                    }
                }
            }
            LuaSyntaxKind::RepeatStat => {
                if let Some(repeat_stat) = LuaRepeatStat::cast(ancestor)
                    && let Some(condition_expr) = repeat_stat.get_condition_expr()
                    && condition_expr.get_range().contains_range(node_range)
                {
                    return true;
                }
            }
            LuaSyntaxKind::ElseIfClauseStat => {
                if let Some(elseif_clause) = LuaElseIfClauseStat::cast(ancestor)
                    && let Some(condition_expr) = elseif_clause.get_condition_expr()
                    && condition_expr.get_range().contains_range(node_range)
                {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn is_nil_safe_expr_context<T: LuaAstNode>(semantic_model: &SemanticModel, node: &T) -> bool {
    for ancestor in node.syntax().ancestors().skip(1) {
        match ancestor.kind().into() {
            LuaSyntaxKind::CallExpr => {
                if let Some(call_expr) = LuaCallExpr::cast(ancestor.clone()) {
                    let node_range = node.syntax().text_range();
                    if is_member_guard_call_argument(semantic_model, &call_expr, node_range) {
                        return true;
                    }

                    if call_expr
                        .get_prefix_expr()
                        .is_some_and(|prefix| prefix.get_range().contains_range(node_range))
                    {
                        // The field is being called (e.g. `x:method()`).
                        // Only suppress if this call is on the right side of an `and`
                        // expression (short-circuit guard: `x.method and x:method()`).
                        if let Some(parent) = ancestor.parent() {
                            if let Some(binary) = LuaBinaryExpr::cast(parent) {
                                let has_and = binary
                                    .syntax()
                                    .children_with_tokens()
                                    .any(|child| child.kind() == LuaTokenKind::TkAnd.into());
                                if has_and {
                                    if let Some((_, right)) = binary.get_exprs() {
                                        let call_range = call_expr.syntax().text_range();
                                        if right.syntax().text_range() == call_range {
                                            return true;
                                        }
                                    }
                                }
                            }
                        }
                        return false;
                    }
                }

                return false;
            }
            LuaSyntaxKind::RequireCallExpr
            | LuaSyntaxKind::ErrorCallExpr
            | LuaSyntaxKind::AssertCallExpr
            | LuaSyntaxKind::TypeCallExpr
            | LuaSyntaxKind::SetmetatableCallExpr
            | LuaSyntaxKind::IndexExpr => {
                return false;
            }
            LuaSyntaxKind::BinaryExpr => {
                return ancestor.children_with_tokens().any(|child| {
                    child.kind() == LuaTokenKind::TkAnd.into()
                        || child.kind() == LuaTokenKind::TkEq.into()
                        || child.kind() == LuaTokenKind::TkNe.into()
                        || child.kind() == LuaTokenKind::TkOr.into()
                });
            }
            LuaSyntaxKind::UnaryExpr => {
                return ancestor
                    .children_with_tokens()
                    .any(|child| child.kind() == LuaTokenKind::TkNot.into());
            }
            kind if is_expression_boundary(kind) => return false,
            _ => {}
        }
    }

    in_conditional_statement(node)
}

/// Returns `true` when `node_range` falls inside an argument of `call_expr`
/// whose resolved callee carries `call_arg("gmod.member_guard", ...)` metadata
/// on the matching parameter, so any annotated guard predicate suppresses
/// undefined-field diagnostics for its member-guard arguments.
fn is_member_guard_call_argument(
    semantic_model: &SemanticModel,
    call_expr: &LuaCallExpr,
    node_range: rowan::TextRange,
) -> bool {
    let Some(prefix_expr) = call_expr.get_prefix_expr() else {
        return false;
    };

    let Some(args_list) = call_expr.get_args_list() else {
        return false;
    };

    let mut arg_idx: Option<usize> = None;
    for (idx, arg) in args_list.get_args().enumerate() {
        if arg.get_range().contains_range(node_range) {
            arg_idx = Some(idx);
            break;
        }
    }
    let Some(arg_idx) = arg_idx else {
        return false;
    };

    let Ok(callee_type) = semantic_model.infer_expr(prefix_expr) else {
        return false;
    };

    callee_type_has_member_guard_param(semantic_model, &callee_type, arg_idx)
}

fn callee_type_has_member_guard_param(
    semantic_model: &SemanticModel,
    typ: &LuaType,
    arg_idx: usize,
) -> bool {
    use crate::{GMOD_DOMAIN_MEMBER_GUARD, find_best_direct_call_arg_role_for_param};

    let db = semantic_model.get_db();
    match typ {
        LuaType::Signature(signature_id) => {
            let signatures = db.get_signature_index();
            if !signatures
                .get_traits(signature_id)
                .is_some_and(|traits| traits.has_call_arg_roles())
            {
                return false;
            }
            let Some(signature) = signatures.get(signature_id) else {
                return false;
            };
            find_best_direct_call_arg_role_for_param(
                signature,
                arg_idx,
                GMOD_DOMAIN_MEMBER_GUARD,
                &[],
            )
            .is_some()
        }
        LuaType::DocFunction(_) => {
            // DocFunction types cannot carry member-guard call-arg roles in the
            // current model. Real annotated member guards infer to Signature.
            false
        }
        LuaType::Union(union_type) => union_type
            .types()
            .any(|t| callee_type_has_member_guard_param(semantic_model, t, arg_idx)),
        LuaType::Intersection(intersection_type) => intersection_type
            .get_types()
            .iter()
            .any(|t| callee_type_has_member_guard_param(semantic_model, t, arg_idx)),
        _ => false,
    }
}

fn is_expression_boundary(kind: LuaSyntaxKind) -> bool {
    matches!(
        kind,
        LuaSyntaxKind::Chunk
            | LuaSyntaxKind::Block
            | LuaSyntaxKind::EmptyStat
            | LuaSyntaxKind::LocalStat
            | LuaSyntaxKind::LocalFuncStat
            | LuaSyntaxKind::IfStat
            | LuaSyntaxKind::ElseIfClauseStat
            | LuaSyntaxKind::ElseClauseStat
            | LuaSyntaxKind::WhileStat
            | LuaSyntaxKind::DoStat
            | LuaSyntaxKind::ForStat
            | LuaSyntaxKind::ForRangeStat
            | LuaSyntaxKind::RepeatStat
            | LuaSyntaxKind::FuncStat
            | LuaSyntaxKind::LabelStat
            | LuaSyntaxKind::BreakStat
            | LuaSyntaxKind::ReturnStat
            | LuaSyntaxKind::GotoStat
            | LuaSyntaxKind::CallExprStat
            | LuaSyntaxKind::AssignStat
            | LuaSyntaxKind::GlobalStat
            | LuaSyntaxKind::UnknownStat
    )
}

fn allows_nil_safe_expr_undefined_field_suppression(
    semantic_model: &SemanticModel,
    typ: &LuaType,
    index_key: &LuaIndexKey,
) -> bool {
    match typ {
        LuaType::Ref(id) | LuaType::Def(id) => semantic_model
            .get_db()
            .get_type_index()
            .get_type_decl(id)
            .is_some_and(|decl| !decl.is_enum()),
        LuaType::TableConst(_) => true,
        LuaType::TableGeneric(table_params) => {
            table_generic_supports_index_key(semantic_model, table_params, index_key)
        }
        LuaType::Instance(instance_type) => allows_nil_safe_expr_undefined_field_suppression(
            semantic_model,
            instance_type.get_base(),
            index_key,
        ),
        LuaType::Union(union_type) => {
            // Treat `T | nil` as equivalent to `T` for nil-safe context checks:
            // accessing a field on `T?` in an `and`/`or` expression is safe because
            // the surrounding boolean expression guards against the nil case.
            union_type.types().any(|t| !matches!(t, LuaType::Nil))
                && union_type
                    .types()
                    .filter(|t| !matches!(t, LuaType::Nil))
                    .all(|t| {
                        allows_nil_safe_expr_undefined_field_suppression(
                            semantic_model,
                            t,
                            index_key,
                        )
                    })
        }
        _ => false,
    }
}

fn table_generic_supports_index_key(
    semantic_model: &SemanticModel,
    table_params: &[LuaType],
    index_key: &LuaIndexKey,
) -> bool {
    if table_params.len() != 2 {
        return false;
    }

    let key_type = &table_params[0];
    let access_key_type = match index_key {
        LuaIndexKey::Name(name) => LuaType::StringConst(SmolStr::new(name.get_name_text()).into()),
        LuaIndexKey::String(string) => {
            LuaType::StringConst(SmolStr::new(string.get_value()).into())
        }
        LuaIndexKey::Integer(_) | LuaIndexKey::Idx(_) => LuaType::Integer,
        LuaIndexKey::Expr(expr) => match semantic_model.infer_expr(expr.clone()) {
            Ok(typ) => typ,
            Err(_) => return false,
        },
    };

    check_type_compact(semantic_model.get_db(), key_type, &access_key_type).is_ok()
}

fn is_valid_global_path_table_member(
    semantic_model: &SemanticModel,
    index_expr: &LuaIndexExpr,
    key: &LuaMemberKey,
) -> bool {
    let Some(prefix_expr) = index_expr.get_prefix_expr() else {
        return false;
    };
    let Some(prefix_path) = global_expr_access_path(
        semantic_model.get_db(),
        semantic_model.get_file_id(),
        &prefix_expr,
    ) else {
        return false;
    };

    let db = semantic_model.get_db();
    let owner = LuaMemberOwner::GlobalPath(GlobalId::new(&prefix_path));
    let Some(member_item) = db.get_member_index().get_member_item(&owner, key) else {
        return false;
    };

    if member_item
        .resolve_type_with_realm_at_offset(
            db,
            &semantic_model.get_file_id(),
            index_expr.get_position(),
        )
        .is_ok()
    {
        return true;
    }

    resolve_decl_backed_global_path_member_type(
        db,
        member_item,
        &semantic_model.get_file_id(),
        key.clone(),
        Some(index_expr.get_position()),
    )
    .is_some()
}

fn global_expr_access_path(
    db: &DbIndex,
    file_id: FileId,
    expr: &LuaExpr,
) -> Option<smol_str::SmolStr> {
    if !expr_root_is_global(db, file_id, expr) {
        return None;
    }

    match expr {
        LuaExpr::NameExpr(name_expr) => name_expr.get_owner_access_path(),
        LuaExpr::IndexExpr(index_expr) => index_expr.get_owner_access_path(),
        _ => None,
    }
}

fn expr_root_is_global(db: &DbIndex, file_id: FileId, expr: &LuaExpr) -> bool {
    let Some(root_name) = expr_root_name(expr) else {
        return false;
    };

    let Some(decl_id) = db
        .get_reference_index()
        .get_var_reference_decl(&file_id, root_name.get_range())
    else {
        return true;
    };

    db.get_decl_index()
        .get_decl(&decl_id)
        .is_some_and(|decl| decl.is_global() || decl.is_module_scoped())
}

fn expr_root_name(expr: &LuaExpr) -> Option<glua_parser::LuaNameExpr> {
    match expr {
        LuaExpr::NameExpr(name_expr) => Some(name_expr.clone()),
        LuaExpr::IndexExpr(index_expr) => {
            let prefix_expr = index_expr.get_prefix_expr()?;
            expr_root_name(&prefix_expr)
        }
        _ => None,
    }
}

fn check_enum_is_param(
    semantic_model: &SemanticModel,
    prefix_typ: &LuaType,
    index_expr: &LuaIndexExpr,
) -> Option<()> {
    enum_variable_is_param(
        semantic_model.get_db(),
        &mut semantic_model.get_cache().borrow_mut(),
        index_expr,
        prefix_typ,
    )
}

fn get_keyof_keys(db: &DbIndex, alias_call: &LuaAliasCallType) -> Option<Vec<LuaType>> {
    if alias_call.get_call_kind() != LuaAliasCallKind::KeyOf {
        return None;
    }
    let source_operands = alias_call.get_operands().iter().collect::<Vec<_>>();
    if source_operands.len() != 1 {
        return None;
    }
    let members = get_keyof_members(db, &source_operands[0]).unwrap_or_default();
    let key_types = members
        .iter()
        .filter_map(|m| match &m.key {
            LuaMemberKey::Integer(i) => Some(LuaType::DocIntegerConst(*i)),
            LuaMemberKey::Name(s) => Some(LuaType::DocStringConst(s.clone())),
            _ => None,
        })
        .collect::<Vec<_>>();
    Some(key_types)
}

/// Check if this index expression is inside an if-body where the condition
/// guards the same field against nil (e.g., `if x.field ~= nil then ... end`
/// or `if x.field then ... end`).
fn is_nil_guarded_in_scope(
    index_expr: &LuaIndexExpr,
    is_weak_receiver: impl FnOnce() -> bool,
) -> bool {
    let normalized_target = normalize_colon_access(index_expr.syntax().text());
    let node_range = index_expr.syntax().text_range();
    let target_root_name = extract_root_identifier(&normalized_target);
    // A member being called fails before `or`/`and` can act on the call's result.
    let is_called = index_expr
        .get_parent::<LuaCallExpr>()
        .and_then(|call| call.get_prefix_expr())
        .is_some_and(|prefix| prefix.syntax() == index_expr.syntax());

    for ancestor in index_expr.syntax().ancestors() {
        match ancestor.kind().into() {
            LuaSyntaxKind::IfStat => {
                if let Some(if_stat) = LuaIfStat::cast(ancestor) {
                    if let Some(condition_expr) = if_stat.get_condition_expr() {
                        let cond_range = condition_expr.get_range();
                        if cond_range.contains_range(node_range) {
                            // Field IS in the condition — it's a nil/truthy check itself.
                            // Suppress if the field is used as a truthy check (direct, or, and, not).
                            if is_truthy_check_in_condition(&condition_expr, &normalized_target) {
                                return true;
                            }
                        } else if if_stat
                            .get_block()
                            .is_some_and(|block| block.get_range().contains_range(node_range))
                        {
                            if condition_nil_guards_field(&condition_expr, &normalized_target) {
                                if let Some(root_name) = target_root_name
                                    && has_root_reassignment_before_usage(index_expr, root_name)
                                {
                                    break;
                                }
                                return true;
                            }
                        }
                    }
                }
                continue;
            }
            LuaSyntaxKind::ElseIfClauseStat => {
                if let Some(elseif_clause) = LuaElseIfClauseStat::cast(ancestor) {
                    if let Some(condition_expr) = elseif_clause.get_condition_expr() {
                        let cond_range = condition_expr.get_range();
                        if cond_range.contains_range(node_range) {
                            if is_truthy_check_in_condition(&condition_expr, &normalized_target) {
                                return true;
                            }
                        } else if condition_nil_guards_field(&condition_expr, &normalized_target) {
                            if let Some(root_name) = target_root_name
                                && has_root_reassignment_before_usage(index_expr, root_name)
                            {
                                break;
                            }
                            return true;
                        }
                    }
                }
                continue;
            }
            // `or` default pattern: `field or DEFAULT` — field is nil-checked by the or.
            LuaSyntaxKind::BinaryExpr => {
                if let Some(binary) = LuaBinaryExpr::cast(ancestor.clone()) {
                    let has_or = binary
                        .syntax()
                        .children_with_tokens()
                        .any(|child| child.kind() == LuaTokenKind::TkOr.into());
                    if has_or {
                        let exprs: Vec<LuaExpr> = binary
                            .syntax()
                            .children()
                            .filter_map(LuaExpr::cast)
                            .collect();
                        if let Some(first) = exprs.first() {
                            let first_range = first.get_range();
                            if !is_called && first_range.contains_range(node_range) {
                                return true;
                            }
                        }
                    }
                    let has_and = binary
                        .syntax()
                        .children_with_tokens()
                        .any(|child| child.kind() == LuaTokenKind::TkAnd.into());
                    if has_and {
                        // `field and expr` — field is being used as a guard
                        let exprs: Vec<LuaExpr> = binary
                            .syntax()
                            .children()
                            .filter_map(LuaExpr::cast)
                            .collect();
                        if let Some(first) = exprs.first() {
                            let first_range = first.get_range();
                            if !is_called && first_range.contains_range(node_range) {
                                return true;
                            }
                            // `obj.method and obj:method()` — the left operand
                            // already tested this same member for presence.
                            if is_positive_member_test(first, &normalized_target) {
                                return true;
                            }
                        }
                    }
                }
                continue;
            }
            LuaSyntaxKind::ClosureExpr | LuaSyntaxKind::FuncStat | LuaSyntaxKind::LocalFuncStat => {
                break;
            }
            _ => {}
        }
    }

    // Pattern: local assignment followed by nil-check of the assigned variable.
    // e.g., `local x = obj.field; if x then ...`
    if is_local_assign_with_nil_check(index_expr, is_weak_receiver) {
        return true;
    }

    // Pattern: early return guard — a preceding `if not field then return end`
    // e.g., `if not obj.field then return end; ... obj.field`
    if is_guarded_by_early_return(index_expr, &normalized_target) {
        return true;
    }

    false
}

fn extract_root_identifier(field_text: &str) -> Option<&str> {
    let root = field_text
        .split(|c: char| !c.is_alphanumeric() && c != '_')
        .next()?;
    if root.is_empty() {
        return None;
    }

    Some(root)
}

fn has_root_reassignment_before_usage(index_expr: &LuaIndexExpr, root_name: &str) -> bool {
    let containing_stat = match index_expr.syntax().ancestors().find(|n| {
        let k: LuaSyntaxKind = n.kind().into();
        matches!(
            k,
            LuaSyntaxKind::LocalStat
                | LuaSyntaxKind::AssignStat
                | LuaSyntaxKind::CallExprStat
                | LuaSyntaxKind::IfStat
                | LuaSyntaxKind::ReturnStat
        )
    }) {
        Some(s) => s,
        None => return false,
    };

    let parent = match containing_stat.parent() {
        Some(p) => p,
        None => return false,
    };
    let stat_start = containing_stat.text_range().start();
    for child in parent.children() {
        if child.text_range().start() >= stat_start {
            break;
        }
        if node_reassigns_root_name(&child, root_name) {
            return true;
        }
    }

    false
}

fn node_reassigns_root_name(node: &LuaSyntaxNode, root_name: &str) -> bool {
    if let Some(assign_stat) = LuaAssignStat::cast(node.clone()) {
        let (vars, _) = assign_stat.get_var_and_expr_list();
        for var in vars {
            if let LuaVarExpr::NameExpr(name_expr) = var
                && name_expr.syntax().text().to_string().trim() == root_name
            {
                return true;
            }
        }
    }

    if let Some(local_stat) = LuaLocalStat::cast(node.clone()) {
        for local_name in local_stat.get_local_name_list() {
            if local_name.syntax().text().to_string().trim() == root_name {
                return true;
            }
        }
    }

    for child in node.children() {
        if node_reassigns_root_name(&child, root_name) {
            return true;
        }
    }

    false
}

/// Colon-access normalized to dot-access, so that `obj:Method` matches `obj.Method`.
/// Every colon is normalized: a chained path such as `obj:Get():Method` has more
/// than one.
fn normalize_colon_access(text: &str) -> String {
    text.replace(':', ".")
}

fn is_not_expr(unary: &LuaUnaryExpr) -> bool {
    unary
        .get_op_token()
        .is_some_and(|op| op.get_op() == UnaryOperator::OpNot)
}

/// Whether `expr` tests `field_text` itself for presence: the member read alone,
/// compared `~= nil`, or as an operand of `and`/`or`. A negation inverts the test,
/// and a mention in an unrelated call's arguments (`tostring(obj.x)`) does not test
/// anything, so neither vouches for the member.
fn is_positive_member_test(expr: &LuaExpr, field_text: &str) -> bool {
    match expr {
        LuaExpr::IndexExpr(_) => is_member_path(expr, field_text),
        LuaExpr::ParenExpr(paren) => paren
            .get_expr()
            .is_some_and(|inner| is_positive_member_test(&inner, field_text)),
        LuaExpr::BinaryExpr(binary) => {
            let has_and_or = binary.syntax().children_with_tokens().any(|child| {
                let kind = child.kind();
                kind == LuaTokenKind::TkAnd.into() || kind == LuaTokenKind::TkOr.into()
            });
            if binary
                .get_op_token()
                .is_some_and(|op| op.get_op() == glua_parser::BinaryOperator::OpNe)
            {
                return binary.get_exprs().is_some_and(|(left, right)| {
                    [(&left, &right), (&right, &left)]
                        .into_iter()
                        .any(|(tested, other)| {
                            crate::compilation::analyzer::is_nil_literal_expr(other)
                                && is_member_path(tested, field_text)
                        })
                });
            }
            has_and_or
                && binary
                    .syntax()
                    .children()
                    .filter_map(LuaExpr::cast)
                    .any(|operand| is_positive_member_test(&operand, field_text))
        }
        _ => false,
    }
}

/// Whether `expr` reads `field_text` itself, parentheses aside.
fn is_member_path(expr: &LuaExpr, field_text: &str) -> bool {
    match expr {
        LuaExpr::IndexExpr(idx) => normalize_colon_access(idx.syntax().text()) == field_text,
        LuaExpr::ParenExpr(paren) => paren
            .get_expr()
            .is_some_and(|inner| is_member_path(&inner, field_text)),
        _ => false,
    }
}

/// Check if a field is being used as a direct truthy/nil check in a condition.
/// Handles: `field`, `field or other`, `field and other`, `a or field`,
/// `field ~= nil`, and predicate calls taking the field.
fn is_truthy_check_in_condition(condition: &LuaExpr, field_text: &str) -> bool {
    match condition {
        LuaExpr::IndexExpr(idx) => normalize_colon_access(idx.syntax().text()) == field_text,
        LuaExpr::BinaryExpr(binary) => {
            let has_and_or = binary.syntax().children_with_tokens().any(|child| {
                let kind = child.kind();
                kind == LuaTokenKind::TkAnd.into() || kind == LuaTokenKind::TkOr.into()
            });
            if has_and_or {
                for expr in binary.syntax().children().filter_map(LuaExpr::cast) {
                    if is_truthy_check_in_condition(&expr, field_text) {
                        return true;
                    }
                }
            }
            let has_eq_ne = binary.syntax().children_with_tokens().any(|child| {
                let kind = child.kind();
                kind == LuaTokenKind::TkEq.into() || kind == LuaTokenKind::TkNe.into()
            });
            if has_eq_ne {
                let exprs: Vec<LuaExpr> = binary
                    .syntax()
                    .children()
                    .filter_map(LuaExpr::cast)
                    .collect();
                if exprs.len() == 2 {
                    let lhs = exprs[0].syntax().text().to_string();
                    let rhs = exprs[1].syntax().text().to_string();
                    if (normalize_colon_access(&lhs) == field_text && rhs.trim() == "nil")
                        || (normalize_colon_access(&rhs) == field_text && lhs.trim() == "nil")
                    {
                        return true;
                    }
                    // Also check if the field is nested inside either side,
                    // e.g., `type(obj.field) == "table"` — field is inside the call.
                    for expr in &exprs {
                        if is_truthy_check_in_condition(expr, field_text) {
                            return true;
                        }
                    }
                }
            }
            false
        }
        LuaExpr::UnaryExpr(unary) => {
            if is_not_expr(unary) {
                return false;
            }
            for child in unary.syntax().children().filter_map(LuaExpr::cast) {
                if is_truthy_check_in_condition(&child, field_text) {
                    return true;
                }
            }
            false
        }
        LuaExpr::ParenExpr(paren) => {
            if let Some(inner) = paren.get_expr() {
                is_truthy_check_in_condition(&inner, field_text)
            } else {
                false
            }
        }
        LuaExpr::CallExpr(call) => {
            if let Some(args) = call.get_args_list() {
                for arg in args.get_args() {
                    if is_truthy_check_in_condition(&arg, field_text) {
                        return true;
                    }
                }
            }
            false
        }
        _ => false,
    }
}

/// Check if a condition expression guards a field against nil.
/// Handles: `field ~= nil`, `field` (truthy), predicate calls, and compound `and` conditions.
fn condition_nil_guards_field(condition: &LuaExpr, field_text: &str) -> bool {
    match condition {
        LuaExpr::BinaryExpr(binary) => {
            let has_ne_nil = binary
                .syntax()
                .children_with_tokens()
                .any(|child| child.kind() == LuaTokenKind::TkNe.into());
            if has_ne_nil {
                let exprs: Vec<LuaExpr> = binary
                    .syntax()
                    .children()
                    .filter_map(LuaExpr::cast)
                    .collect();
                if exprs.len() == 2 {
                    let lhs_text = exprs[0].syntax().text().to_string();
                    let rhs_text = exprs[1].syntax().text().to_string();
                    if (lhs_text == field_text && rhs_text.trim() == "nil")
                        || (rhs_text == field_text && lhs_text.trim() == "nil")
                    {
                        return true;
                    }
                }
            }
            let has_and = binary
                .syntax()
                .children_with_tokens()
                .any(|child| child.kind() == LuaTokenKind::TkAnd.into());
            if has_and {
                let exprs: Vec<LuaExpr> = binary
                    .syntax()
                    .children()
                    .filter_map(LuaExpr::cast)
                    .collect();
                for expr in &exprs {
                    if condition_nil_guards_field(expr, field_text) {
                        return true;
                    }
                }
            }
            // For == or ~= comparisons, check if the field is nested inside a function call
            // on either side of the comparison, e.g. `string.sub(data.text, 1, 1) == "#"`
            // guards data.text (the call would have errored if data.text was nil).
            // Do NOT match direct field operands here — `field == "x"` does not guarantee
            // the field is non-nil in the body (nil ~= "x" is true in Lua).
            let has_eq_ne = binary.syntax().children_with_tokens().any(|child| {
                let k = child.kind();
                k == LuaTokenKind::TkEq.into() || k == LuaTokenKind::TkNe.into()
            });
            if has_eq_ne {
                let exprs: Vec<LuaExpr> = binary
                    .syntax()
                    .children()
                    .filter_map(LuaExpr::cast)
                    .collect();
                for expr in &exprs {
                    if let LuaExpr::CallExpr(call) = expr {
                        if let Some(args) = call.get_args_list() {
                            for arg in args.get_args() {
                                if condition_nil_guards_field(&arg, field_text) {
                                    return true;
                                }
                            }
                        }
                    }
                }
            }
            false
        }
        LuaExpr::IndexExpr(idx) => normalize_colon_access(idx.syntax().text()) == field_text,
        LuaExpr::ParenExpr(paren) => {
            if let Some(inner) = paren.get_expr() {
                condition_nil_guards_field(&inner, field_text)
            } else {
                false
            }
        }
        LuaExpr::CallExpr(call) => {
            if let Some(args) = call.get_args_list() {
                for arg in args.get_args() {
                    if condition_nil_guards_field(&arg, field_text) {
                        return true;
                    }
                }
            }
            false
        }
        LuaExpr::UnaryExpr(unary) => {
            // `not field` inverts the guard: the body runs when the field is absent.
            if is_not_expr(unary) {
                return false;
            }
            for child in unary.syntax().children().filter_map(LuaExpr::cast) {
                if condition_nil_guards_field(&child, field_text) {
                    return true;
                }
            }
            false
        }
        _ => false,
    }
}

/// Check if the field access is on the RHS of a local assignment, and the assigned
/// variable is nil-checked in a following sibling statement.
/// e.g., `local x = obj.field; if x then ...` or `local x = obj.field; if not x then return end`
fn is_local_assign_with_nil_check(
    index_expr: &LuaIndexExpr,
    is_weak_receiver: impl FnOnce() -> bool,
) -> bool {
    let local_stat = match index_expr.syntax().ancestors().find_map(LuaLocalStat::cast) {
        Some(s) => s,
        None => return false,
    };

    // The name the checked expression is bound to, which is the only one a
    // guard can speak for. `local a, b = 1, obj.field` binds `b`, not `a`.
    let Some(value_expr) = index_expr
        .syntax()
        .ancestors()
        .find(|node| node.parent().as_ref() == Some(local_stat.syntax()))
        .and_then(LuaExpr::cast)
    else {
        return false;
    };

    // The guard tests the bound value, so it only vouches for the member when the
    // member read *is* that value. `local x = obj.Missing(...)` binds the call's
    // result, and testing a result says nothing about whether the callee resolves.
    // An uncertain receiver is exempt: there the checker cannot claim the member is
    // missing in the first place.
    if value_expr.syntax() != index_expr.syntax() && !is_weak_receiver() {
        return false;
    }

    let Some(var_name) = local_stat
        .get_local_name_by_value(value_expr)
        .and_then(|name| name.get_name_token())
    else {
        return false;
    };
    let var_name = var_name.get_name_text();

    let local_stat_node = local_stat.syntax().clone();
    let parent = match local_stat_node.parent() {
        Some(p) => p,
        None => return false,
    };
    let mut found_self = false;
    let mut checked = 0;

    for sibling in parent.children() {
        if !found_self {
            if sibling == local_stat_node {
                found_self = true;
            }
            continue;
        }
        let kind: LuaSyntaxKind = sibling.kind().into();
        if !LuaStat::can_cast(kind) {
            continue;
        }
        checked += 1;
        if checked > 5 {
            break;
        }

        if kind == LuaSyntaxKind::IfStat {
            if let Some(if_stat) = LuaIfStat::cast(sibling.clone()) {
                if let Some(cond) = if_stat.get_condition_expr() {
                    if condition_references_var(&cond, var_name) {
                        return true;
                    }
                }
            }
        }
        // A rewritten variable no longer holds the member's value.
        if node_reassigns_root_name(&sibling, var_name) {
            break;
        }
    }

    false
}

/// Check if there is a preceding if-statement with an early return that guards the field.
/// e.g., `if not obj.field then return end; ... obj.field`
fn is_guarded_by_early_return(index_expr: &LuaIndexExpr, field_text: &str) -> bool {
    let containing_stat = match index_expr.syntax().ancestors().find(|n| {
        let k: LuaSyntaxKind = n.kind().into();
        matches!(
            k,
            LuaSyntaxKind::LocalStat
                | LuaSyntaxKind::AssignStat
                | LuaSyntaxKind::CallExprStat
                | LuaSyntaxKind::IfStat
                | LuaSyntaxKind::ReturnStat
        )
    }) {
        Some(s) => s,
        None => return false,
    };

    let parent = match containing_stat.parent() {
        Some(p) => p,
        None => return false,
    };
    let stat_range = containing_stat.text_range();

    for sibling in parent.children() {
        if sibling.text_range().start() >= stat_range.start() {
            break;
        }

        let kind: LuaSyntaxKind = sibling.kind().into();
        if kind != LuaSyntaxKind::IfStat {
            continue;
        }

        if let Some(if_stat) = LuaIfStat::cast(sibling) {
            if let Some(cond) = if_stat.get_condition_expr() {
                let cond_text_normalized = normalize_colon_access(cond.syntax().text());
                if !cond_text_contains_field_exact(&cond_text_normalized, field_text) {
                    continue;
                }
                if if_body_has_return(&if_stat) {
                    return true;
                }
            }
        }
    }

    false
}

/// Check if a condition text contains a field access expression with proper word boundaries.
/// Avoids false positives where `obj.a` would match inside `obj.aa`.
fn cond_text_contains_field_exact(cond_text: &str, field_text: &str) -> bool {
    let bytes = cond_text.as_bytes();
    let field_len = field_text.len();
    if field_len == 0 {
        return false;
    }
    let mut start = 0;
    while let Some(pos) = cond_text[start..].find(field_text) {
        let abs_pos = start + pos;
        let before_ok = abs_pos == 0 || {
            let c = bytes[abs_pos - 1] as char;
            !c.is_alphanumeric() && c != '_'
        };
        let after_ok = abs_pos + field_len >= bytes.len() || {
            let c = bytes[abs_pos + field_len] as char;
            !c.is_alphanumeric() && c != '_'
        };
        if before_ok && after_ok {
            return true;
        }
        start = abs_pos + 1;
    }
    false
}

/// Whether a condition reads the named variable. Only a name reference counts:
/// `cfg.mode` reads `cfg`, not a local called `mode`.
fn condition_references_var(condition: &LuaExpr, var_name: &str) -> bool {
    condition.descendants::<LuaNameExpr>().any(|name_expr| {
        name_expr
            .get_name_text()
            .is_some_and(|name| name == var_name)
    })
}

fn if_body_has_return(if_stat: &LuaIfStat) -> bool {
    if let Some(block) = if_stat.get_block() {
        for child in block.syntax().children() {
            let kind: LuaSyntaxKind = child.kind().into();
            if kind == LuaSyntaxKind::ReturnStat {
                return true;
            }
        }
    }
    false
}

/// A table whose type can name none of its fields: a literal with no members
/// and no dynamic fields at all, or a positional literal, whose type holds only
/// its elements.
fn is_shapeless_table(db: &DbIndex, typ: &LuaType) -> bool {
    // A composite of literals is shapeless only when every component is — a
    // single shaped arm means the value can carry the field concretely.
    match typ {
        LuaType::Union(union) => {
            return union
                .types()
                .all(|t| t.is_nil() || is_shapeless_table(db, t));
        }
        LuaType::MergedTable(merged) => {
            return merged.get_types().iter().all(|t| is_shapeless_table(db, t));
        }
        LuaType::MultiLineUnion(union) => {
            return union
                .get_unions()
                .iter()
                .all(|(t, _)| is_shapeless_table(db, t));
        }
        LuaType::Tuple(tuple) => return tuple.is_infer_resolve(),
        _ => {}
    }

    let LuaType::TableConst(table_range) = typ else {
        return false;
    };

    db.get_member_index()
        .get_members(&crate::LuaMemberOwner::Element(table_range.clone()))
        .is_none_or(|members| members.is_empty())
        && db
            .get_dynamic_field_index()
            .get_fields(&crate::canonical_dynamic_field_owner(
                db,
                crate::DynamicFieldOwner::Table(table_range.clone()),
            ))
            .is_none_or(|fields| fields.is_empty())
}

fn is_dynamic_field(
    db: &DbIndex,
    emmyrc: &crate::Emmyrc,
    file_id: crate::FileId,
    prefix_typ: &LuaType,
    field_name: &SmolStr,
) -> bool {
    if !emmyrc.gmod.enabled || !emmyrc.gmod.infer_dynamic_fields {
        return false;
    }

    let index = db.get_dynamic_field_index();

    let file_scope = (!emmyrc.gmod.dynamic_fields_global).then_some(file_id);
    has_dynamic_field_for_type(db, index, prefix_typ, field_name, file_scope)
}

/// Enum members are finite and known, so nil-guard suppression should not
/// apply to them.
fn is_enum_type(db: &DbIndex, typ: &LuaType) -> bool {
    match typ {
        LuaType::Ref(id) | LuaType::Def(id) => db
            .get_type_index()
            .get_type_decl(id)
            .is_some_and(|decl| decl.is_enum()),
        _ => false,
    }
}

fn has_dynamic_field_for_type(
    db: &DbIndex,
    index: &crate::DynamicFieldIndex,
    typ: &LuaType,
    field_name: &SmolStr,
    file_scope: Option<crate::FileId>,
) -> bool {
    let mut visited = rustc_hash::FxHashSet::default();
    has_dynamic_field_for_type_inner(db, index, typ, field_name, file_scope, false, &mut visited)
}

fn has_dynamic_field_for_type_inner(
    db: &DbIndex,
    index: &crate::DynamicFieldIndex,
    typ: &LuaType,
    field_name: &SmolStr,
    file_scope: Option<crate::FileId>,
    direct_only: bool,
    visited: &mut rustc_hash::FxHashSet<LuaType>,
) -> bool {
    if !visited.insert(typ.clone()) {
        return false;
    }
    match typ {
        LuaType::Ref(id) | LuaType::Def(id) => {
            let owner = crate::DynamicFieldOwner::Type(id.clone());
            if index.has_diagnostic_field(&owner, field_name, file_scope, direct_only)
                || owner_wildcard_covers_any_field(db, &owner, file_scope)
            {
                return true;
            }
            // Walk parent types: dynamic fields written on a parent class
            // (e.g. base_glide_car) are visible on its child classes (e.g.
            // base_glide_motorcycle), but not those its other children's writes
            // put on it.
            let mut super_types = Vec::new();
            id.collect_super_types(db, &mut super_types);
            super_types.iter().any(|super_type| {
                if let LuaType::Ref(super_id) | LuaType::Def(super_id) = super_type {
                    let owner = crate::DynamicFieldOwner::Type(super_id.clone());
                    index.has_diagnostic_field(&owner, field_name, file_scope, true)
                        || owner_wildcard_covers_any_field(db, &owner, file_scope)
                } else {
                    false
                }
            })
        }
        LuaType::TableConst(table_range) => {
            let owner = crate::canonical_dynamic_field_owner(
                db,
                crate::DynamicFieldOwner::Table(table_range.clone()),
            );
            index.has_diagnostic_field(&owner, field_name, file_scope, direct_only)
                || owner_wildcard_covers_any_field(db, &owner, file_scope)
        }
        // A table one call made, or a copy of one, has its own writes and
        // those into the table it was made from, not those into the other
        // tables made from it.
        LuaType::Instance(instance) if instance.get_kind() != crate::LuaInstanceKind::Shared => {
            let owner = crate::canonical_dynamic_field_owner(
                db,
                crate::DynamicFieldOwner::Table(instance.get_range().clone()),
            );
            index.has_diagnostic_field(&owner, field_name, file_scope, false)
                || owner_wildcard_covers_any_field(db, &owner, file_scope)
                || has_dynamic_field_for_type_inner(
                    db,
                    index,
                    instance.get_base(),
                    field_name,
                    file_scope,
                    true,
                    visited,
                )
        }
        LuaType::Instance(instance) => has_dynamic_field_for_type_inner(
            db,
            index,
            instance.get_base(),
            field_name,
            file_scope,
            direct_only,
            visited,
        ),
        LuaType::TableOf(inner) => has_dynamic_field_for_type_inner(
            db,
            index,
            inner,
            field_name,
            file_scope,
            direct_only,
            visited,
        ),
        LuaType::Union(union_type) => union_type.types().any(|t| {
            has_dynamic_field_for_type_inner(
                db,
                index,
                t,
                field_name,
                file_scope,
                direct_only,
                visited,
            )
        }),
        LuaType::MergedTable(merged) => merged.get_types().iter().any(|t| {
            has_dynamic_field_for_type_inner(
                db,
                index,
                t,
                field_name,
                file_scope,
                direct_only,
                visited,
            )
        }),
        LuaType::MultiLineUnion(union) => union.get_unions().iter().any(|(t, _)| {
            has_dynamic_field_for_type_inner(
                db,
                index,
                t,
                field_name,
                file_scope,
                direct_only,
                visited,
            )
        }),
        _ => false,
    }
}

/// Whether a wildcard assignment on `owner` should vouch for an arbitrary field
/// name. Two shapes qualify: a mixed table that already has named dynamic fields
/// (the wildcard extends a known shape), and a pure computed-key registry where
/// the wildcard is the only information there is.
fn owner_wildcard_covers_any_field(
    db: &DbIndex,
    owner: &crate::DynamicFieldOwner,
    file_scope: Option<crate::FileId>,
) -> bool {
    let index = db.get_dynamic_field_index();
    index.has_wildcard_definitions_in_scope(owner, file_scope)
        && (index
            .get_fields(owner)
            .is_some_and(|fields| !fields.is_empty())
            || crate::is_pure_wildcard_registry(db, owner))
}

/// The constraint a call-site string template stood in for when `typ` is the
/// class generated from it and nothing defines that name.
fn placeholder_constraint(db: &DbIndex, typ: &LuaType) -> Option<LuaType> {
    let LuaType::Ref(id) = typ else {
        return None;
    };
    let type_index = db.get_type_index();
    if type_index.has_non_auto_declaration(id) {
        return None;
    }
    type_index.get_super_types_iter(id)?.next().cloned()
}

#[cfg(test)]
mod tests {
    use super::{DiagnosticCode, LuaType, owner_wildcard_covers_any_field, valid_member_cache_key};
    use crate::{DbIndex, VirtualWorkspace};
    use glua_parser::{LuaAstNode, LuaIndexExpr};
    use lsp_types::NumberOrString;
    use tokio_util::sync::CancellationToken;

    #[test]
    fn review_122_diagnostic_wildcard_respects_the_installer_scope() {
        let mut db = DbIndex::new();
        let owner = crate::DynamicFieldOwner::GlobalPath(crate::GlobalId::new("Registry"));
        let site = crate::InFiled::new(
            crate::FileId::new(1),
            rowan::TextRange::new(0.into(), 1.into()),
        );
        db.get_dynamic_field_index_mut().set_installed_site(
            &site,
            crate::InstalledSiteRecord {
                bindings: Vec::new(),
                open_owners: vec![owner.clone()],
            },
        );
        assert!(owner_wildcard_covers_any_field(&db, &owner, None));
        assert!(owner_wildcard_covers_any_field(
            &db,
            &owner,
            Some(site.file_id)
        ));
        assert!(!owner_wildcard_covers_any_field(
            &db,
            &owner,
            Some(crate::FileId::new(2))
        ));
    }

    #[test]
    fn review_122_diagnostic_named_field_respects_the_installer_scope() {
        let mut db = DbIndex::new();
        let ty = crate::LuaTypeDeclId::global("Registry");
        let owner = crate::DynamicFieldOwner::Type(ty.clone());
        let range = rowan::TextRange::new(0.into(), 1.into());
        let caller = crate::FileId::new(1);
        let definition_file = crate::FileId::new(2);
        let outside = crate::FileId::new(3);
        let site = crate::InFiled::new(caller, range);
        let definition = crate::InFiled::new(definition_file, range);
        let index = db.get_dynamic_field_index_mut();
        index.set_installed_site(
            &site,
            crate::InstalledSiteRecord {
                bindings: vec![crate::InstalledBinding {
                    owner: owner.clone(),
                    field_name: "Siren".into(),
                    signature_id: crate::LuaSignatureId::new(definition_file, 0.into()),
                    write_ordinal: 0,
                    definition: definition.clone(),
                    rhs: None,
                    rhs_access: crate::InstalledRhsAccess::Whole,
                    rhs_unknown: false,
                    prior_element: None,
                    conditional: false,
                    deferred: false,
                    fallback: false,
                    forwarding: Vec::new(),
                }],
                open_owners: Vec::new(),
            },
        );
        index.add_field(&definition, owner.clone(), "Legacy".into(), range);
        let index = db.get_dynamic_field_index();
        let receiver = LuaType::Ref(ty);
        let available = |field: &str, file| {
            super::has_dynamic_field_for_type(&db, index, &receiver, &field.into(), file)
        };
        assert!(available("Siren", None));
        assert!(available("Siren", Some(caller)));
        assert!(!available("Siren", Some(definition_file)));
        assert!(!available("Siren", Some(outside)));
        assert!(available("Legacy", Some(outside)));
        assert!(!index.has_diagnostic_field(&owner, "Siren", Some(outside), true));
    }

    #[test]
    fn valid_member_cache_key_should_reject_uncacheable_prefixes() {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def("local _probe = t.wanted");
        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");
        let index_key = semantic_model
            .get_root()
            .descendants::<LuaIndexExpr>()
            .next()
            .expect("expected index expression")
            .get_index_key()
            .expect("expected index key");

        for prefix in [
            LuaType::Unknown,
            LuaType::Any,
            LuaType::Table,
            LuaType::Never,
        ] {
            assert!(
                valid_member_cache_key(
                    &semantic_model,
                    &prefix,
                    &index_key,
                    DiagnosticCode::UndefinedField,
                )
                .is_none(),
                "uncacheable prefix {prefix:?} must not produce a member cache key",
            );
        }

        let read_key = valid_member_cache_key(
            &semantic_model,
            &LuaType::String,
            &index_key,
            DiagnosticCode::UndefinedField,
        )
        .expect("string prefix must be cacheable");
        let inject_key = valid_member_cache_key(
            &semantic_model,
            &LuaType::String,
            &index_key,
            DiagnosticCode::InjectField,
        )
        .expect("string prefix must be cacheable");
        assert_ne!(
            read_key, inject_key,
            "read and inject checks must not share a member cache entry",
        );
    }

    #[test]
    fn poisoned_unknown_entry_should_not_validate_missing_member() {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def(
            r#"
            ---@class D2Has
            ---@field wanted string

            ---@class D2Lacks
            ---@field other string

            ---@type any
            local u
            ---@type D2Has
            local has
            ---@type D2Lacks
            local lacks

            local _poison = u.wanted
            local _ok = has.wanted
            local _bad = lacks.wanted
            "#,
        );
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::UndefinedField);
        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedField.get_name().to_string(),
        ));
        let field_diagnostics = diagnostics
            .into_iter()
            .filter(|diagnostic| diagnostic.code == code)
            .collect::<Vec<_>>();

        assert_eq!(
            field_diagnostics.len(),
            1,
            "expected only lacks.wanted, got {field_diagnostics:?}",
        );
        assert!(
            field_diagnostics[0].message.contains("`wanted`"),
            "expected missing-field diagnostic for lacks.wanted, got {:?}",
            field_diagnostics[0].message,
        );
    }
}
