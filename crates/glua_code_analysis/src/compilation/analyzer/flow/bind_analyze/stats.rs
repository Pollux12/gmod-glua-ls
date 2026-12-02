use glua_parser::{
    BinaryOperator, LuaAssignStat, LuaAst, LuaAstNode, LuaBlock, LuaBreakStat, LuaCallArgList,
    LuaCallExprStat, LuaDoStat, LuaExpr, LuaForRangeStat, LuaForStat, LuaFuncStat, LuaGotoStat,
    LuaIfStat, LuaIndexExpr, LuaIndexKey, LuaLabelStat, LuaLiteralToken, LuaLocalStat,
    LuaRepeatStat, LuaReturnStat, LuaSyntaxId, LuaVarExpr, LuaWhileStat, NumberResult, PathTrait,
    UnaryOperator,
};

use crate::{
    AnalyzeError, AssignVarHint, AssignmentFlowInfo, AssignmentNameTarget, BranchLabelInfo,
    DiagnosticCode, FlowId, FlowNodeKind, LuaDeclId, analysis_stack_exhausted,
    compilation::analyzer::flow::{
        bind_analyze::{
            bind_block, bind_each_child, bind_node,
            exprs::{bind_condition_expr, bind_expr},
            finish_flow_label,
        },
        binder::FlowBinder,
    },
};

pub fn bind_local_stat(
    binder: &mut FlowBinder,
    local_stat: LuaLocalStat,
    mut current: FlowId,
) -> FlowId {
    let local_names = local_stat.get_local_name_list().collect::<Vec<_>>();
    let values = local_stat.get_value_exprs().collect::<Vec<_>>();
    let min_len = local_names.len().min(values.len());
    for i in 0..min_len {
        let name = &local_names[i];
        let value = &values[i];
        let decl_id = LuaDeclId::new(binder.file_id, name.get_position());
        if matches!(
            value,
            LuaExpr::NameExpr(_) | LuaExpr::IndexExpr(_) | LuaExpr::ParenExpr(_)
        ) {
            binder.alias_initializers.insert(decl_id, value.clone());
            if let Some(token) = name.get_name_token() {
                binder.record_local_alias(token.get_name_text(), value);
            }
        }
        if matches!(value, LuaExpr::CallExpr(_)) {
            binder.call_initializers.insert(decl_id, value.clone());
        }
        if !check_local_immutable(binder, decl_id) {
            continue;
        }
        if condition_rereads(value) {
            binder.decl_bind_expr_ref.insert(decl_id, value.to_ptr());
            binder.decl_bind_expr_nodes.insert(decl_id, value.clone());
        }
    }

    for value in values {
        // If there are more values than names, we still need to bind the values
        binder.bind_syntax_node(value.get_syntax_id(), current);
        current = bind_top_level_expr(binder, value.clone(), current);
    }

    let local_flow_id = binder.create_decl(local_stat.get_position());
    binder.add_antecedent(local_flow_id, current);
    local_flow_id
}

fn check_local_immutable(binder: &mut FlowBinder, decl_id: LuaDeclId) -> bool {
    let Some(decl_ref) = binder
        .db
        .get_reference_index()
        .get_decl_references(&binder.file_id, &decl_id)
    else {
        return true;
    };

    !decl_ref.mutable
}

/// Whether a condition reading a local declared with `value_expr` narrows as
/// `value_expr` itself does: a comparison, or a call such as `type(x)` or `IsValid(x)`.
fn condition_rereads(value_expr: &LuaExpr) -> bool {
    match value_expr {
        LuaExpr::BinaryExpr(binary_expr) => binary_expr
            .get_op_token()
            .is_some_and(|op| matches!(op.get_op(), BinaryOperator::OpEq | BinaryOperator::OpNe)),
        LuaExpr::CallExpr(_) => true,
        _ => false,
    }
}

pub fn bind_assign_stat(
    binder: &mut FlowBinder,
    assign_stat: LuaAssignStat,
    mut current: FlowId,
) -> FlowId {
    let (vars, values) = assign_stat.get_var_and_expr_list();
    // First bind the right-hand side expressions
    for expr in &values {
        current = bind_top_level_expr(binder, expr.clone(), current);
    }

    let mut has_name = false;
    let mut has_index = false;
    for var in &vars {
        match var {
            LuaVarExpr::NameExpr(name_expr) => {
                has_name = true;
                // Record the assigned name as narrowable.
                match name_expr.get_name_text() {
                    Some(name) => binder.record_narrowable_name(&name),
                    None => binder.mark_opaque_name_target(),
                }
            }
            LuaVarExpr::IndexExpr(index_expr) => {
                has_index = true;
                // Record the assigned index path as narrowable. The full path
                // set is also captured in AssignmentFlowInfo; recording here keeps
                // the file-wide capability authoritative. A computed/dynamic key
                // (e.g. `t[expr]`) cannot be reduced to a stable path key that
                // matches the query side, so mark the index space opaque to stay
                // sound.
                match index_expr.get_access_path() {
                    Some(path) if !index_key_is_dynamic(index_expr) => {
                        binder.record_narrowable_index_path(index_expr, &path)
                    }
                    _ => binder.mark_opaque_index_target(),
                }
            }
        }
        if let Some(ast) = LuaAst::cast(var.syntax().clone()) {
            bind_node(binder, ast, current);
        }
    }

    let hint = match (has_name, has_index) {
        (true, false) => AssignVarHint::NameOnly,
        (false, true) => AssignVarHint::IndexOnly,
        _ => AssignVarHint::Mixed,
    };
    let assignment_flow_info = collect_assignment_flow_info(binder, &vars);
    let assignment_kind = FlowNodeKind::Assignment(assign_stat.to_ptr(), hint);
    let flow_id = binder.create_node(assignment_kind);
    binder.set_assignment_flow_info(flow_id, assignment_flow_info);
    binder.add_antecedent(flow_id, current);

    flow_id
}

/// Whether an index expression uses a dynamic/computed key (`t[expr]`) rather
/// than a static name/integer. Dynamic keys cannot be reduced to a stable path
/// key that matches the query side, so the narrowing-capability index set must
/// treat them as opaque.
pub(crate) fn index_key_is_dynamic(index_expr: &LuaIndexExpr) -> bool {
    matches!(index_expr.get_index_key(), Some(LuaIndexKey::Expr(_)))
}

fn collect_assignment_flow_info(binder: &FlowBinder, vars: &[LuaVarExpr]) -> AssignmentFlowInfo {
    let mut info = AssignmentFlowInfo::default();
    for (target_idx, var) in vars.iter().enumerate() {
        if let LuaVarExpr::NameExpr(name_expr) = var {
            if let Some(decl_id) = binder
                .db
                .get_reference_index()
                .get_var_reference_decl(&binder.file_id, name_expr.get_range())
                && let Ok(target_idx) = u16::try_from(target_idx)
            {
                info.name_targets.push(AssignmentNameTarget {
                    decl_id,
                    target_idx,
                });
            }
            continue;
        }
        let LuaVarExpr::IndexExpr(index_expr) = var else {
            continue;
        };

        match index_expr.get_access_path() {
            Some(path) => push_assignment_index_path(binder, &mut info, index_expr, path),
            None => info.has_unknown_index_target = true,
        }

        if is_collection_append_write(index_expr) {
            let Some(prefix_expr) = index_expr.get_prefix_expr() else {
                info.has_unknown_index_target = true;
                continue;
            };
            match expr_access_path(&prefix_expr) {
                Some(path) => push_assignment_index_path(binder, &mut info, index_expr, path),
                None => info.has_unknown_index_target = true,
            }
        }
    }
    info
}

/// Adds the path `index_expr` writes, and its spelling from the binding its
/// root aliases.
fn push_assignment_index_path(
    binder: &FlowBinder,
    info: &mut AssignmentFlowInfo,
    index_expr: &LuaIndexExpr,
    path: smol_str::SmolStr,
) {
    let aliased = binder.aliased_index_path(index_expr, &path);
    for path in std::iter::once(path.to_string()).chain(aliased) {
        let path = crate::db_index::intern_smol_str(&path);
        if !info.index_paths.contains(&path) {
            info.index_paths.push(path);
        }
    }
}

fn is_collection_append_write(index_expr: &LuaIndexExpr) -> bool {
    let Some(prefix_expr) = index_expr.get_prefix_expr() else {
        return false;
    };
    let Some(prefix_path) = expr_access_path(&prefix_expr) else {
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
    expr_access_path(&len_expr).is_some_and(|len_path| len_path == prefix_path)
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

pub fn bind_call_expr_stat(
    binder: &mut FlowBinder,
    call_expr_stat: LuaCallExprStat,
    current: FlowId,
) -> FlowId {
    let call_expr = match call_expr_stat.get_call_expr() {
        Some(expr) => expr,
        None => return current, // If there's no call expression, just return the current flow
    };

    if call_expr.is_assert() {
        let Some(arg_list) = call_expr.get_args_list() else {
            return current; // If there's no argument list, just return the current flow
        };

        bind_assert_stat(binder, arg_list, current)
    } else if crate::calls_intrinsic_error(binder.db, binder.file_id, &call_expr) {
        if let Some(ast) = LuaAst::cast(call_expr.syntax().clone()) {
            bind_each_child(binder, ast, current);
        }
        let return_flow_id = binder.create_return();
        binder.add_antecedent(return_flow_id, current);
        return_flow_id
    } else {
        if let Some(ast) = LuaAst::cast(call_expr.syntax().clone()) {
            bind_each_child(binder, ast, current);
        }
        let flow_id = binder.create_node(FlowNodeKind::Call(call_expr.to_ptr()));
        binder.add_antecedent(flow_id, current);
        flow_id
    }
}

fn bind_assert_stat(binder: &mut FlowBinder, arg_list: LuaCallArgList, current: FlowId) -> FlowId {
    let false_target = binder.unreachable;

    let mut pre_arg = current;
    for arg in arg_list.get_args() {
        let pre_next_arg = binder.create_condition_label(pre_arg);
        bind_condition_expr(binder, arg, pre_arg, pre_next_arg, false_target);
        pre_arg = finish_flow_label(binder, pre_next_arg, pre_arg);
    }

    pre_arg
}

pub fn bind_label_stat(
    binder: &mut FlowBinder,
    label_stat: LuaLabelStat,
    current: FlowId,
) -> FlowId {
    let Some(label_name_token) = label_stat.get_label_name_token() else {
        return current; // If there's no label token, just return the current flow
    };
    let label_name = label_name_token.get_name_text();
    let Some(block) = label_stat.get_parent::<LuaBlock>() else {
        return current;
    };
    let name_label = binder.create_name_label(
        label_name,
        LuaSyntaxId::from_node(block.syntax()),
        label_stat.get_position(),
    );
    binder.add_antecedent(name_label, current);

    name_label
}

pub fn bind_break_stat(
    binder: &mut FlowBinder,
    break_stat: LuaBreakStat,
    current: FlowId,
) -> FlowId {
    let break_flow_id = binder.create_break();
    if let Some(loop_flow) = binder.get_flow(binder.loop_label)
        && loop_flow.kind.is_unreachable()
    {
        // report a error if we are trying to break outside a loop
        binder.report_error(AnalyzeError::new(
            DiagnosticCode::SyntaxError,
            "Break outside loop",
            break_stat.get_range(),
        ));
        return current;
    }

    binder.add_antecedent(break_flow_id, current);
    // The carried state is live at the loop exit (break) or at the repeat condition (continue);
    // the Break node only ends the body. A `continue` in a while or for loop returns to the head.
    let target = if break_stat.is_continue() {
        binder.continue_target_label
    } else {
        binder.break_target_label
    };
    binder.add_antecedent(target, current);
    break_flow_id
}

/// Ends the flow at a `goto`; its label is joined once every label is bound,
/// see [`check_goto_label`](super::check_goto_label).
pub fn bind_goto_stat(binder: &mut FlowBinder, goto_stat: LuaGotoStat, current: FlowId) -> FlowId {
    let Some(label_token) = goto_stat.get_label_name_token() else {
        return current; // If there's no label token, just return the current flow
    };

    let label_name = label_token.get_name_text();
    let return_flow_id = binder.create_return();
    binder.cache_goto_flow(label_token.clone(), label_name, current);
    binder.add_antecedent(return_flow_id, current);
    return_flow_id
}

pub fn bind_return_stat(
    binder: &mut FlowBinder,
    return_stat: LuaReturnStat,
    mut current: FlowId,
) -> FlowId {
    // If there are expressions in the return statement, bind them
    for expr in return_stat.get_expr_list() {
        current = bind_top_level_expr(binder, expr.clone(), current);
    }

    binder.bind_syntax_node(return_stat.get_syntax_id(), current);

    // Return statements are typically used to exit a function
    // We can treat them as a flow node that indicates the end of the current flow
    let return_flow_id = binder.create_return();
    binder.add_antecedent(return_flow_id, current);

    return_flow_id
}

fn bind_top_level_expr(binder: &mut FlowBinder, expr: LuaExpr, current: FlowId) -> FlowId {
    // Crash-safety guard (not a budget): skip the subtree when the stack
    // reserve is exhausted, before creating any flow nodes for it.
    if analysis_stack_exhausted() {
        return current;
    }
    bind_expr(binder, expr.clone(), current);

    let Some(call_expr) = unwrap_top_level_call_expr(&expr) else {
        return current;
    };

    let flow_id = binder.create_node(FlowNodeKind::Call(call_expr.to_ptr()));
    binder.add_antecedent(flow_id, current);
    flow_id
}

fn unwrap_top_level_call_expr(expr: &LuaExpr) -> Option<glua_parser::LuaCallExpr> {
    match expr {
        LuaExpr::CallExpr(call_expr) => Some(call_expr.clone()),
        LuaExpr::ParenExpr(paren_expr) => unwrap_top_level_call_expr(&paren_expr.get_expr()?),
        _ => None,
    }
}

pub fn bind_do_stat(binder: &mut FlowBinder, do_stat: LuaDoStat, mut current: FlowId) -> FlowId {
    // Do statements are typically used for blocks of code
    // We can treat them as a block and bind their contents
    if let Some(do_block) = do_stat.get_block() {
        current = bind_block(binder, do_block, current);
    }

    current
}

fn bind_iter_block(
    binder: &mut FlowBinder,
    iter_block: LuaBlock,
    current: FlowId,
    loop_label: FlowId,
    break_target_label: FlowId,
    continue_target_label: FlowId,
) -> FlowId {
    let old_loop_label = binder.loop_label;
    let old_loop_post_label = binder.break_target_label;
    let old_continue_label = binder.continue_target_label;

    binder.loop_label = loop_label;
    binder.break_target_label = break_target_label;
    binder.continue_target_label = continue_target_label;
    // Bind the block of code inside the iterator
    let flow_id = bind_block(binder, iter_block, current);

    // Restore the previous loop labels
    binder.loop_label = old_loop_label;
    binder.break_target_label = old_loop_post_label;
    binder.continue_target_label = old_continue_label;

    flow_id
}

pub fn bind_while_stat(
    binder: &mut FlowBinder,
    while_stat: LuaWhileStat,
    current: FlowId,
) -> FlowId {
    let pre_while_label = binder.create_loop_label();
    let post_while_label = binder.create_branch_label();
    let pre_block_label = binder.create_condition_label(current);
    binder.add_antecedent(pre_while_label, current);
    let Some(condition_expr) = while_stat.get_condition_expr() else {
        return current;
    };

    bind_condition_expr(
        binder,
        condition_expr,
        current,
        pre_block_label,
        post_while_label,
    );

    let block_current = finish_flow_label(binder, pre_block_label, current);

    let no_continue_target = binder.unreachable;
    if let Some(iter_block) = while_stat.get_block() {
        // Bind the block of code inside the while loop
        bind_iter_block(
            binder,
            iter_block,
            block_current,
            pre_while_label,
            post_while_label,
            no_continue_target,
        );
    }

    // The loop is left either by the condition turning false or by a `break`;
    // both were added as antecedents of `post_while_label`. Continuing from it
    // (instead of from `current`) is what narrows the condition variables by
    // the negated condition after the loop.
    finish_flow_label(binder, post_while_label, current)
}

pub fn bind_repeat_stat(
    binder: &mut FlowBinder,
    repeat_stat: LuaRepeatStat,
    current: FlowId,
) -> FlowId {
    let pre_repeat_label = binder.create_loop_label();
    let post_repeat_label = binder.create_branch_label();
    binder.add_antecedent(pre_repeat_label, current);

    let until_label = binder.create_branch_label();

    let mut block_flow_id = pre_repeat_label;
    // Bind the block of code inside the repeat statement
    if let Some(iter_block) = repeat_stat.get_block() {
        block_flow_id = bind_iter_block(
            binder,
            iter_block,
            pre_repeat_label,
            pre_repeat_label,
            post_repeat_label,
            until_label,
        );
    }

    // The body's end and every `continue` reach the until condition.
    binder.add_antecedent(until_label, block_flow_id);
    let until_entry = finish_flow_label(binder, until_label, block_flow_id);

    // The loop is left either by the until condition turning true or by a
    // `break`; with neither, the code after it is unreachable.
    bind_repeat_exit(
        binder,
        repeat_stat.get_condition_expr(),
        until_entry,
        post_repeat_label,
    );
    let unreachable = binder.unreachable;
    finish_flow_label(binder, post_repeat_label, unreachable)
}

fn bind_repeat_exit(
    binder: &mut FlowBinder,
    condition_expr: Option<LuaExpr>,
    body_end: FlowId,
    exit_label: FlowId,
) {
    let Some(condition_expr) = condition_expr else {
        binder.add_antecedent(exit_label, body_end);
        return;
    };
    let truthiness = static_truthiness(&condition_expr);
    if truthiness.is_some() || body_end == binder.unreachable {
        bind_expr(binder, condition_expr, body_end);
        if truthiness == Some(true) {
            binder.add_antecedent(exit_label, body_end);
        }
        return;
    }

    // The false outcome repeats the body, which has no back edge in the flow graph.
    let repeat_target = binder.unreachable;
    bind_condition_expr(binder, condition_expr, body_end, exit_label, repeat_target);
}

fn static_truthiness(expr: &LuaExpr) -> Option<bool> {
    match expr {
        LuaExpr::ParenExpr(paren_expr) => static_truthiness(&paren_expr.get_expr()?),
        LuaExpr::TableExpr(_) | LuaExpr::ClosureExpr(_) => Some(true),
        LuaExpr::LiteralExpr(literal_expr) => match literal_expr.get_literal()? {
            LuaLiteralToken::Bool(bool_token) => Some(bool_token.is_true()),
            LuaLiteralToken::Nil(_) => Some(false),
            LuaLiteralToken::Number(_) | LuaLiteralToken::String(_) => Some(true),
            LuaLiteralToken::Dots(_) | LuaLiteralToken::Question(_) => None,
        },
        _ => None,
    }
}

pub fn bind_if_stat(binder: &mut FlowBinder, if_stat: LuaIfStat, current: FlowId) -> FlowId {
    let post_if_label = binder.create_branch_label();
    let mut else_label = binder.create_condition_label(current);
    let then_label = binder.create_condition_label(current);

    let pre_condition = binder.save_modification_counts();
    if let Some(condition_expr) = if_stat.get_condition_expr() {
        bind_condition_expr(binder, condition_expr, current, then_label, else_label);
    }

    // Snapshot modification counters before binding any branch blocks.
    // The outer condition belongs to the split itself; including it in the
    // branch capability leaks temporary guards past ordinary non-terminal ifs.
    // A branch that ends is the exception: the branches left to merge are the
    // ones the condition narrowed, so its narrowing reaches past the if.
    let saved = binder.save_modification_counts();
    let mut a_branch_ends = false;

    // We track inner conditions per-block to avoid counting elseif
    // condition expressions (which are structural, not in-block modifications).
    let mut blocks_have_inner_conditions = false;

    if let Some(then_block) = if_stat.get_block() {
        let then_label = finish_flow_label(binder, then_label, current);
        let pre_block = binder.save_modification_counts();
        let block_id = bind_block(binder, then_block, then_label);
        let (_, _, _, blk_cond) = binder.check_new_modifications(pre_block);
        blocks_have_inner_conditions |= blk_cond;
        a_branch_ends |= block_id == binder.unreachable;
        binder.add_antecedent(post_if_label, block_id);
    } else {
        let then_label = finish_flow_label(binder, then_label, current);
        // If there's no then block, we still need to add the antecedent
        binder.add_antecedent(post_if_label, then_label);
    }

    for elseif_clause in if_stat.get_else_if_clause_list() {
        let pre_elseif_label = finish_flow_label(binder, else_label, current);
        let post_elseif_label = binder.create_condition_label(pre_elseif_label);
        let elseif_then_label = binder.create_condition_label(pre_elseif_label);
        if let Some(condition_expr) = elseif_clause.get_condition_expr() {
            bind_condition_expr(
                binder,
                condition_expr,
                pre_elseif_label,
                elseif_then_label,
                post_elseif_label,
            );
        }
        else_label = finish_flow_label(binder, post_elseif_label, pre_elseif_label);
        if let Some(elseif_block) = elseif_clause.get_block() {
            let current = finish_flow_label(binder, elseif_then_label, pre_elseif_label);
            let pre_block = binder.save_modification_counts();
            let block_id = bind_block(binder, elseif_block, current);
            let (_, _, _, blk_cond) = binder.check_new_modifications(pre_block);
            blocks_have_inner_conditions |= blk_cond;
            a_branch_ends |= block_id == binder.unreachable;
            binder.add_antecedent(post_if_label, block_id);
        } else {
            let current = finish_flow_label(binder, elseif_then_label, pre_elseif_label);
            binder.add_antecedent(post_if_label, current);
        }
    }

    if let Some(else_clause) = if_stat.get_else_clause() {
        let else_block = else_clause.get_block();
        if let Some(else_block) = else_block {
            let pre_block = binder.save_modification_counts();
            let block_id = bind_block(binder, else_block, else_label);
            let (_, _, _, blk_cond) = binder.check_new_modifications(pre_block);
            blocks_have_inner_conditions |= blk_cond;
            a_branch_ends |= block_id == binder.unreachable;
            binder.add_antecedent(post_if_label, block_id);
        }
    } else {
        binder.add_antecedent(post_if_label, else_label);
    }

    // Record BranchLabel metadata so the flow walk can skip merges for
    // variables that were not modified inside any branch.
    let (has_name, has_index, has_casts, _) = binder.check_new_modifications(saved);
    let narrowing_capability =
        binder.narrowing_capability_since(if a_branch_ends { pre_condition } else { saved });
    let written_capability = binder.written_capability_since(saved);
    binder.set_branch_label_info(
        post_if_label,
        BranchLabelInfo {
            common_predecessor: current,
            has_name_assigns: has_name,
            has_index_assigns: has_index,
            has_casts_or_implfunc: has_casts,
            has_inner_conditions: blocks_have_inner_conditions,
            narrowing_capability,
            written_capability,
        },
    );

    if let Some(flow_node) = binder.get_flow(post_if_label)
        && flow_node.antecedent.is_none()
    {
        return binder.unreachable;
    }

    finish_flow_label(binder, post_if_label, else_label)
}

pub fn bind_func_stat(binder: &mut FlowBinder, func_stat: LuaFuncStat, current: FlowId) -> FlowId {
    let Some(func_name) = func_stat.get_func_name() else {
        return current;
    };

    // An ImplFunc node narrows the function's name/index reference (the flow walk
    // resolves it to the closure signature). Record it as narrowable.
    match &func_name {
        LuaVarExpr::NameExpr(name_expr) => match name_expr.get_name_text() {
            Some(name) => binder.record_narrowable_name(&name),
            None => binder.mark_opaque_name_target(),
        },
        LuaVarExpr::IndexExpr(index_expr) => match index_expr.get_access_path() {
            Some(path) => binder.record_narrowable_index_path(index_expr, &path),
            None => binder.mark_opaque_index_target(),
        },
    }

    bind_each_child(binder, LuaAst::LuaFuncStat(func_stat.clone()), current);

    let func_kind = FlowNodeKind::ImplFunc(func_stat.to_ptr());
    let flow_id = binder.create_node(func_kind);
    binder.add_antecedent(flow_id, current);

    flow_id
}

pub fn bind_local_func_stat(
    binder: &mut FlowBinder,
    local_func_stat: glua_parser::LuaLocalFuncStat,
    current: FlowId,
) -> FlowId {
    bind_each_child(binder, LuaAst::LuaLocalFuncStat(local_func_stat), current);
    current
}

pub fn bind_for_range_stat(
    binder: &mut FlowBinder,
    for_range_stat: LuaForRangeStat,
    current: FlowId,
) -> FlowId {
    let pre_for_range_label = binder.create_loop_label();
    let post_for_range_label = binder.create_branch_label();
    binder.add_antecedent(pre_for_range_label, current);

    for expr in for_range_stat.get_expr_list() {
        bind_expr(binder, expr.clone(), current);
    }

    let decl_flow = binder.create_decl(for_range_stat.get_position());
    binder.add_antecedent(decl_flow, pre_for_range_label);

    let no_continue_target = binder.unreachable;
    if let Some(iter_block) = for_range_stat.get_block() {
        // Bind the block of code inside the for loop
        bind_iter_block(
            binder,
            iter_block,
            decl_flow,
            pre_for_range_label,
            post_for_range_label,
            no_continue_target,
        );
    }

    current
}

pub fn bind_for_stat(binder: &mut FlowBinder, for_stat: LuaForStat, current: FlowId) -> FlowId {
    let pre_for_label = binder.create_loop_label();
    let post_for_label = binder.create_branch_label();
    binder.add_antecedent(pre_for_label, current);

    for var_expr in for_stat.get_iter_expr() {
        bind_expr(binder, var_expr.clone(), current);
    }

    let for_node = binder.create_node(FlowNodeKind::ForIStat(for_stat.to_ptr()));
    binder.add_antecedent(for_node, pre_for_label);

    let no_continue_target = binder.unreachable;
    if let Some(iter_block) = for_stat.get_block() {
        // Bind the block of code inside the for loop
        bind_iter_block(
            binder,
            iter_block,
            for_node,
            pre_for_label,
            post_for_label,
            no_continue_target,
        );
    }

    current
}

#[cfg(test)]
mod tests {
    use std::ops::Deref;

    use glua_parser::{LuaAstNode, LuaParser, ParserConfig};

    use super::*;

    #[test]
    fn assignment_flow_info_tracks_collection_append_prefix_path() {
        let tree = LuaParser::parse(
            "holder.items[#holder.items + 1] = value",
            ParserConfig::default(),
        );
        let root = tree.get_chunk_node();
        let assign_stat = root
            .descendants::<LuaAssignStat>()
            .next()
            .expect("expected assignment");
        let (vars, _) = assign_stat.get_var_and_expr_list();

        let db = crate::DbIndex::new();
        let binder = FlowBinder::new(&db, crate::FileId::new(0));
        let info = collect_assignment_flow_info(&binder, &vars);
        let paths = info
            .index_paths
            .iter()
            .map(|path| path.deref().as_str())
            .collect::<Vec<_>>();

        assert!(
            paths.contains(&"holder.items"),
            "collection append should mark prefix path as affected: {paths:?}"
        );
    }

    #[test]
    fn assignment_flow_info_tracks_local_decl_and_target_index() {
        let tree = LuaParser::parse("other, value = 1, 2", ParserConfig::default());
        let root = tree.get_chunk_node();
        let assign_stat = root
            .descendants::<LuaAssignStat>()
            .next()
            .expect("expected assignment");
        let (vars, _) = assign_stat.get_var_and_expr_list();
        let LuaVarExpr::NameExpr(value_name) = &vars[1] else {
            panic!("expected name target");
        };
        let file_id = crate::FileId::new(7);
        let decl_id = LuaDeclId::new(file_id, rowan::TextSize::new(42));
        let mut db = crate::DbIndex::new();
        db.get_reference_index_mut().add_decl_reference(
            decl_id,
            file_id,
            value_name.get_range(),
            true,
        );
        let binder = FlowBinder::new(&db, file_id);

        let info = collect_assignment_flow_info(&binder, &vars);

        assert_eq!(
            info.name_targets,
            vec![AssignmentNameTarget {
                decl_id,
                target_idx: 1,
            }]
        );
    }
}
