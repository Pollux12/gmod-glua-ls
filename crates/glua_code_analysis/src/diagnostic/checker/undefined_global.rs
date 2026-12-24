use std::cell::OnceCell;

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use glua_parser::{
    BinaryOperator, LuaAstNode, LuaBinaryExpr, LuaBlock, LuaCallExpr, LuaClosureExpr, LuaExpr,
    LuaIfStat, LuaLiteralToken, LuaLocalStat, LuaNameExpr, LuaParenExpr, LuaStat, UnaryOperator,
};
use rowan::{TextRange, TextSize};

use crate::{
    DiagnosticCode, GlobalId, LuaDeclId, LuaMemberKey, LuaMemberOwner, LuaSignatureId, LuaType,
    SemanticModel,
    compilation::analyzer::{is_nil_literal_expr, is_presence_tested},
    semantic::unwrap_paren_to_name_expr,
};

use super::{Checker, DiagnosticContext, FileNodeBuckets};

pub struct UndefinedGlobalChecker;

impl Checker for UndefinedGlobalChecker {
    const CODES: &[DiagnosticCode] = &[
        DiagnosticCode::UndefinedGlobal,
        DiagnosticCode::UndefinedGlobalAssignment,
    ];

    fn check(context: &mut DiagnosticContext, semantic_model: &SemanticModel) {
        let Some(buckets) = context.file_buckets() else {
            return;
        };
        let name_uses = FileNameUses::new(semantic_model, &buckets);
        for name_expr in buckets.name_exprs.iter().cloned() {
            check_name_expr(context, semantic_model, &name_uses, name_expr);
        }
    }
}

/// How one file uses the names it reads. Only names that resolve to no declaration
/// ask for more than `local_ranges`, so the rest is collected on demand.
struct FileNameUses<'a> {
    semantic_model: &'a SemanticModel<'a>,
    buckets: &'a FileNodeBuckets,
    local_ranges: HashSet<TextRange>,
    guarded_ranges: OnceCell<HashSet<TextRange>>,
    tested_names: OnceCell<HashSet<String>>,
    silent_ranges: OnceCell<HashSet<TextRange>>,
}

impl<'a> FileNameUses<'a> {
    fn new(semantic_model: &'a SemanticModel<'a>, buckets: &'a FileNodeBuckets) -> Self {
        Self {
            semantic_model,
            buckets,
            local_ranges: calc_local_name_ranges(semantic_model),
            guarded_ranges: OnceCell::new(),
            tested_names: OnceCell::new(),
            silent_ranges: OnceCell::new(),
        }
    }

    fn is_guarded(&self, range: TextRange) -> bool {
        self.guarded_ranges
            .get_or_init(|| calc_guarded_name_expr_ranges(self.semantic_model, self.buckets))
            .contains(&range)
    }

    fn is_presence_tested(&self, name: &str) -> bool {
        self.tested_names
            .get_or_init(|| {
                calc_presence_tested_global_names(
                    self.semantic_model,
                    self.buckets,
                    &self.local_ranges,
                )
            })
            .contains(name)
    }

    /// The code for an undefined name read at `range`. A read whose nil only propagates,
    /// as a call argument (`f(UNDEF)`) or an assigned value (`x = UNDEF`), cannot crash by
    /// itself and is a warning, also when reached through `or`, `and` or parentheses.
    fn undefined_code(&self, range: TextRange) -> DiagnosticCode {
        let silent_ranges = self
            .silent_ranges
            .get_or_init(|| calc_silent_use_name_expr_ranges(self.buckets));
        undefined_global_diagnostic_code(range, silent_ranges)
    }
}

pub(super) fn calc_guarded_name_expr_ranges(
    semantic_model: &SemanticModel,
    buckets: &FileNodeBuckets,
) -> HashSet<TextRange> {
    let mut guarded_ranges = HashSet::default();

    for if_stat in &buckets.if_stats {
        if let (Some(condition), Some(block)) = (if_stat.get_condition_expr(), if_stat.get_block())
        {
            collect_clause_guarded_name_ranges(
                semantic_model,
                &condition,
                &block,
                &mut guarded_ranges,
            );
        }

        for else_if_clause in if_stat.get_else_if_clause_list() {
            if let (Some(condition), Some(block)) = (
                else_if_clause.get_condition_expr(),
                else_if_clause.get_block(),
            ) {
                collect_clause_guarded_name_ranges(
                    semantic_model,
                    &condition,
                    &block,
                    &mut guarded_ranges,
                );
            }
        }
    }

    guarded_ranges.extend(calc_continuation_guarded_name_expr_ranges(
        semantic_model,
        buckets,
    ));

    for binary_expr in &buckets.binary_exprs {
        collect_short_circuit_guarded_name_expr_ranges(
            semantic_model,
            &binary_expr,
            &mut guarded_ranges,
        );
    }

    guarded_ranges
}

#[derive(Debug, Clone, Copy)]
struct ContinuationGuardRule {
    block_range: TextRange,
    guard_start: TextSize,
}

fn calc_continuation_guarded_name_expr_ranges(
    semantic_model: &SemanticModel,
    buckets: &FileNodeBuckets,
) -> HashSet<TextRange> {
    let mut guarded_ranges = HashSet::default();
    let mut guard_rules_by_name = HashMap::<String, Vec<ContinuationGuardRule>>::default();

    for block in &buckets.blocks {
        let block_range = block.get_range();
        for stat in block.get_stats() {
            let LuaStat::IfStat(if_stat) = stat else {
                continue;
            };

            let Some(guarded_names) = continuation_guard_names(semantic_model, &if_stat) else {
                continue;
            };

            for guarded_name in guarded_names {
                guard_rules_by_name
                    .entry(guarded_name)
                    .or_default()
                    .push(ContinuationGuardRule {
                        block_range,
                        guard_start: if_stat.get_range().end(),
                    });
            }
        }
    }

    if guard_rules_by_name.is_empty() {
        return guarded_ranges;
    }

    for name_expr in &buckets.name_exprs {
        let expr_range = name_expr.get_range();
        let Some(name_text) = name_expr.get_name_text() else {
            continue;
        };

        let Some(guard_rules) = guard_rules_by_name.get(name_text.as_str()) else {
            continue;
        };

        if guard_rules.iter().any(|rule| {
            expr_range.start() >= rule.guard_start
                && expr_range.start() >= rule.block_range.start()
                && expr_range.end() <= rule.block_range.end()
        }) {
            guarded_ranges.insert(expr_range);
        }
    }

    guarded_ranges
}

fn continuation_guard_names(
    semantic_model: &SemanticModel,
    if_stat: &LuaIfStat,
) -> Option<HashSet<String>> {
    let block = if_stat.get_block()?;
    if !ends_with_return(&block) {
        return None;
    }

    let names = extract_continuation_guarded_names(semantic_model, &if_stat.get_condition_expr()?);
    if names.is_empty() { None } else { Some(names) }
}

fn collect_short_circuit_guarded_name_expr_ranges(
    semantic_model: &SemanticModel,
    binary_expr: &LuaBinaryExpr,
    guarded_ranges: &mut HashSet<TextRange>,
) {
    let op = binary_expr
        .get_op_token()
        .map(|op| op.get_op())
        .unwrap_or(BinaryOperator::OpNop);

    if op != BinaryOperator::OpAnd && op != BinaryOperator::OpOr {
        return;
    }

    let Some((left_expr, right_expr)) = binary_expr.get_exprs() else {
        return;
    };

    if op == BinaryOperator::OpOr {
        // `local X = X or fallback` probes an optional global for a local of its name.
        if let Some(name_expr) = unwrap_paren_to_name_expr(&left_expr)
            && initializes_local_of_same_name(binary_expr, &name_expr)
        {
            guarded_ranges.insert(name_expr.get_range());
        }
        return;
    }

    let mut lhs_guard_ranges = HashSet::default();
    let lhs_guarded_names =
        collect_truthy_guarded_names(semantic_model, &left_expr, &mut lhs_guard_ranges);
    guarded_ranges.extend(lhs_guard_ranges);

    if lhs_guarded_names.is_empty() {
        return;
    }

    for rhs_name_expr in right_expr.descendants::<LuaNameExpr>() {
        let Some(name_text) = rhs_name_expr.get_name_text() else {
            continue;
        };

        if lhs_guarded_names.contains(name_text.as_str()) {
            guarded_ranges.insert(rhs_name_expr.get_range());
        }
    }
}

/// Whether `or_expr`, through parentheses and the left of further `or`s, initializes a local
/// declared with the name the probed `name_expr` reads, as in `local X = (X or a) or b`.
fn initializes_local_of_same_name(or_expr: &LuaBinaryExpr, name_expr: &LuaNameExpr) -> bool {
    let Some(name) = name_expr.get_name_text() else {
        return false;
    };
    let mut initializer = or_expr.syntax().clone();
    while let Some(parent) = initializer.parent() {
        let continues = LuaParenExpr::cast(parent.clone()).is_some()
            || LuaBinaryExpr::cast(parent.clone()).is_some_and(|outer| {
                outer
                    .get_op_token()
                    .is_some_and(|token| token.get_op() == BinaryOperator::OpOr)
                    && outer
                        .get_exprs()
                        .is_some_and(|(left, _)| left.syntax() == &initializer)
            });
        if !continues {
            break;
        }
        initializer = parent;
    }
    let Some(local_stat) = initializer.parent().and_then(LuaLocalStat::cast) else {
        return false;
    };
    local_stat
        .get_local_name_list()
        .zip(local_stat.get_value_exprs())
        .any(|(local_name, value)| {
            value.syntax() == &initializer
                && local_name
                    .get_name_token()
                    .is_some_and(|token| token.get_name_text() == name)
        })
}

#[derive(Debug)]
enum GuardedTarget {
    ArgName(LuaNameExpr),
    GlobalName(String),
}

impl GuardedTarget {
    fn name(&self) -> Option<String> {
        match self {
            Self::ArgName(name_expr) => name_expr.get_name_text().map(|name| name.to_string()),
            Self::GlobalName(name_text) => Some(name_text.clone()),
        }
    }

    fn range(&self) -> Option<TextRange> {
        match self {
            Self::ArgName(name_expr) => Some(name_expr.get_range()),
            Self::GlobalName(_) => None,
        }
    }
}

/// Whether `block` always leaves the function: whatever it does first, it ends in a `return`.
fn ends_with_return(block: &LuaBlock) -> bool {
    block
        .get_stats()
        .filter(|stat| !matches!(stat, LuaStat::EmptyStat(_)))
        .last()
        .is_some_and(|stat| matches!(stat, LuaStat::ReturnStat(_)))
}

fn extract_continuation_guarded_names(
    semantic_model: &SemanticModel,
    expr: &LuaExpr,
) -> HashSet<String> {
    let mut names = HashSet::default();

    match expr {
        LuaExpr::ParenExpr(paren_expr) => {
            if let Some(inner_expr) = paren_expr.get_expr() {
                names.extend(extract_continuation_guarded_names(
                    semantic_model,
                    &inner_expr,
                ));
            }
        }
        LuaExpr::UnaryExpr(unary_expr) => {
            let is_not = unary_expr
                .get_op_token()
                .is_some_and(|op| op.get_op() == UnaryOperator::OpNot);
            if !is_not {
                return HashSet::default();
            }

            if let Some(inner_expr) = unary_expr.get_expr() {
                let mut condition_guard_ranges = HashSet::default();
                names.extend(collect_truthy_guarded_names(
                    semantic_model,
                    &inner_expr,
                    &mut condition_guard_ranges,
                ));
            }
        }
        LuaExpr::BinaryExpr(binary_expr) => {
            let is_eq = binary_expr
                .get_op_token()
                .is_some_and(|op| op.get_op() == BinaryOperator::OpEq);
            if !is_eq {
                return HashSet::default();
            }

            let Some((left_expr, right_expr)) = binary_expr.get_exprs() else {
                return names;
            };
            if let Some(name_expr) = name_compared_with_nil(&left_expr, &right_expr)
                && let Some(name_text) = name_expr.get_name_text()
            {
                names.insert(name_text.to_string());
            }
        }
        _ => {}
    }

    names
}

fn collect_clause_guarded_name_ranges(
    semantic_model: &SemanticModel,
    condition: &LuaExpr,
    block: &glua_parser::LuaBlock,
    guarded_ranges: &mut HashSet<TextRange>,
) {
    let mut condition_guard_ranges = HashSet::default();
    let truthy_names =
        collect_truthy_guarded_names(semantic_model, condition, &mut condition_guard_ranges);
    guarded_ranges.extend(condition_guard_ranges);

    if truthy_names.is_empty() {
        return;
    }

    for name_expr in block.descendants::<LuaNameExpr>() {
        let Some(name_text) = name_expr.get_name_text() else {
            continue;
        };

        if truthy_names.contains(name_text.as_str()) {
            guarded_ranges.insert(name_expr.get_range());
        }
    }
}

fn collect_truthy_guarded_names(
    semantic_model: &SemanticModel,
    expr: &LuaExpr,
    condition_guard_ranges: &mut HashSet<TextRange>,
) -> HashSet<String> {
    match expr {
        LuaExpr::NameExpr(name_expr) => {
            let mut names = HashSet::default();
            if let Some(name_text) = name_expr.get_name_text() {
                condition_guard_ranges.insert(name_expr.get_range());
                names.insert(name_text.to_string());
            }
            names
        }
        LuaExpr::ParenExpr(paren_expr) => paren_expr
            .get_expr()
            .map(|inner| {
                collect_truthy_guarded_names(semantic_model, &inner, condition_guard_ranges)
            })
            .unwrap_or_default(),
        LuaExpr::UnaryExpr(unary_expr) => {
            let Some(inner_expr) = unary_expr.get_expr() else {
                return HashSet::default();
            };

            let is_not = unary_expr
                .get_op_token()
                .is_some_and(|op| op.get_op() == UnaryOperator::OpNot);
            if is_not {
                return collect_truthy_guarded_names_with_not_chain(
                    semantic_model,
                    expr,
                    condition_guard_ranges,
                );
            }

            collect_truthy_guarded_names(semantic_model, &inner_expr, condition_guard_ranges)
        }
        LuaExpr::BinaryExpr(binary_expr) => {
            let Some((left_expr, right_expr)) = binary_expr.get_exprs() else {
                return HashSet::default();
            };

            let op = binary_expr
                .get_op_token()
                .map(|op| op.get_op())
                .unwrap_or(BinaryOperator::OpNop);

            match op {
                BinaryOperator::OpAnd => {
                    let mut names = collect_truthy_guarded_names(
                        semantic_model,
                        &left_expr,
                        condition_guard_ranges,
                    );
                    names.extend(collect_truthy_guarded_names(
                        semantic_model,
                        &right_expr,
                        condition_guard_ranges,
                    ));
                    names
                }
                BinaryOperator::OpOr => {
                    let _ = collect_truthy_guarded_names(
                        semantic_model,
                        &left_expr,
                        condition_guard_ranges,
                    );
                    let _ = collect_truthy_guarded_names(
                        semantic_model,
                        &right_expr,
                        condition_guard_ranges,
                    );
                    HashSet::default()
                }
                BinaryOperator::OpNe => {
                    let mut names = HashSet::default();
                    if let Some(name_expr) = name_compared_with_nil(&left_expr, &right_expr)
                        && let Some(name_text) = name_expr.get_name_text()
                    {
                        condition_guard_ranges.insert(name_expr.get_range());
                        names.insert(name_text.to_string());
                    }
                    names
                }
                BinaryOperator::OpEq => {
                    if let Some(name_expr) = name_compared_with_nil(&left_expr, &right_expr) {
                        condition_guard_ranges.insert(name_expr.get_range());
                    }
                    HashSet::default()
                }
                // Comparison / arithmetic / bitwise operators do not produce
                // truthy names (e.g. `x.y < 4` doesn't make `x.y` a truthy
                // *name* the way `x` or `x.y` alone does), but operands that
                // *index* a global still imply the index base is non-nil
                // (otherwise the runtime would error). Descend purely for the
                // side-effect of registering those bases in `condition_guard_ranges`.
                _ => {
                    let _ = collect_condition_guard_side_effects(
                        semantic_model,
                        &left_expr,
                        condition_guard_ranges,
                    );
                    let _ = collect_condition_guard_side_effects(
                        semantic_model,
                        &right_expr,
                        condition_guard_ranges,
                    );
                    HashSet::default()
                }
            }
        }
        LuaExpr::CallExpr(call_expr) => {
            let mut names = HashSet::default();
            if let Some(guarded_target) = guarded_call_target_name(semantic_model, call_expr)
                && let Some(name_text) = guarded_target.name()
            {
                if let Some(guard_range) = guarded_target.range() {
                    condition_guard_ranges.insert(guard_range);
                }
                names.insert(name_text);
            }
            names
        }
        LuaExpr::IndexExpr(index_expr) => {
            // For index expressions like `ctp.Disable`, extract the base name (`ctp`)
            // If we're checking `if ctp.Disable then`, it implies `ctp` exists.
            // For nested chains like `foo.bar.baz`, recurse into the prefix so
            // the deepest base name (`foo`) is still registered as guarded.
            let mut names = HashSet::default();
            if let Some(prefix_expr) = index_expr.get_prefix_expr() {
                if let Some(name_expr) = unwrap_paren_to_name_expr(&prefix_expr)
                    && let Some(name_text) = name_expr.get_name_text()
                {
                    condition_guard_ranges.insert(name_expr.get_range());
                    names.insert(name_text.to_string());
                } else {
                    collect_condition_guard_side_effects(
                        semantic_model,
                        &prefix_expr,
                        condition_guard_ranges,
                    );
                }
            }
            names
        }
        _ => HashSet::default(),
    }
}

fn name_compared_with_nil(left_expr: &LuaExpr, right_expr: &LuaExpr) -> Option<LuaNameExpr> {
    if is_nil_literal_expr(left_expr) {
        return unwrap_paren_to_name_expr(right_expr);
    }

    if is_nil_literal_expr(right_expr) {
        return unwrap_paren_to_name_expr(left_expr);
    }

    None
}

fn guarded_call_target_name(
    semantic_model: &SemanticModel,
    call_expr: &LuaCallExpr,
) -> Option<GuardedTarget> {
    let prefix_expr = call_expr.get_prefix_expr()?;

    if let Some(name) = guarded_call_require_target_name(semantic_model, call_expr, &prefix_expr) {
        return Some(name);
    }

    match prefix_expr {
        LuaExpr::NameExpr(name_expr) => {
            // Metadata-driven: recognize any callee whose resolved return type
            // is `TypeGuard<...>`, regardless of the function's name.
            if !call_prefix_returns_type_guard(
                semantic_model,
                &LuaExpr::NameExpr(name_expr.clone()),
            ) {
                return None;
            }

            let first_arg = call_expr.get_args_list()?.get_args().next()?;
            unwrap_paren_to_name_expr(&first_arg).map(GuardedTarget::ArgName)
        }
        LuaExpr::IndexExpr(index_expr) => {
            if !call_expr.is_colon_call() {
                return None;
            }

            // Metadata-driven: recognize any colon-call whose resolved method
            // carries `self_guard` metadata, returns `TypeGuard<...>`, or has
            // a `return_cast self` annotation. Do not check method name.
            if !call_method_has_self_guard_metadata(semantic_model, &index_expr) {
                return None;
            }

            unwrap_paren_to_name_expr(&index_expr.get_prefix_expr()?).map(GuardedTarget::ArgName)
        }
        _ => None,
    }
}

fn guarded_call_require_target_name(
    semantic_model: &SemanticModel,
    call_expr: &LuaCallExpr,
    prefix_expr: &LuaExpr,
) -> Option<GuardedTarget> {
    if call_expr.is_colon_call() {
        return None;
    }

    let Ok(LuaType::Signature(signature_id)) = semantic_model.infer_expr(prefix_expr.clone())
    else {
        return None;
    };

    let signature = semantic_model
        .get_db()
        .get_signature_index()
        .get_called(&signature_id)?;

    let guard_arg_idx = signature.require_guard_param()?;

    let arg_expr = call_expr.get_args_list()?.get_args().nth(guard_arg_idx)?;

    let module_name = literal_string_expr_value(&arg_expr)?;

    if is_lua_identifier(&module_name) {
        Some(GuardedTarget::GlobalName(module_name))
    } else {
        None
    }
}

fn literal_string_expr_value(expr: &LuaExpr) -> Option<String> {
    match expr {
        LuaExpr::LiteralExpr(literal_expr) => match literal_expr.get_literal()? {
            LuaLiteralToken::String(string_token) => Some(string_token.get_value()),
            _ => None,
        },
        LuaExpr::ParenExpr(paren_expr) => paren_expr
            .get_expr()
            .and_then(|expr| literal_string_expr_value(&expr)),
        _ => None,
    }
}

fn is_lua_identifier(text: &str) -> bool {
    let mut chars = text.chars();
    let Some(first_char) = chars.next() else {
        return false;
    };

    (first_char == '_' || first_char.is_ascii_alphabetic())
        && chars.all(|ch| ch == '_' || ch.is_ascii_alphanumeric())
}

fn collect_truthy_guarded_names_with_not_chain(
    semantic_model: &SemanticModel,
    expr: &LuaExpr,
    condition_guard_ranges: &mut HashSet<TextRange>,
) -> HashSet<String> {
    let mut current_expr = expr.clone();
    let mut not_count = 0usize;

    loop {
        match &current_expr {
            LuaExpr::ParenExpr(paren_expr) => {
                let Some(inner_expr) = paren_expr.get_expr() else {
                    return HashSet::default();
                };
                current_expr = inner_expr;
            }
            LuaExpr::UnaryExpr(unary_expr) => {
                let is_not = unary_expr
                    .get_op_token()
                    .is_some_and(|op| op.get_op() == UnaryOperator::OpNot);
                if !is_not {
                    break;
                }

                not_count += 1;
                let Some(inner_expr) = unary_expr.get_expr() else {
                    return HashSet::default();
                };
                current_expr = inner_expr;
            }
            _ => break,
        }
    }

    let names = collect_truthy_guarded_names(semantic_model, &current_expr, condition_guard_ranges);
    if not_count.is_multiple_of(2) {
        names
    } else {
        HashSet::default()
    }
}

/// Walk an expression purely to register IndexExpr / validity-guard call bases
/// in `condition_guard_ranges` without producing any truthy *names*.
///
/// Used for binary/unary operands where the operand cannot itself act as a
/// `if X then` style guard (e.g. operands of `<`, `+`, `..`), but where an
/// `X.Y` subexpression still implies `X` is non-nil at runtime — so flagging
/// `X` as `undefined-global` would be noisy.
fn collect_condition_guard_side_effects(
    semantic_model: &SemanticModel,
    expr: &LuaExpr,
    condition_guard_ranges: &mut HashSet<TextRange>,
) {
    match expr {
        LuaExpr::ParenExpr(paren_expr) => {
            if let Some(inner) = paren_expr.get_expr() {
                collect_condition_guard_side_effects(
                    semantic_model,
                    &inner,
                    condition_guard_ranges,
                );
            }
        }
        LuaExpr::UnaryExpr(unary_expr) => {
            if let Some(inner) = unary_expr.get_expr() {
                collect_condition_guard_side_effects(
                    semantic_model,
                    &inner,
                    condition_guard_ranges,
                );
            }
        }
        LuaExpr::BinaryExpr(binary_expr) => {
            if let Some((left, right)) = binary_expr.get_exprs() {
                collect_condition_guard_side_effects(semantic_model, &left, condition_guard_ranges);
                collect_condition_guard_side_effects(
                    semantic_model,
                    &right,
                    condition_guard_ranges,
                );
            }
        }
        LuaExpr::IndexExpr(index_expr) => {
            if let Some(prefix_expr) = index_expr.get_prefix_expr() {
                if let Some(name_expr) = unwrap_paren_to_name_expr(&prefix_expr) {
                    condition_guard_ranges.insert(name_expr.get_range());
                } else {
                    // Nested chain like `foo.bar.baz` — keep descending to reach
                    // the deepest base name.
                    collect_condition_guard_side_effects(
                        semantic_model,
                        &prefix_expr,
                        condition_guard_ranges,
                    );
                }
            }
        }
        LuaExpr::CallExpr(call_expr) => {
            // Validity-guard helper calls already imply
            // their target exists — reuse the existing helper so we stay in
            // sync with the truthy-path detection.
            if let Some(guarded_target) = guarded_call_target_name(semantic_model, call_expr)
                && let Some(range) = guarded_target.range()
            {
                condition_guard_ranges.insert(range);
            }
            // Also walk argument expressions — `foo(x.y)` should still guard `x`.
            if let Some(args_list) = call_expr.get_args_list() {
                for arg in args_list.get_args() {
                    collect_condition_guard_side_effects(
                        semantic_model,
                        &arg,
                        condition_guard_ranges,
                    );
                }
            }
            // And the prefix itself: `x.y(...)` → `x` is implicit non-nil.
            if let Some(prefix_expr) = call_expr.get_prefix_expr() {
                collect_condition_guard_side_effects(
                    semantic_model,
                    &prefix_expr,
                    condition_guard_ranges,
                );
            }
        }
        _ => {}
    }
}

fn call_prefix_returns_type_guard(semantic_model: &SemanticModel, prefix: &LuaExpr) -> bool {
    match semantic_model.infer_expr(prefix.clone()) {
        Ok(LuaType::DocFunction(func)) => matches!(func.get_ret(), LuaType::TypeGuard(_)),
        Ok(LuaType::Signature(signature_id)) => semantic_model
            .get_db()
            .get_signature_index()
            .get_called(&signature_id)
            .is_some_and(|signature| matches!(signature.get_return_type(), LuaType::TypeGuard(_))),
        _ => false,
    }
}

/// Returns `true` when the colon-call method referenced by `index_expr`
/// carries self-guard metadata: a `self_guard` standalone attribute on the
/// resolved signature, a `TypeGuard<...>` return type, or a `return_cast`
/// targeting `self`. This replaces the previous hardcoded validity method name
/// check so any annotated method can act as a receiver guard.
fn call_method_has_self_guard_metadata(
    semantic_model: &SemanticModel,
    index_expr: &glua_parser::LuaIndexExpr,
) -> bool {
    let Some(member_key) = index_expr
        .get_index_key()
        .and_then(|key| semantic_model.get_member_key(&key))
    else {
        return false;
    };

    let Some(prefix_expr) = index_expr.get_prefix_expr() else {
        return false;
    };

    let Ok(receiver_type) = semantic_model.infer_expr(prefix_expr) else {
        return false;
    };

    if let Ok(member_type) = semantic_model.infer_member_type(&receiver_type, &member_key)
        && type_has_self_guard_metadata(semantic_model, &member_type)
    {
        return true;
    }

    if matches!(receiver_type, LuaType::Any | LuaType::Unknown) {
        return any_indexed_member_with_self_guard_metadata(semantic_model, &member_key);
    }

    false
}

fn any_indexed_member_with_self_guard_metadata(
    semantic_model: &SemanticModel,
    member_key: &crate::LuaMemberKey,
) -> bool {
    let db = semantic_model.get_db();
    db.get_member_index()
        .get_current_members_for_key(member_key)
        .into_iter()
        .filter_map(|member| {
            db.get_type_index()
                .get_type_cache(&member.get_id().into())
                .map(|type_cache| type_cache.as_type().clone())
        })
        .any(|typ| type_has_self_guard_metadata(semantic_model, &typ))
}

fn type_has_self_guard_metadata(semantic_model: &SemanticModel, typ: &LuaType) -> bool {
    use crate::{GMOD_ATTR_SELF_GUARD, find_signature_attribute_use};

    match typ {
        LuaType::DocFunction(func) => matches!(func.get_ret(), LuaType::TypeGuard(_)),
        LuaType::Signature(signature_id) => {
            let db = semantic_model.get_db();
            if find_signature_attribute_use(db, *signature_id, GMOD_ATTR_SELF_GUARD).is_some() {
                return true;
            }
            if let Some(signature) = db.get_signature_index().get(signature_id) {
                if matches!(signature.get_return_type(), LuaType::TypeGuard(_)) {
                    return true;
                }
                if signature
                    .return_cast
                    .as_ref()
                    .is_some_and(|cast| cast.name == "self")
                {
                    return true;
                }
            }
            false
        }
        LuaType::Union(union_type) => union_type
            .types()
            .any(|t| type_has_self_guard_metadata(semantic_model, t)),
        LuaType::Intersection(intersection_type) => intersection_type
            .get_types()
            .iter()
            .any(|t| type_has_self_guard_metadata(semantic_model, t)),
        _ => false,
    }
}

fn collect_silent_assignment_rhs_names(expr: &LuaExpr, ranges: &mut HashSet<TextRange>) {
    match expr {
        LuaExpr::NameExpr(name_expr) => {
            ranges.insert(name_expr.get_range());
        }
        LuaExpr::ParenExpr(paren_expr) => {
            if let Some(inner) = paren_expr.get_expr() {
                collect_silent_assignment_rhs_names(&inner, ranges);
            }
        }
        LuaExpr::BinaryExpr(binary_expr) => {
            // `a or b` and `a and b` chains keep the silent-nil-bind shape:
            // any branch that resolves to an undefined global just propagates
            // nil/false rather than indexing or calling. Recurse so each bare
            // name in the chain participates in the demoted warning.
            let is_short_circuit = binary_expr.get_op_token().is_some_and(|op| {
                matches!(op.get_op(), BinaryOperator::OpOr | BinaryOperator::OpAnd)
            });
            if is_short_circuit && let Some((left, right)) = binary_expr.get_exprs() {
                collect_silent_assignment_rhs_names(&left, ranges);
                collect_silent_assignment_rhs_names(&right, ranges);
            }
        }
        _ => {}
    }
}

fn calc_silent_use_name_expr_ranges(buckets: &FileNodeBuckets) -> HashSet<TextRange> {
    let mut ranges = HashSet::default();

    // Direct call arguments: `f(UNDEF)` and `f((UNDEF))`.
    for call_expr in &buckets.call_exprs {
        let Some(args_list) = call_expr.get_args_list() else {
            continue;
        };
        for arg_expr in args_list.get_args() {
            if let Some(name_expr) = extract_direct_name_expr(&arg_expr) {
                ranges.insert(name_expr.get_range());
            }
        }
    }

    // RHS of assignments: `x = UNDEF`, `t.x, y = UNDEF, OTHER`, plus names
    // reached through `or`/`and`/parens (e.g. `local m = ModA or ModB`).
    for assign_stat in &buckets.assign_stats {
        let (_vars, exprs) = assign_stat.get_var_and_expr_list();
        for expr in &exprs {
            collect_silent_assignment_rhs_names(expr, &mut ranges);
        }
    }

    // RHS of `local` declarations: `local x = UNDEF`, `local x = A or B`.
    for local_stat in &buckets.local_stats {
        for expr in local_stat.get_value_exprs() {
            collect_silent_assignment_rhs_names(&expr, &mut ranges);
        }
    }

    // Table constructor field values: `{ k = UNDEF }`, `{ k = A or B }`. Same
    // silent-nil-bind semantics as a regular assignment, so route through the
    // OR/AND-aware collector rather than only matching bare names.
    for field in &buckets.table_fields {
        if let Some(value_expr) = field.get_value_expr() {
            collect_silent_assignment_rhs_names(&value_expr, &mut ranges);
        }
    }

    ranges
}

fn extract_direct_name_expr(expr: &LuaExpr) -> Option<LuaNameExpr> {
    match expr {
        LuaExpr::NameExpr(name_expr) => Some(name_expr.clone()),
        LuaExpr::ParenExpr(paren_expr) => extract_direct_name_expr(&paren_expr.get_expr()?),
        _ => None,
    }
}

/// The globals this file tests for a value, which it treats as optional externals.
fn calc_presence_tested_global_names(
    semantic_model: &SemanticModel,
    buckets: &FileNodeBuckets,
    local_ranges: &HashSet<TextRange>,
) -> HashSet<String> {
    buckets
        .name_exprs
        .iter()
        .filter(|name_expr| !local_ranges.contains(&name_expr.get_range()))
        .filter(|name_expr| {
            is_presence_tested(name_expr.syntax(), &mut |call: &LuaCallExpr| {
                call.get_args_list()
                    .and_then(|args| args.get_args().next())
                    .is_some_and(|arg| arg.get_range().contains_range(name_expr.get_range()))
                    && call.get_prefix_expr().is_some_and(|prefix| {
                        call_prefix_returns_type_guard(semantic_model, &prefix)
                    })
            })
        })
        .filter_map(|name_expr| name_expr.get_name_text().map(|name| name.to_string()))
        .collect()
}

fn calc_local_name_ranges(semantic_model: &SemanticModel) -> HashSet<TextRange> {
    semantic_model
        .get_db()
        .get_reference_index()
        .get_local_reference(&semantic_model.get_file_id())
        .map(|refs_index| {
            refs_index
                .all_decl_references()
                .iter()
                .flat_map(|(_, decl_refs)| decl_refs.cells.iter().map(|decl_ref| decl_ref.range))
                .collect()
        })
        .unwrap_or_default()
}

fn check_name_expr(
    context: &mut DiagnosticContext,
    semantic_model: &SemanticModel,
    name_uses: &FileNameUses,
    name_expr: LuaNameExpr,
) -> Option<()> {
    let name_range = name_expr.get_range();
    if name_uses.local_ranges.contains(&name_range) {
        return Some(());
    }

    let name_text = name_expr.get_name_text()?;
    if name_text == "_" {
        return Some(());
    }

    let db = semantic_model.get_db();
    if context
        .config
        .global_disable_set
        .contains(name_text.as_str())
    {
        return Some(());
    }

    if context
        .config
        .global_disable_glob
        .iter()
        .any(|re| re.is_match(&name_text))
    {
        return Some(());
    }

    if db.get_emmyrc().gmod.enabled
        && db
            .get_gmod_load_index()
            .execution_environment_contains(semantic_model.get_file_id(), name_text.as_str())
    {
        return Some(());
    }

    if is_legacy_module_local_name_visible(semantic_model, &name_expr, &name_text) {
        return Some(());
    }

    if is_legacy_module_without_seeall_after_activation(semantic_model, &name_expr) {
        if name_uses.is_guarded(name_range) {
            return Some(());
        }
        context.add_diagnostic(
            name_uses.undefined_code(name_range),
            name_range,
            format!("undefined global variable: {name_text}"),
            None,
        );
        return Some(());
    }

    let module_index = db.get_module_index();
    let is_valid_global = if let Some(current_workspace_id) =
        module_index.get_workspace_id(semantic_model.get_file_id())
    {
        db.get_global_index().is_exist_global_decl_in_workspace(
            &name_text,
            module_index,
            current_workspace_id,
        )
    } else {
        db.get_global_index().is_exist_global_decl(&name_text)
    };

    if is_valid_global {
        return Some(());
    }

    if name_text == "self" && check_self_name(semantic_model, name_expr.clone()).is_some() {
        return Some(());
    }

    if db.get_emmyrc().gmod.enabled
        && db
            .get_gmod_infer_index()
            .get_scoped_class_info(&semantic_model.get_file_id())
            .is_some_and(|info| info.global_name == name_text.as_str())
    {
        return Some(());
    }

    if name_uses.is_guarded(name_range) || name_uses.is_presence_tested(&name_text) {
        return Some(());
    }

    let in_legacy_module = semantic_model
        .get_db()
        .get_module_index()
        .get_legacy_module_env_at(semantic_model.get_file_id(), name_expr.get_position())
        .is_some();

    // In legacy modules with seeall, the type inference may resolve names through
    // the _G.__index chain and return a non-unknown type even for truly undefined
    // globals. Only trust the narrowing check outside legacy modules.
    if !in_legacy_module && is_narrowed_unresolved_global_valid(semantic_model, &name_expr) {
        return Some(());
    }

    // Self-shadowing defensive-import pattern: `local foo = foo` (and the
    // colon-call equivalent on indexed targets). In legacy `module(..., package.seeall)`
    // files, `foo` may legitimately resolve through the _G.__index chain at
    // runtime, so we silence the diagnostic entirely there. Outside legacy
    // modules we still surface the typo, but demoted to the
    // `UndefinedGlobalAssignment` warning rather than the strict error.
    let is_self_shadow = is_self_shadowing_local_assignment(&name_expr, &name_text);
    if is_self_shadow && in_legacy_module {
        return Some(());
    }

    let mut diag_code = name_uses.undefined_code(name_range);
    if is_self_shadow {
        diag_code = DiagnosticCode::UndefinedGlobalAssignment;
    }

    context.add_diagnostic(
        diag_code,
        name_range,
        format!("undefined global variable: {name}", name = name_text).to_string(),
        None,
    );

    Some(())
}

fn undefined_global_diagnostic_code(
    name_range: TextRange,
    silent_use_ranges: &HashSet<TextRange>,
) -> DiagnosticCode {
    if silent_use_ranges.contains(&name_range) {
        DiagnosticCode::UndefinedGlobalAssignment
    } else {
        DiagnosticCode::UndefinedGlobal
    }
}

fn is_legacy_module_local_name_visible(
    semantic_model: &SemanticModel,
    name_expr: &LuaNameExpr,
    name: &str,
) -> bool {
    let db = semantic_model.get_db();
    let file_id = semantic_model.get_file_id();
    let Some(module_env) = db
        .get_module_index()
        .get_legacy_module_env_at(file_id, name_expr.get_position())
    else {
        return false;
    };

    if matches!(name, "_M" | "_NAME" | "_PACKAGE") {
        return true;
    }

    // The module's own name is bound as a global by `module(name, ...)` at runtime
    // (and chain segments like `foo` in `module("foo.bar", ...)` get tables created
    // in `_G` as well). We don't synthesize global decls for these, so treat them
    // as visible here. Cross-file references resolve through the legacy module
    // namespace check earlier in the pipeline.
    if is_legacy_module_chain_segment(&module_env.module_path, name) {
        return true;
    }

    let decl_visible = db
        .get_decl_index()
        .get_decl_tree(&file_id)
        .is_some_and(|tree| {
            tree.find_local_decl(name, name_expr.get_position())
                .filter(|decl| {
                    decl.is_module_scoped()
                        && decl.get_module_path() == Some(module_env.module_path.as_str())
                })
                .or_else(|| {
                    tree.find_module_scoped_decl_anywhere(
                        name,
                        &module_env.module_path,
                        module_env.activation_position,
                    )
                })
                .is_some()
        });
    if decl_visible {
        return true;
    }

    let owner = LuaMemberOwner::GlobalPath(GlobalId::new(&module_env.module_path));
    let key = LuaMemberKey::name(name);
    let Some(member_item) = db.get_member_index().get_member_item(&owner, &key) else {
        return false;
    };
    let visible_ids =
        member_item.visible_member_ids_with_realm_at_offset(db, &file_id, name_expr.get_position());
    visible_ids.into_iter().any(|member_id| {
        let decl_id = LuaDeclId::new(member_id.file_id, member_id.get_position());
        db.get_decl_index().get_decl(&decl_id).is_some()
    })
}

fn is_legacy_module_without_seeall_after_activation(
    semantic_model: &SemanticModel,
    name_expr: &LuaNameExpr,
) -> bool {
    let db = semantic_model.get_db();
    let file_id = semantic_model.get_file_id();
    let Some(module_env) = db
        .get_module_index()
        .get_legacy_module_env_at(file_id, name_expr.get_position())
    else {
        return false;
    };

    !module_env.seeall
        && !matches!(
            name_expr.get_name_text().as_deref(),
            Some("_M" | "_NAME" | "_PACKAGE")
        )
        && name_expr
            .get_name_text()
            .as_deref()
            .is_none_or(|name| !is_legacy_module_chain_segment(&module_env.module_path, name))
}

/// Returns true if `name` is the full module path or any leading dotted-chain segment
/// of `module_path`. For `module("foo.bar.baz", ...)` the chain segments are
/// "foo", "foo.bar", "foo.bar.baz" — all are bound as globals at runtime.
fn is_legacy_module_chain_segment(module_path: &str, name: &str) -> bool {
    if module_path == name {
        return true;
    }
    module_path
        .strip_prefix(name)
        .is_some_and(|rest| rest.starts_with('.'))
}

/// Detects the canonical defensive-import idiom `local foo = foo`, where the
/// RHS is the bare-name reference being checked and the matching LHS local
/// has the same identifier text. Used to suppress undefined-global noise for
/// optional-import patterns inside seeall legacy modules without weakening
/// generic typo detection (`local _ = unknown_typo`).
fn is_self_shadowing_local_assignment(name_expr: &LuaNameExpr, name_text: &str) -> bool {
    let Some(local_stat) = name_expr.get_parent::<LuaLocalStat>() else {
        return false;
    };
    let value_exprs: Vec<LuaExpr> = local_stat.get_value_exprs().collect();
    let Some(value_index) = value_exprs.iter().position(|expr| {
        unwrap_paren_to_name_expr(expr)
            .map(|n| n.syntax() == name_expr.syntax())
            .unwrap_or(false)
    }) else {
        return false;
    };
    let local_names: Vec<_> = local_stat.get_local_name_list().collect();
    let Some(local_name) = local_names.get(value_index) else {
        return false;
    };
    local_name
        .get_name_token()
        .map(|t| t.get_name_text() == name_text)
        .unwrap_or(false)
}

fn check_self_name(semantic_model: &SemanticModel, name_expr: LuaNameExpr) -> Option<()> {
    let closure_expr = name_expr.ancestors::<LuaClosureExpr>();
    for closure_expr in closure_expr {
        let signature_id =
            LuaSignatureId::from_closure(semantic_model.get_file_id(), &closure_expr);
        let signature = semantic_model
            .get_db()
            .get_signature_index()
            .get(&signature_id)?;
        if signature.is_method(semantic_model, None) {
            return Some(());
        }
    }
    None
}

fn is_narrowed_unresolved_global_valid(
    semantic_model: &SemanticModel,
    name_expr: &LuaNameExpr,
) -> bool {
    let Ok(inferred_type) = semantic_model.infer_expr(LuaExpr::NameExpr(name_expr.clone())) else {
        return false;
    };

    !inferred_type.is_unknown() && !inferred_type.is_never() && !inferred_type.is_always_falsy()
}
