use glua_parser::{
    LuaAstNode, LuaBlock, LuaCallExpr, LuaCallExprStat, LuaClosureExpr, LuaDoStat, LuaExpr,
    LuaForRangeStat, LuaForStat, LuaGotoStat, LuaIfClauseStat, LuaIfStat, LuaRepeatStat,
    LuaReturnStat, LuaStat, LuaSyntaxId, LuaWhileStat,
};

use crate::{DbIndex, FileId};
use rustc_hash::FxHashSet;

#[derive(Debug, Clone)]
pub enum LuaReturnPoint {
    Expr(LuaExpr),
    MuliExpr(Vec<LuaExpr>),
    Nil,
    Error(LuaCallExpr),
}

#[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
enum ChangeFlow {
    None,
    Break,
    Jump,
    Error,
    Return,
}

#[derive(Default)]
struct ReturnCollection {
    returns: Vec<LuaReturnPoint>,
    reached_labels: FxHashSet<LuaSyntaxId>,
}

pub fn analyze_func_body_returns(
    context: Option<(&DbIndex, FileId)>,
    body: LuaBlock,
) -> Vec<LuaReturnPoint> {
    let mut result = ReturnCollection::default();

    let flow = analyze_block_returns(context, body, &mut result);
    match flow {
        Some(ChangeFlow::Break) | Some(ChangeFlow::None) => {
            result.returns.push(LuaReturnPoint::Nil);
        }
        _ => {}
    }

    result.returns
}

/// A terminating statement skips the rest of the block unless a goto
/// already seen on a live path reaches a later label in this block.
fn analyze_block_returns(
    context: Option<(&DbIndex, FileId)>,
    block: LuaBlock,
    result: &mut ReturnCollection,
) -> Option<ChangeFlow> {
    let mut stats = block.get_stats();
    while let Some(stat) = stats.next() {
        let flow = analyze_stat_returns(context, stat, result);
        if flow != Some(ChangeFlow::None)
            && !stats.any(|stat| {
                matches!(stat, LuaStat::LabelStat(label)
                    if result.reached_labels.remove(&label.get_syntax_id()))
            })
        {
            return flow;
        }
    }

    Some(ChangeFlow::None)
}

/// Match the flow binder's nearest-block rule. A backward jump does not
/// open up any later statement, so retain the existing conservative walk.
fn analyze_goto_returns(goto: LuaGotoStat, result: &mut ReturnCollection) -> ChangeFlow {
    let Some(name) = goto.get_label_name_token() else {
        return ChangeFlow::None;
    };
    let name = name.get_name_text();
    let label = goto
        .syntax()
        .ancestors()
        .take_while(|node| !LuaClosureExpr::can_cast(node.kind().into()))
        .filter_map(LuaBlock::cast)
        .find_map(|block| {
            block.get_stats().find_map(|stat| match stat {
                LuaStat::LabelStat(label)
                    if label
                        .get_label_name_token()
                        .is_some_and(|token| token.get_name_text() == name) =>
                {
                    Some(label)
                }
                _ => None,
            })
        });
    if let Some(label) = label.filter(|label| label.get_position() > goto.get_position()) {
        result.reached_labels.insert(label.get_syntax_id());
        ChangeFlow::Jump
    } else {
        ChangeFlow::None
    }
}

fn analyze_stat_returns(
    context: Option<(&DbIndex, FileId)>,
    stat: LuaStat,
    result: &mut ReturnCollection,
) -> Option<ChangeFlow> {
    match stat {
        LuaStat::GotoStat(goto) => Some(analyze_goto_returns(goto, result)),
        LuaStat::DoStat(do_stat) => analyze_do_stat_returns(context, do_stat, result),
        LuaStat::IfStat(if_stat) => analyze_if_stat_returns(context, if_stat, result),
        LuaStat::CallExprStat(call_expr) => {
            analyze_call_expr_stat_returns(context, call_expr, result).or(Some(ChangeFlow::None))
        }
        LuaStat::BreakStat(_) => Some(ChangeFlow::Break),
        LuaStat::ReturnStat(return_stat) => analyze_return_stat_returns(return_stat, result),
        // A loop runs on after its body leaves it by `break`, and may not run
        // its body at all.
        LuaStat::WhileStat(while_stat) => {
            analyze_while_stat_returns(context, while_stat, result);
            Some(ChangeFlow::None)
        }
        LuaStat::RepeatStat(repeat_stat) => {
            analyze_repeat_stat_returns(context, repeat_stat, result);
            Some(ChangeFlow::None)
        }
        LuaStat::ForStat(for_stat) => {
            analyze_for_stat_returns(context, for_stat, result);
            Some(ChangeFlow::None)
        }
        LuaStat::ForRangeStat(for_range_stat) => {
            analyze_for_range_stat_returns(context, for_range_stat, result);
            Some(ChangeFlow::None)
        }
        _ => Some(ChangeFlow::None),
    }
}

fn analyze_do_stat_returns(
    context: Option<(&DbIndex, FileId)>,
    do_stat: LuaDoStat,
    result: &mut ReturnCollection,
) -> Option<ChangeFlow> {
    analyze_block_returns(context, do_stat.get_block()?, result)
}

fn analyze_while_stat_returns(
    context: Option<(&DbIndex, FileId)>,
    while_stat: LuaWhileStat,
    result: &mut ReturnCollection,
) -> Option<ChangeFlow> {
    let flow = analyze_block_returns(context, while_stat.get_block()?, result);
    match flow {
        Some(ChangeFlow::Break) => Some(ChangeFlow::None),
        _ => flow,
    }
}

fn analyze_repeat_stat_returns(
    context: Option<(&DbIndex, FileId)>,
    repeat_stat: LuaRepeatStat,
    result: &mut ReturnCollection,
) -> Option<ChangeFlow> {
    let flow = analyze_block_returns(context, repeat_stat.get_block()?, result);
    match flow {
        Some(ChangeFlow::Break) => Some(ChangeFlow::None),
        _ => flow,
    }
}

fn analyze_for_stat_returns(
    context: Option<(&DbIndex, FileId)>,
    for_stat: LuaForStat,
    result: &mut ReturnCollection,
) -> Option<ChangeFlow> {
    let flow = analyze_block_returns(context, for_stat.get_block()?, result);
    match flow {
        Some(ChangeFlow::Break) => Some(ChangeFlow::None),
        _ => flow,
    }
}

fn analyze_if_stat_returns(
    context: Option<(&DbIndex, FileId)>,
    if_stat: LuaIfStat,
    result: &mut ReturnCollection,
) -> Option<ChangeFlow> {
    let mut branch_flow = |block: Option<LuaBlock>| {
        block
            .and_then(|block| analyze_block_returns(context, block, result))
            .unwrap_or(ChangeFlow::None)
    };
    let mut flow = branch_flow(if_stat.get_block());
    let mut has_else = false;
    for clause in if_stat.get_all_clause() {
        has_else |= matches!(clause, LuaIfClauseStat::Else(_));
        flow = flow.min(branch_flow(clause.get_block()));
    }

    Some(if has_else { flow } else { ChangeFlow::None })
}

fn analyze_for_range_stat_returns(
    context: Option<(&DbIndex, FileId)>,
    for_range_stat: LuaForRangeStat,
    result: &mut ReturnCollection,
) -> Option<ChangeFlow> {
    let flow = analyze_block_returns(context, for_range_stat.get_block()?, result);
    match flow {
        Some(ChangeFlow::Break) => Some(ChangeFlow::None),
        _ => flow,
    }
}

fn analyze_call_expr_stat_returns(
    context: Option<(&DbIndex, FileId)>,
    call_expr_stat: LuaCallExprStat,
    result: &mut ReturnCollection,
) -> Option<ChangeFlow> {
    let call_expr = call_expr_stat.get_call_expr()?;
    if context.is_some_and(|(db, file_id)| crate::calls_intrinsic_error(db, file_id, &call_expr)) {
        result.returns.push(LuaReturnPoint::Error(call_expr));
        return Some(ChangeFlow::Error);
    }
    Some(ChangeFlow::None)
}

fn analyze_return_stat_returns(
    return_stat: LuaReturnStat,
    result: &mut ReturnCollection,
) -> Option<ChangeFlow> {
    let exprs: Vec<LuaExpr> = return_stat.get_expr_list().collect();
    match exprs.len() {
        0 => result.returns.push(LuaReturnPoint::Nil),
        1 => result.returns.push(LuaReturnPoint::Expr(exprs[0].clone())),
        _ => result.returns.push(LuaReturnPoint::MuliExpr(exprs)),
    }

    Some(ChangeFlow::Return)
}

#[cfg(test)]
mod tests {
    use glua_parser::{LuaAstNode, LuaClosureExpr};

    use super::*;

    fn returns_of(source: &str) -> Vec<LuaReturnPoint> {
        let tree = glua_parser::LuaParser::parse(source, glua_parser::ParserConfig::default());
        let body = tree
            .get_chunk_node()
            .descendants::<LuaClosureExpr>()
            .next()
            .and_then(|closure| closure.get_block())
            .expect("a closure body");
        analyze_func_body_returns(None, body)
    }

    /// A `goto` jumping past the `return` reaches the end of the function, so
    /// it may end without returning the value.
    #[test]
    fn a_label_after_a_return_lets_the_function_end_without_one() {
        let returns = returns_of(
            r#"
            local function make(ok)
                if not ok then goto done end
                do return {} end
                ::done::
            end
            "#,
        );

        assert!(
            returns
                .iter()
                .any(|point| matches!(point, LuaReturnPoint::Nil)),
            "{returns:?}"
        );
    }

    #[test]
    fn an_unused_label_does_not_make_a_function_fall_through() {
        for source in [
            "local function f() do return {} end ::unused:: end",
            "local function f() do return {} end goto unused ::unused:: end",
            "local function f() do goto skip ::skip:: end do return {} end ::skip:: end",
        ] {
            let returns = returns_of(source);
            assert_eq!(returns.len(), 1, "{source}: {returns:?}");
            assert!(matches!(returns[0], LuaReturnPoint::Expr(_)), "{source}");
        }
    }

    /// A label inside the loop body only skips to the next turn, so the
    /// `return` after the loop is reached.
    #[test]
    fn a_label_inside_a_loop_leaves_the_return_after_it_reached() {
        let returns = returns_of(
            r#"
            local function make()
                for i = 1, 3 do
                    if i == 2 then goto continue end
                    ::continue::
                end
                return {}
            end
            "#,
        );

        assert!(
            !returns
                .iter()
                .any(|point| matches!(point, LuaReturnPoint::Nil)),
            "{returns:?}"
        );
    }
}
