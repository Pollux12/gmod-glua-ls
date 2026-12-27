use glua_parser::{
    BinaryOperator, LuaAssignStat, LuaAstNode, LuaAstToken, LuaBlock, LuaClosureExpr, LuaExpr,
    LuaForStat, LuaIndexExpr, LuaIndexKey, LuaIndexMemberExpr, LuaLiteralToken, LuaLocalStat,
    LuaNameExpr, LuaStat, LuaSyntaxNode, LuaTokenKind, LuaVarExpr, NumberResult, UnaryOperator,
};
use rowan::TextRange;

use crate::{DbIndex, FileId, InFiled, LuaDeclId, db_index::FileReference};

#[derive(Clone, Copy)]
struct Domain {
    lowest: i64,
    highest: i64,
    stride: i64,
}

impl Domain {
    fn for_loop(statement: &LuaForStat) -> Option<Self> {
        // Restrict this certificate to plainly exact positive integer keys
        // in Lua 5.1 / LuaJIT. There is no issue with IEEE precision, negative
        // zero, number-to-string exponent formatting, or the last increment.
        let mut iters = statement.get_iter_expr();
        let start = literal_integer(&iters.next()?)?;
        let limit = literal_integer(&iters.next()?)?;
        let signed = match iters.next() {
            Some(expr) => literal_integer(&expr)?,
            None => 1,
        };
        if iters.next().is_some()
            || !(1..=1_048_576).contains(&start)
            || !(1..=1_048_576).contains(&limit)
            || signed == 0
            || !(-1_048_576..=1_048_576).contains(&signed)
            || (start < limit && signed < 0)
            || (start > limit && signed > 0)
        {
            return None;
        }
        let last = start + ((limit - start) / signed) * signed;
        Some(Self {
            lowest: start.min(last),
            highest: start.max(last),
            stride: signed.abs(),
        })
    }

    fn contains(self, key: i64) -> bool {
        (self.lowest..=self.highest).contains(&key) && (key - self.lowest) % self.stride == 0
    }

    fn covers(self, read: Self) -> bool {
        self.contains(read.lowest)
            && self.contains(read.highest)
            && (read.lowest == read.highest || read.stride % self.stride == 0)
    }
}

fn literal_integer(expr: &LuaExpr) -> Option<i64> {
    match expr {
        LuaExpr::LiteralExpr(value) => {
            let LuaLiteralToken::Number(number) = value.get_literal()? else {
                return None;
            };
            match number.get_number_value() {
                NumberResult::Int(value) => Some(value),
                _ => None,
            }
        }
        LuaExpr::UnaryExpr(value) if value.get_op_token()?.get_op() == UnaryOperator::OpUnm => {
            let LuaExpr::LiteralExpr(_) = value.get_expr()? else {
                return None;
            };
            literal_integer(&value.get_expr()?)?.checked_neg()
        }
        _ => None,
    }
}

fn local_value(
    db: &DbIndex,
    references: &FileReference,
    root: &LuaSyntaxNode,
    id: LuaDeclId,
) -> Option<(LuaLocalStat, LuaExpr)> {
    if references
        .get_decl_references(&id)?
        .is_written_after_declaration(id.position)
    {
        return None;
    }
    let declaration = db.get_decl_index().get_decl(&id)?;
    let name = declaration.get_syntax_id().to_node_from_root(root)?;
    let node = LuaLocalStat::cast(name.parent()?)?;
    let mut names = node.get_local_name_list();
    if names.next()?.get_range().start() != id.position || names.next().is_some() {
        return None;
    }
    let mut values = node.get_value_exprs();
    let result = values.next()?;
    if values.next().is_some() {
        return None;
    }
    Some((node, result))
}

struct Projection {
    prefix: Option<String>,
    alias: Option<LuaLocalStat>,
}

fn is_binder(
    references: &FileReference,
    loop_statement: &LuaForStat,
    expr: &LuaExpr,
) -> Option<bool> {
    let LuaExpr::NameExpr(name) = expr else {
        return Some(false);
    };
    let id = references.get_decl_id(&name.get_range())?;
    Some(
        loop_statement.get_var_name()?.get_range().start() == id.position
            && !references
                .get_decl_references(&id)?
                .is_written_after_declaration(id.position),
    )
}

fn projection(
    db: &DbIndex,
    references: &FileReference,
    root: &LuaSyntaxNode,
    loop_statement: &LuaForStat,
    index: &LuaIndexExpr,
) -> Option<Projection> {
    let LuaIndexKey::Expr(expr) = index.get_index_key()? else {
        return None;
    };
    if is_binder(references, loop_statement, &expr)? {
        return Some(Projection {
            prefix: None,
            alias: None,
        });
    }
    let block = loop_statement.get_block()?;
    let (alias, value) = match expr {
        LuaExpr::NameExpr(name) => {
            let id = references.get_decl_id(&name.get_range())?;
            let (alias, value) = local_value(db, references, root, id)?;
            if alias.get_range().end() > index.get_range().start()
                || alias.syntax().parent().as_ref() != Some(block.syntax())
            {
                return None;
            }
            (Some(alias), value)
        }
        other => (None, other),
    };
    let LuaExpr::BinaryExpr(concat) = value else {
        return None;
    };
    if concat.get_op_token()?.get_op() != BinaryOperator::OpConcat {
        return None;
    }
    let (LuaExpr::LiteralExpr(text), bound) = concat.get_exprs()? else {
        return None;
    };
    let LuaLiteralToken::String(text) = text.get_literal()? else {
        return None;
    };
    if !is_binder(references, loop_statement, &bound)? {
        return None;
    }
    let prefix = text.get_value();
    let spelled = text.syntax().text().as_bytes();
    let [first, inner @ .., last] = spelled else {
        return None;
    };
    // The literal itself, not a possibly lossy decoding of arbitrary Lua
    // byte strings or escapes, establishes identity for this small proof.
    if first != last
        || !matches!(*first, b'\'' | b'"')
        || inner != prefix.as_bytes()
        || prefix.is_empty()
        || !inner
            .iter()
            .all(|byte| byte.is_ascii_graphic() || *byte == b' ')
    {
        return None;
    }
    Some(Projection {
        prefix: Some(prefix),
        alias,
    })
}

/// Establishes only that a private literal table had a straight-line write
/// for this exact family of keys before the read. It does not make any
/// claim about the type or nilability of the value assigned.
pub(super) fn private_numeric_loop_covers_read(
    db: &DbIndex,
    file_id: FileId,
    literal: &InFiled<TextRange>,
    site: &LuaIndexMemberExpr,
) -> bool {
    covered(db, file_id, literal, site).unwrap_or(false)
}

fn covered(
    db: &DbIndex,
    file_id: FileId,
    literal: &InFiled<TextRange>,
    site: &LuaIndexMemberExpr,
) -> Option<bool> {
    if literal.file_id != file_id {
        return None;
    }
    let read = site.get_index_expr()?;
    let LuaExpr::NameExpr(target) = read.get_prefix_expr()? else {
        return None;
    };
    let LuaIndexKey::Expr(key) = read.get_index_key()? else {
        return None;
    };
    if !matches!(key, LuaExpr::NameExpr(_) | LuaExpr::BinaryExpr(_)) {
        return None;
    }
    let references = db.get_reference_index().get_local_reference(&file_id)?;
    let id = references.get_decl_id(&target.get_range())?;
    let target_reference = references.get_decl_references(&id)?;
    if target_reference.is_written_after_declaration(id.position) {
        return None;
    }

    // Cheap and tracked: the table has exactly this read and the only
    // possible writer's prefix. Any escape or second use disqualifies it.
    let mut has_read = false;
    let mut other = None;
    for cell in target_reference.cells.iter() {
        if cell.range == target.get_range() {
            has_read = true;
        } else if cell.range.start() != id.position {
            if other.is_some() {
                return None;
            }
            other = Some(cell.range);
        }
    }
    let write_ref = other?;
    if !has_read || write_ref.start() >= target.get_range().start() {
        return None;
    }

    // This fact includes the enclosing node kinds and ranges. A read which
    // is not directly in a numeric-loop body must not subscribe to FileText.
    let tree = db
        .get_vfs()
        .syntax_tree_at_statement(&file_id, read.get_range())?;
    let root = tree.get_red_root();
    let read = LuaIndexExpr::cast(read.get_syntax_id().to_node_from_root(&root)?)?;
    let read_loop = read.ancestors::<LuaForStat>().next()?;
    let read_block = read_loop.get_block()?;
    if !read_block.get_range().contains_range(read.get_range())
        || read
            .syntax()
            .ancestors()
            .take_while(|node| node != read_block.syntax())
            .any(|node| LuaClosureExpr::cast(node).is_some())
    {
        return None;
    }
    let containing = LuaBlock::cast(read_loop.syntax().parent()?)?;

    // Now a real candidate: full source is needed to cover compatible edits
    // to the writer, alias, bounds, labels or local declaration elsewhere.
    db.get_vfs().get_syntax_tree(&file_id)?;
    let (init, LuaExpr::TableExpr(table)) = local_value(db, references, &root, id)? else {
        return None;
    };
    if !table.is_empty()
        || table.get_range() != literal.value
        || init.syntax().parent().as_ref() != Some(containing.syntax())
    {
        return None;
    }

    let write_token = root.token_at_offset(write_ref.start()).right_biased()?;
    let write_name = write_token.parent_ancestors().find_map(LuaNameExpr::cast)?;
    if write_name.get_range() != write_ref {
        return None;
    }
    let write = LuaIndexExpr::cast(write_name.syntax().parent()?)?;
    if write.get_prefix_expr()?.get_range() != write_name.get_range() {
        return None;
    }
    let assign = LuaAssignStat::cast(write.syntax().parent()?)?;
    if assign.get_assign_op()?.get_token_kind() != LuaTokenKind::TkAssign {
        return None;
    }
    let (lhs, rhs) = assign.get_var_and_expr_list();
    let [LuaVarExpr::IndexExpr(actual)] = lhs.as_slice() else {
        return None;
    };
    if actual != &write || rhs.len() != 1 {
        return None;
    }
    let write_block = LuaBlock::cast(assign.syntax().parent()?)?;
    let write_loop = LuaForStat::cast(write_block.syntax().parent()?)?;
    if write_loop.syntax().parent().as_ref() != Some(containing.syntax())
        || init.get_range().end() > write_loop.get_range().start()
        || write_loop.get_range().end() > read_loop.get_range().start()
    {
        return None;
    }
    for statement in containing.get_stats() {
        // A label in this block could be a path around the earlier write.
        if matches!(statement, LuaStat::LabelStat(_)) {
            return None;
        }
    }

    let lhs = projection(db, references, &root, &write_loop, &write)?;
    let rhs = projection(db, references, &root, &read_loop, &read)?;
    if lhs.prefix != rhs.prefix {
        return None;
    }
    for statement in write_block.get_stats() {
        match statement {
            LuaStat::AssignStat(stmt) if stmt == assign => {}
            LuaStat::LocalStat(stmt) if lhs.alias.as_ref() == Some(&stmt) => {}
            LuaStat::EmptyStat(_) => {}
            _ => return None,
        }
    }
    Some(Domain::for_loop(&write_loop)?.covers(Domain::for_loop(&read_loop)?))
}

#[cfg(test)]
mod tests {
    use super::private_numeric_loop_covers_read;
    use crate::{DiagnosticCode, Emmyrc, InFiled, VirtualWorkspace};
    use glua_parser::{LuaAstNode, LuaIndexExpr, LuaIndexMemberExpr, LuaTableExpr};
    use lsp_types::NumberOrString;
    use tokio_util::sync::CancellationToken;

    #[test]
    fn closed_private_numeric_and_prefix_loops_have_definite_reads() {
        const SETUP: &str = r#"
            ---@return number
            local function sample(_) return 1 end
            local heights = {}
        "#;
        let integral = (
            "for i = 14, 24, 2 do heights[i] = sample(i) end",
            "for i = 24, 14, -2 do local height = heights[i]; local used = height * 2 end",
        );
        let projected = (
            r#"for i = 14, 24, 2 do local k = "TestFont" .. i; heights[k] = sample(i) end"#,
            r#"for i = 24, 14, -2 do local k = "TestFont" .. i; local height = heights[k]; local used = height * 2 end"#,
        );
        for (name, script, clean) in [
            (
                "integer reverse",
                format!("{SETUP}\n{}\n{}", integral.0, integral.1),
                true,
            ),
            (
                "string reverse",
                format!("{SETUP}\n{}\n{}", projected.0, projected.1),
                true,
            ),
            (
                "wrong stride",
                format!(
                    "{SETUP}\n{}\n{}",
                    projected.0,
                    projected.1.replace("24, 14, -2", "23, 13, -2")
                ),
                false,
            ),
            (
                "wrong prefix",
                format!(
                    "{SETUP}\n{}\n{}",
                    projected.0,
                    projected.1.replace("TestFont", "OtherFont")
                ),
                false,
            ),
            (
                "incomplete fill",
                format!(
                    "{SETUP}\n{}\n{}",
                    projected.0.replace(
                        "heights[k] = sample(i)",
                        "if i ~= 22 then heights[k] = sample(i) end"
                    ),
                    projected.1
                ),
                false,
            ),
            (
                "writer not reached",
                format!("{SETUP}\nif flag then {} end\n{}", projected.0, projected.1),
                false,
            ),
            (
                "table reassignment",
                format!("{SETUP}\n{}\nheights = {{}}\n{}", projected.0, projected.1),
                false,
            ),
            (
                "nil value",
                format!(
                    "{}\n{}\n{}",
                    SETUP
                        .replace("number", "number?")
                        .replace("return 1", "if from_runtime then return nil end return 1"),
                    projected.0,
                    projected.1
                ),
                false,
            ),
            (
                "binder shadow",
                format!(
                    "{SETUP}\n{}\n{}",
                    projected.0,
                    projected.1.replace(
                        r#"local k = "TestFont" .. i"#,
                        r#"local i = i + 1; local k = "TestFont" .. i"#
                    )
                ),
                false,
            ),
        ] {
            let mut workspace = VirtualWorkspace::new();
            let mut config = Emmyrc::default();
            config.gmod.enabled = true;
            config.gmod.infer_dynamic_fields = true;
            workspace.update_emmyrc(config);
            workspace.enable_check(DiagnosticCode::NeedCheckNil);
            let file = workspace.def_file("lua/autorun/sh_projection.lua", script.as_str());
            if name == "table reassignment" {
                // The replacement is wholly unknown, so the nilability
                // diagnostic alone can't tell whether the old certificate leaked.
                let db = workspace.analysis.compilation.get_db();
                let tree = db.get_vfs().get_syntax_tree(&file).expect("fixture tree");
                let root = tree.get_red_root();
                let initial = root
                    .descendants()
                    .find_map(LuaTableExpr::cast)
                    .expect("first table initializer");
                let read = root
                    .descendants()
                    .filter_map(LuaIndexExpr::cast)
                    .last()
                    .expect("last index is the consumer");
                assert!(!private_numeric_loop_covers_read(
                    db,
                    file,
                    &InFiled::new(file, initial.get_range()),
                    &LuaIndexMemberExpr::IndexExpr(read),
                ));
                continue;
            }
            let (line, site) = script
                .lines()
                .enumerate()
                .find_map(|(line, text)| {
                    text.find("height * 2")
                        .map(|column| (line as u32, column as u32))
                })
                .expect("exact consumer span in fixture");
            let diagnostics = workspace
                .analysis
                .diagnose_file(file, CancellationToken::new())
                .expect("fixture diagnostics");
            let code = Some(NumberOrString::String(
                DiagnosticCode::NeedCheckNil.get_name().to_owned(),
            ));
            let warns_at_read = diagnostics.iter().any(|diagnostic| {
                diagnostic.code == code
                    && diagnostic.range.start.line == line
                    && diagnostic.range.end.line == line
                    && diagnostic.range.start.character < site + 6
                    && diagnostic.range.end.character > site
            });
            assert_eq!(warns_at_read, !clean, "{name}: {diagnostics:?}");
        }
    }
}
