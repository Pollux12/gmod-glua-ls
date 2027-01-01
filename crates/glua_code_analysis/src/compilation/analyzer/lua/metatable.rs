use glua_parser::{
    BinaryOperator, LuaAstNode, LuaCallExpr, LuaClosureExpr, LuaExpr, LuaFuncStat, LuaIndexKey,
    LuaNameExpr, LuaNameToken, LuaTableExpr, LuaTableField, LuaVarExpr,
};

use super::StatementWrite;
use super::stats::register_positional_instance_members;
use crate::semantic::decl_value_expr;
use crate::{
    BoundMetatable, InFiled, LuaDeclExtra, LuaOperator, LuaOperatorMetaMethod, LuaOperatorOwner,
    LuaSignatureId, OperatorFunction, SetmetatableFactoryBinding,
};

use super::LuaAnalyzer;

pub(crate) fn is_debug_setmetatable_call(call_expr: &LuaCallExpr) -> bool {
    let Some(LuaExpr::IndexExpr(index_expr)) = call_expr.get_prefix_expr() else {
        return false;
    };
    let Some(LuaExpr::NameExpr(prefix)) = index_expr.get_prefix_expr() else {
        return false;
    };
    let names_debug = |name: LuaNameToken| name.get_name_text() == "debug";
    if !prefix.get_name_token().is_some_and(names_debug) {
        return false;
    }
    matches!(
        index_expr.get_index_key(),
        Some(LuaIndexKey::Name(name)) if name.get_name_text() == "setmetatable"
    )
}

pub(crate) fn is_any_setmetatable_call(call_expr: &LuaCallExpr) -> bool {
    call_expr.is_setmetatable() || is_debug_setmetatable_call(call_expr)
}

pub(crate) fn is_unshadowed_metatable_name(
    db: &crate::DbIndex,
    file_id: crate::FileId,
    name: &LuaNameExpr,
) -> bool {
    db.get_reference_index()
        .get_var_reference_decl(&file_id, name.get_range())
        .and_then(|decl_id| db.get_decl_index().get_decl(&decl_id))
        .is_none_or(|decl| !decl.is_local())
}

/// The parser's shape test also queues derivations, where reference facts
/// aren't available. Only an unshadowed call may publish the special effects.
pub(crate) fn is_bound_setmetatable_call(
    db: &crate::DbIndex,
    file_id: crate::FileId,
    call_expr: &LuaCallExpr,
) -> bool {
    if call_expr.is_setmetatable() {
        return true;
    }
    if !is_debug_setmetatable_call(call_expr) {
        return false;
    }
    let Some(LuaExpr::IndexExpr(index)) = call_expr.get_prefix_expr() else {
        return false;
    };
    let Some(LuaExpr::NameExpr(name)) = index.get_prefix_expr() else {
        return false;
    };
    is_unshadowed_metatable_name(db, file_id, &name)
}

pub fn analyze_setmetatable(analyzer: &mut LuaAnalyzer, call_expr: LuaCallExpr) -> Option<()> {
    let arg_list = call_expr.get_args_list()?;
    let args = arg_list.get_args().collect::<Vec<_>>();

    if args.len() != 2 {
        return Some(());
    }

    let table = args[0].clone();
    let metatable = args[1].clone();

    let file_id = analyzer.file_id;
    let metatable_range = resolve_metatable_backing_table(analyzer, &metatable).or_else(|| {
        matches!(metatable, LuaExpr::CallExpr(_))
            .then(|| inferred_table_range(analyzer, &metatable))
            .flatten()
    });
    let included_table = included_table_call_range(analyzer, &table);
    let Some(metatable_range) = metatable_range else {
        let opaque = BoundMetatable::Opaque(InFiled::new(file_id, metatable.get_range()));
        for table in resolve_metatable_backing_table(analyzer, &table)
            .into_iter()
            .chain(included_table)
        {
            let sort_key = writer_sort_key(analyzer);
            analyzer.write(StatementWrite::AddMetatable {
                table,
                metatable: opaque.clone(),
                file_id,
                sort_key,
            });
        }
        return Some(());
    };
    if let Some(included_table) = included_table {
        let sort_key = writer_sort_key(analyzer);
        analyzer.write(StatementWrite::AddMetatable {
            table: included_table,
            metatable: BoundMetatable::Table(metatable_range.clone()),
            file_id,
            sort_key,
        });
    }
    if let Some(instance_range) = resolve_metatable_backing_table(analyzer, &table)
        && let Some(instance_literal) = table_expr_from_range(analyzer, &instance_range)
    {
        register_positional_instance_members(analyzer, &instance_literal);
    }
    let writer_sort_key = writer_sort_key(analyzer);

    analyzer.write(StatementWrite::AddMetatable {
        table: InFiled::new(file_id, table.get_range()),
        metatable: BoundMetatable::Table(metatable_range.clone()),
        file_id,
        sort_key: writer_sort_key.clone(),
    });

    if let Some(binding) = setmetatable_factory_binding(
        analyzer,
        &call_expr,
        &table,
        &metatable,
        metatable_range.clone(),
    ) {
        analyzer.write(StatementWrite::AddFactoryBinding(binding));
    }

    if let Some(backing_table) = resolve_metatable_backing_table(analyzer, &table) {
        analyzer.write(StatementWrite::AddMetatable {
            table: backing_table,
            metatable: BoundMetatable::Table(metatable_range.clone()),
            file_id,
            sort_key: writer_sort_key,
        });
    }

    let metatable_table = match metatable {
        LuaExpr::TableExpr(table) => Some(table),
        _ => table_expr_from_range(analyzer, &metatable_range),
    };
    if let Some(metatable) = metatable_table {
        let operator_owner = LuaOperatorOwner::Table(metatable_range);
        for field in metatable.get_fields() {
            analyze_metable_field(analyzer, &field, &operator_owner);
        }
    }

    Some(())
}

/// Ordering key for the writing file, so several writers of one table literal resolve the same
/// way in a cold build and an incremental session.
fn writer_sort_key(analyzer: &LuaAnalyzer) -> std::sync::Arc<str> {
    analyzer.db.get_vfs().file_order_key(&analyzer.file_id)
}

fn setmetatable_factory_binding(
    analyzer: &mut LuaAnalyzer,
    call_expr: &LuaCallExpr,
    table: &LuaExpr,
    metatable: &LuaExpr,
    metatable_range: InFiled<rowan::TextRange>,
) -> Option<SetmetatableFactoryBinding> {
    let valid_metatable = match metatable {
        LuaExpr::NameExpr(_) => true,
        LuaExpr::TableExpr(table_expr) => table_expr.get_fields().any(|field| {
            matches!(
                field.get_field_key(),
                Some(glua_parser::LuaIndexKey::Name(key)) if key.get_name_text() == "__index"
            ) && matches!(
                field.get_value_expr(),
                Some(LuaExpr::NameExpr(name)) if name.get_name_text().as_deref() == Some("self")
            )
        }),
        _ => false,
    };
    if !valid_metatable {
        return None;
    }

    let local_name = match table {
        LuaExpr::NameExpr(table_name) => {
            let decl_id = analyzer
                .db
                .get_reference_index()
                .get_var_reference_decl(&analyzer.file_id, table_name.get_range())?;
            let decl = analyzer.db.get_decl_index().get_decl(&decl_id)?;
            if !decl.is_local() {
                return None;
            }
            Some(table_name.get_name_text()?)
        }
        // An inline literal can only transfer its own fields; an empty one
        // transfers nothing, and recording a binding for it would still make
        // the writing file re-derive whenever the metatable's file shifts.
        LuaExpr::TableExpr(literal) if literal.get_fields().next().is_none() => return None,
        LuaExpr::TableExpr(_) => None,
        _ => return None,
    };

    let (table_range, conditional) = match resolve_metatable_backing_table(analyzer, table) {
        Some(range) => (range, false),
        None => (factory_local_literal(analyzer, table)?, true),
    };
    let function_scope = analyzer
        .db
        .get_member_index()
        .enclosing_function_scope_range(analyzer.file_id, call_expr.get_position())?;

    Some(SetmetatableFactoryBinding {
        file_id: analyzer.file_id,
        table_range,
        metatable_range,
        local_name,
        conditional,
        call_position: call_expr.get_position(),
        function_scope,
    })
}

fn factory_local_literal(
    analyzer: &mut LuaAnalyzer,
    table: &LuaExpr,
) -> Option<InFiled<rowan::TextRange>> {
    let crate::LuaType::Union(union) = analyzer.infer_expr(table).ok()? else {
        return None;
    };
    let refs = analyzer.db.get_reference_index();
    let local = refs.get_var_reference_decl(&analyzer.file_id, table.get_range())?;
    let mut literals = union.types().filter_map(|arm| {
        let crate::LuaType::TableConst(range) = arm else {
            return None;
        };
        let literal = table_expr_from_range(analyzer, range)?;
        let assignment = literal.get_parent::<glua_parser::LuaAssignStat>()?;
        let (vars, values) = assignment.get_var_and_expr_list();
        let index = values
            .iter()
            .position(|value| value.get_range() == range.value)?;
        let target =
            refs.get_var_reference_decl(&analyzer.file_id, vars.get(index)?.get_range())?;
        (target == local).then_some(range.clone())
    });
    let literal = literals.next()?;
    literals.next().is_none().then_some(literal)
}

/// The range of the `include(...)` call whose result `table` is, directly or through a local
/// that is never reassigned. The included file's returned table is the one the metatable lands on.
fn included_table_call_range(
    analyzer: &LuaAnalyzer,
    table: &LuaExpr,
) -> Option<InFiled<rowan::TextRange>> {
    match table {
        LuaExpr::ParenExpr(paren_expr) => {
            included_table_call_range(analyzer, &paren_expr.get_expr()?)
        }
        LuaExpr::CallExpr(call_expr) => {
            let Some(LuaExpr::NameExpr(callee)) = call_expr.get_prefix_expr() else {
                return None;
            };
            (callee.get_name_text()? == "include")
                .then(|| InFiled::new(analyzer.file_id, call_expr.get_range()))
        }
        LuaExpr::NameExpr(name_expr) => {
            let decl_id = analyzer
                .db
                .get_reference_index()
                .get_var_reference_decl(&analyzer.file_id, name_expr.get_range())?;
            let decl = analyzer.db.get_decl_index().get_decl(&decl_id)?;
            let is_mutated = analyzer
                .db
                .get_reference_index()
                .get_decl_references(&analyzer.file_id, &decl_id)
                .is_some_and(|references| references.mutable);
            if !decl.is_local() || is_mutated {
                return None;
            }
            included_table_call_range(analyzer, &decl_value_expr(&analyzer.db, decl_id)?)
        }
        _ => None,
    }
}

fn resolve_metatable_backing_table(
    analyzer: &mut LuaAnalyzer,
    table: &LuaExpr,
) -> Option<InFiled<rowan::TextRange>> {
    table_backing_range_from_expr(analyzer, table)
}

fn table_backing_range_from_expr(
    analyzer: &mut LuaAnalyzer,
    expr: &LuaExpr,
) -> Option<InFiled<rowan::TextRange>> {
    match expr {
        LuaExpr::TableExpr(table_expr) => {
            Some(InFiled::new(analyzer.file_id, table_expr.get_range()))
        }
        LuaExpr::ParenExpr(paren_expr) => {
            table_backing_range_from_expr(analyzer, &paren_expr.get_expr()?)
        }
        LuaExpr::BinaryExpr(binary_expr)
            if binary_expr.get_op_token().map(|op| op.get_op()) == Some(BinaryOperator::OpOr) =>
        {
            let (_, right) = binary_expr.get_exprs()?;
            table_backing_range_from_expr(analyzer, &right)
        }
        LuaExpr::NameExpr(name_expr) => {
            let decl_id = analyzer
                .db
                .get_reference_index()
                .get_var_reference_decl(&analyzer.file_id, name_expr.get_range())?;
            let decl = analyzer.db.get_decl_index().get_decl(&decl_id)?;
            if !decl.is_local() {
                return inferred_table_range(analyzer, expr);
            }

            let receiver_signature_id = match &decl.extra {
                LuaDeclExtra::Param {
                    idx: 0,
                    signature_id,
                    ..
                } => Some(*signature_id),
                LuaDeclExtra::ImplicitSelf { .. } => name_expr
                    .syntax()
                    .ancestors()
                    .find_map(LuaClosureExpr::cast)
                    .map(|closure| LuaSignatureId::from_closure(analyzer.file_id, &closure)),
                _ => None,
            };
            let is_mutated = analyzer
                .db
                .get_reference_index()
                .get_decl_references(&analyzer.file_id, &decl_id)
                .is_some_and(|references| references.mutable);
            if let Some(signature_id) = receiver_signature_id {
                if is_mutated {
                    return None;
                }

                return receiver_owner_table_range(analyzer, name_expr, signature_id);
            }
            // A reassigned local holds the table its last write left, not its initializer.
            if is_mutated {
                return inferred_table_range(analyzer, expr);
            }

            let value_expr = decl_value_expr(&analyzer.db, decl_id)?;
            table_backing_range_from_expr(analyzer, &value_expr)
        }
        LuaExpr::IndexExpr(_) => inferred_table_range(analyzer, expr),
        _ => None,
    }
}

fn table_expr_from_range(
    analyzer: &LuaAnalyzer,
    range: &InFiled<rowan::TextRange>,
) -> Option<LuaTableExpr> {
    if range.file_id != analyzer.file_id {
        return None;
    }

    let root = analyzer
        .db
        .get_vfs()
        .syntax_tree_around(&range.file_id, range.value)?
        .get_red_root();
    root.token_at_offset(range.value.start())
        .right_biased()?
        .parent_ancestors()
        .find_map(LuaTableExpr::cast)
        .filter(|table| table.get_range() == range.value)
}

fn inferred_table_range(
    analyzer: &mut LuaAnalyzer,
    expr: &LuaExpr,
) -> Option<InFiled<rowan::TextRange>> {
    single_table_range(&analyzer.infer_expr(expr).ok()?)
}

/// The one table literal every arm of `typ` is, or is an instance of. An arm
/// nothing is known about says nothing against it.
fn single_table_range(typ: &crate::LuaType) -> Option<InFiled<rowan::TextRange>> {
    match typ {
        crate::LuaType::TableConst(range) => Some(range.clone()),
        crate::LuaType::Instance(instance) => match instance.get_base() {
            crate::LuaType::TableConst(range) => Some(range.clone()),
            _ => Some(instance.get_range().clone()),
        },
        crate::LuaType::Union(union) => {
            let mut ranges = union
                .types()
                .filter(|arm| !arm.is_unknown() && !arm.is_any())
                .map(single_table_range);
            let first = ranges.next()??;
            ranges
                .all(|range| range.as_ref() == Some(&first))
                .then_some(first)
        }
        _ => None,
    }
}

fn receiver_owner_table_range(
    analyzer: &mut LuaAnalyzer,
    name_expr: &LuaNameExpr,
    signature_id: LuaSignatureId,
) -> Option<InFiled<rowan::TextRange>> {
    let signature = analyzer.db.get_signature_index().get(&signature_id)?;
    if signature.is_colon_define {
        let func_stat = name_expr.syntax().ancestors().find_map(LuaFuncStat::cast)?;
        let LuaVarExpr::IndexExpr(func_name) = func_stat.get_func_name()? else {
            return None;
        };
        return table_backing_range_from_expr(analyzer, &func_name.get_prefix_expr()?);
    }

    let closure = name_expr.syntax().ancestors().find_map(|node| {
        let closure = LuaClosureExpr::cast(node)?;
        (LuaSignatureId::from_closure(analyzer.file_id, &closure) == signature_id)
            .then_some(closure)
    })?;
    let field = closure.syntax().parent().and_then(LuaTableField::cast)?;
    let LuaIndexKey::Name(key) = field.get_field_key()? else {
        return None;
    };
    if !matches!(
        LuaOperatorMetaMethod::from_metatable_name(key.get_name_text()),
        Some(LuaOperatorMetaMethod::Call)
    ) {
        return None;
    }

    let table = field.syntax().parent().and_then(LuaTableExpr::cast)?;
    if let Some(target) =
        crate::semantic::setmetatable_target_of_literal(analyzer.db, analyzer.file_id, &table)
    {
        return table_backing_range_from_expr(analyzer, &target);
    }
    Some(InFiled::new(analyzer.file_id, table.get_range()))
}

fn analyze_metable_field(
    analyzer: &mut LuaAnalyzer,
    field: &LuaTableField,
    operator_owner: &LuaOperatorOwner,
) -> Option<()> {
    let field_name = match field.get_field_key()? {
        LuaIndexKey::Name(n) => n.get_name_text().to_string(),
        LuaIndexKey::String(s) => s.get_value(),
        _ => return None,
    };

    let meta_method = LuaOperatorMetaMethod::from_metatable_name(&field_name)?;
    let field_value = field.get_value_expr()?;
    let file_id = analyzer.file_id;

    let signature_id = match field_value {
        LuaExpr::ClosureExpr(closure) => LuaSignatureId::from_closure(file_id, &closure),
        _ => {
            let operator_func = match analyzer.infer_expr(&field_value).ok()? {
                crate::LuaType::Signature(signature_id) => {
                    OperatorFunction::Signature(signature_id)
                }
                crate::LuaType::DocFunction(func) => OperatorFunction::Func(func),
                _ => return None,
            };

            let operator = LuaOperator::new(
                operator_owner.clone(),
                meta_method,
                file_id,
                field.get_range(),
                operator_func,
            );
            analyzer.write(StatementWrite::AddOperator(operator));
            return Some(());
        }
    };

    let operator = LuaOperator::new(
        operator_owner.clone(),
        meta_method,
        file_id,
        field.get_range(),
        OperatorFunction::Signature(signature_id),
    );
    analyzer.write(StatementWrite::AddOperator(operator));

    Some(())
}
