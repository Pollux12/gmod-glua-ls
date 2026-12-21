use glua_parser::{LuaExpr, LuaUnaryExpr, UnaryOperator};

use crate::{
    FileId, LuaInferCache, TypeOps,
    db_index::{DbIndex, LuaOperatorMetaMethod, LuaType},
};

use super::{
    InferFailReason, InferResult, get_custom_type_operator, infer_expr, infer_metamethod_result,
};

pub fn infer_unary_expr(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    unary_expr: LuaUnaryExpr,
) -> InferResult {
    let op = unary_expr
        .get_op_token()
        .ok_or(InferFailReason::None)?
        .get_op();
    let inner_expr = unary_expr.get_expr().ok_or(InferFailReason::None)?;
    let inner_type = infer_expr(db, cache, inner_expr.clone())?;
    let site = Some((cache.get_file_id(), &inner_expr));
    match op {
        UnaryOperator::OpNot => infer_unary_expr_not(inner_type),
        UnaryOperator::OpLen => {
            infer_metamethod_result(db, &inner_type, LuaOperatorMetaMethod::Len, site)
                .unwrap_or(Ok(LuaType::Integer))
        }
        UnaryOperator::OpUnm => infer_unary_expr_unm(db, inner_type, site),
        // GMod: unreachable — Lua 5.3+ operator disabled in parser
        UnaryOperator::OpBNot => infer_unary_expr_bnot(db, inner_type, site),
        UnaryOperator::OpNop => Ok(inner_type),
    }
}

fn infer_unary_custom_operator(
    db: &DbIndex,
    inner: &LuaType,
    op: LuaOperatorMetaMethod,
    site: Option<(FileId, &LuaExpr)>,
) -> InferResult {
    let operators = get_custom_type_operator(db, inner.clone(), op);
    if let Some(operators) = operators {
        for operator in operators {
            if let Ok(res) = operator.get_result(db) {
                return Ok(res);
            }
        }
    }

    if let Some(result) = infer_metamethod_result(db, inner, op, site) {
        return result;
    }

    match op {
        LuaOperatorMetaMethod::Unm => {
            if inner.is_unknown() {
                // Unresolved operand, so the negation is unresolved as well.
                Ok(LuaType::Unknown)
            } else if inner.is_any() {
                Ok(LuaType::Any)
            } else {
                Ok(LuaType::Number)
            }
        }
        // GMod: unreachable — Lua 5.3+ operator disabled in parser
        LuaOperatorMetaMethod::BNot => Ok(LuaType::Integer),
        _ => Ok(LuaType::Nil),
    }
}

fn infer_unary_expr_not(inner_type: LuaType) -> InferResult {
    match inner_type {
        LuaType::BooleanConst(b) => Ok(LuaType::BooleanConst(!b)),
        _ => Ok(LuaType::Boolean),
    }
}

fn infer_unary_expr_unm(
    db: &DbIndex,
    inner_type: LuaType,
    site: Option<(FileId, &LuaExpr)>,
) -> InferResult {
    match inner_type {
        LuaType::IntegerConst(i) => Ok(LuaType::IntegerConst(-i)),
        LuaType::DocIntegerConst(i) => Ok(LuaType::DocIntegerConst(-i)),
        LuaType::FloatConst(f) => Ok(LuaType::FloatConst(-f)),
        LuaType::Integer => Ok(LuaType::Integer),
        LuaType::Union(union) => union
            .types()
            .map(|member| infer_unary_expr_unm(db, member.clone(), site))
            .try_fold(LuaType::Never, |result, member| {
                Ok(TypeOps::Union.apply(db, &result, &member?))
            }),
        _ => infer_unary_custom_operator(db, &inner_type, LuaOperatorMetaMethod::Unm, site),
    }
}

fn infer_unary_expr_bnot(
    db: &DbIndex,
    inner_type: LuaType,
    site: Option<(FileId, &LuaExpr)>,
) -> InferResult {
    match inner_type {
        LuaType::IntegerConst(i) => Ok(LuaType::IntegerConst(!i)),
        _ => infer_unary_custom_operator(db, &inner_type, LuaOperatorMetaMethod::BNot, site),
    }
}
