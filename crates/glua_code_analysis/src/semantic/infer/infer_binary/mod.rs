mod infer_binary_and;
mod infer_binary_or;

use glua_parser::{BinaryOperator, LuaAstNode, LuaBinaryExpr, LuaExpr, LuaIndexKey, LuaNameExpr};
pub(crate) use infer_binary_and::infer_binary_expr_and;
use infer_binary_and::special_and_rule;
use infer_binary_or::{infer_binary_expr_or, special_or_rule};
use smol_str::SmolStr;

use crate::{
    FileId, LuaInferCache, TypeOps, check_type_compact,
    db_index::{DbIndex, LuaOperatorMetaMethod, LuaType},
    get_real_type,
};

use super::{
    InferFailReason, InferResult, get_custom_type_operator, infer_expr, infer_metamethod_result,
};

type BinarySite<'a> = Option<(FileId, &'a LuaExpr, &'a LuaExpr)>;

pub fn infer_binary_expr(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    expr: LuaBinaryExpr,
) -> InferResult {
    let op = expr.get_op_token().ok_or(InferFailReason::None)?.get_op();
    let (left, right) = expr.get_exprs().ok_or(InferFailReason::None)?;

    // A field self-bootstrap `X.y = X.y or {}` always answers with the fresh
    // table: the left read is the slot being defined, so it cannot inform its
    // own definition (see `special_or_rule`, which discards it unconditionally
    // for this shape). Inferring it first would merge every writer the slot
    // holds so far — and walk the flow chain behind it — on every write, only
    // to throw the answer away, so N same-slot bootstraps cost O(N^2). The
    // table literal alone is the same answer `special_or_rule` returns below.
    //
    // Bare names are excluded: `is_self_referential_bootstrap` now resolves name
    // targets (local/param/declared-global gate), so the unresolved-global arms
    // ahead of the bootstrap check keep precedence for them and the narrow
    // idiom keeps its cheap left read. An index read is never an unresolved
    // global, so those checks are provably inert for it and skipping them
    // changes nothing.
    //
    // Computed keys are excluded too: only an `Expr`-keyed member read bumps
    // the sibling-merge counter the walk uses to queue settled re-derivation,
    // so inferring one has an observable side effect this must preserve.
    if op == BinaryOperator::OpOr
        && matches!(
            &left,
            LuaExpr::IndexExpr(index) if matches!(
                index.get_index_key(),
                Some(
                    LuaIndexKey::Name(_)
                        | LuaIndexKey::String(_)
                        | LuaIndexKey::Integer(_)
                        | LuaIndexKey::Idx(_)
                )
            )
        )
        && matches!(&right, LuaExpr::TableExpr(table) if table.is_empty())
        && infer_binary_or::is_self_referential_bootstrap(db, cache, &left)
    {
        return infer_expr(db, cache, right);
    }

    let left_type = match infer_expr(db, cache, left.clone()) {
        Ok(ty) => ty,
        Err(err) => {
            if op == BinaryOperator::OpOr {
                if let Some(ty) = infer_binary_or::try_bootstrap_or(db, cache, &left, &right, &err)
                {
                    return Ok(ty);
                }
            }
            return Err(err);
        }
    };
    let right_type = infer_expr(db, cache, right.clone())?;
    let (left_type, right_type) = if folds_constants(op)
        && !(is_constant_expr(db, cache, &left) && is_constant_expr(db, cache, &right))
    {
        (
            crate::db_index::widen_literal_type_for_assignment(&left_type),
            crate::db_index::widen_literal_type_for_assignment(&right_type),
        )
    } else {
        (left_type, right_type)
    };
    let mut site = None;
    let real_left_type = get_real_type(db, &left_type);
    let real_right_type = get_real_type(db, &right_type);
    let left_type_ref = real_left_type.unwrap_or(&left_type);
    let right_type_ref = real_right_type.unwrap_or(&right_type);

    match op {
        BinaryOperator::OpOr => {
            if let Some(ty) = special_or_rule(db, cache, left_type_ref, right_type_ref, left, right)
            {
                return Ok(ty);
            }
        }
        BinaryOperator::OpAnd => {
            if let Some(ty) = special_and_rule(db, left_type_ref, right_type_ref, left, right) {
                return Ok(ty);
            }
        }
        _ => {
            site = Some((cache.get_file_id(), &left, &right));
            if let Some(ty) = infer_union_binary_expr(db, op, left_type_ref, right_type_ref, site) {
                return Ok(ty);
            }
        }
    }

    let (left_ty, right_ty) = match (real_left_type.is_some(), real_right_type.is_some()) {
        (true, true) => (left_type_ref.clone(), right_type_ref.clone()),
        (true, false) => (left_type_ref.clone(), right_type),
        (false, true) => (left_type, right_type_ref.clone()),
        (false, false) => (left_type, right_type),
    };
    infer_binary_expr_type(db, left_ty, right_ty, op, site)
}

fn folds_constants(op: BinaryOperator) -> bool {
    matches!(
        op,
        BinaryOperator::OpAdd
            | BinaryOperator::OpSub
            | BinaryOperator::OpMul
            | BinaryOperator::OpDiv
            | BinaryOperator::OpIDiv
            | BinaryOperator::OpMod
            | BinaryOperator::OpPow
            | BinaryOperator::OpConcat
    )
}

/// Whether `expr` has the same value every time it runs: literals and
/// operators over them, read directly or through a local only its initializer
/// assigns. Only such operands fold to a constant. A constant read from a
/// variable or field is the value one run left there, and folding it would let
/// a value computed from its own previous value count up without end.
fn is_constant_expr(db: &DbIndex, cache: &mut LuaInferCache, expr: &LuaExpr) -> bool {
    if matches!(expr, LuaExpr::LiteralExpr(_)) {
        return true;
    }
    let syntax_id = expr.get_syntax_id();
    if let Some(constant) = cache.tracked_get(|cache| &mut cache.constant_expr_cache, &syntax_id) {
        return constant;
    }
    #[cfg(test)]
    CONSTANT_EXPR_CLASSIFICATIONS.with(|count| count.set(count.get() + 1));
    let frame = crate::db_index::derivation::open_frame();
    let constant = match expr {
        LuaExpr::ParenExpr(paren) => paren
            .get_expr()
            .is_some_and(|inner| is_constant_expr(db, cache, &inner)),
        LuaExpr::UnaryExpr(unary) => unary
            .get_expr()
            .is_some_and(|inner| is_constant_expr(db, cache, &inner)),
        LuaExpr::BinaryExpr(binary) => binary.get_exprs().is_some_and(|(left, right)| {
            is_constant_expr(db, cache, &left) && is_constant_expr(db, cache, &right)
        }),
        LuaExpr::NameExpr(name) => constant_local_initializer(db, cache.get_file_id(), name)
            .is_some_and(|initializer| is_constant_expr(db, cache, &initializer)),
        _ => false,
    };
    cache.tracked_insert(
        |cache| &mut cache.constant_expr_cache,
        syntax_id,
        constant,
        frame,
    );
    constant
}

#[cfg(test)]
thread_local! {
    /// Constant-expression classifications that missed the memo, on this
    /// thread: a count, so the guard against re-walking shared initializers
    /// does not depend on how loaded the machine is.
    pub(crate) static CONSTANT_EXPR_CLASSIFICATIONS: std::cell::Cell<u64> =
        const { std::cell::Cell::new(0) };
}

/// The initializer of the local `name` reads, when nothing else assigns it.
fn constant_local_initializer(
    db: &DbIndex,
    file_id: FileId,
    name: &LuaNameExpr,
) -> Option<LuaExpr> {
    let decl = db
        .get_decl_index()
        .get_decl_tree(&file_id)?
        .find_local_decl(&name.get_name_text()?, name.get_position())?;
    if !decl.is_local()
        || db
            .get_reference_index()
            .get_decl_references(&file_id, &decl.get_id())
            .is_some_and(|references| references.is_written_after_declaration(decl.get_position()))
    {
        return None;
    }
    let root = name.syntax().ancestors().last()?;
    LuaExpr::cast(
        decl.get_initializer()?
            .get_expr_syntax_id()
            .to_node_from_root(&root)?,
    )
}

fn infer_union_binary_expr(
    db: &DbIndex,
    op: BinaryOperator,
    left_type: &LuaType,
    right_type: &LuaType,
    site: BinarySite<'_>,
) -> Option<LuaType> {
    let (u, other, is_left_union) = if let LuaType::Union(u) = left_type {
        (u, right_type, true)
    } else if let LuaType::Union(u) = right_type {
        (u, left_type, false)
    } else {
        return None;
    };

    // A `nil` arm makes arithmetic or concatenation raise rather than yield a value,
    // unless the other operand's metamethod takes `nil`.
    let raises_on_nil = folds_constants(op) && !has_operator_taking_nil(db, other, op);
    // Only clone on an actual call instead of cloning up front
    let inferred = u
        .types()
        .filter(|ty| !(raises_on_nil && ty.is_nil()))
        .filter_map(|ty| {
            let (left, right) = if is_left_union {
                (ty.clone(), other.clone())
            } else {
                (other.clone(), ty.clone())
            };
            // The other operand may be a union too: each pair of arms is its own operation.
            infer_union_binary_expr(db, op, &left, &right, site)
                .map(Ok)
                .unwrap_or_else(|| infer_binary_expr_type(db, left, right, op, site))
                .ok()
        })
        .reduce(|left, right| TypeOps::Union.apply(db, &left, &right));
    // Every member failed: pin the escape value instead of returning the seed.
    Some(inferred.unwrap_or(LuaType::Unknown))
}

fn has_operator_taking_nil(db: &DbIndex, operand: &LuaType, op: BinaryOperator) -> bool {
    let meta_method = match op {
        BinaryOperator::OpAdd => LuaOperatorMetaMethod::Add,
        BinaryOperator::OpSub => LuaOperatorMetaMethod::Sub,
        BinaryOperator::OpMul => LuaOperatorMetaMethod::Mul,
        BinaryOperator::OpDiv => LuaOperatorMetaMethod::Div,
        BinaryOperator::OpMod => LuaOperatorMetaMethod::Mod,
        BinaryOperator::OpPow => LuaOperatorMetaMethod::Pow,
        BinaryOperator::OpConcat => LuaOperatorMetaMethod::Concat,
        _ => return false,
    };
    let arms = match operand {
        LuaType::Union(union) => union.types().cloned().collect::<Vec<_>>(),
        _ => vec![operand.clone()],
    };
    arms.into_iter().any(|arm| {
        arm.is_custom_type()
            && get_custom_type_operator(db, arm, meta_method).is_some_and(|operators| {
                operators.iter().any(|operator| {
                    check_type_compact(db, &operator.get_operand(db), &LuaType::Nil).is_ok()
                })
            })
    })
}

fn infer_binary_expr_type(
    db: &DbIndex,
    left_type: LuaType,
    right_type: LuaType,
    op: BinaryOperator,
    site: BinarySite<'_>,
) -> InferResult {
    match op {
        BinaryOperator::OpAdd => infer_binary_expr_add(db, left_type, right_type, site),
        BinaryOperator::OpSub => infer_binary_expr_sub(db, left_type, right_type, site),
        BinaryOperator::OpMul => infer_binary_expr_mul(db, left_type, right_type, site),
        BinaryOperator::OpDiv => infer_binary_expr_div(db, left_type, right_type, site),
        BinaryOperator::OpMod => infer_binary_expr_mod(db, left_type, right_type, site),
        BinaryOperator::OpPow => infer_binary_expr_pow(db, left_type, right_type, site),
        BinaryOperator::OpConcat => infer_binary_expr_concat(db, left_type, right_type, site),
        BinaryOperator::OpOr => infer_binary_expr_or(db, left_type, right_type),
        BinaryOperator::OpAnd => infer_binary_expr_and(db, left_type, right_type),
        BinaryOperator::OpLt
        | BinaryOperator::OpLe
        | BinaryOperator::OpGt
        | BinaryOperator::OpGe
        | BinaryOperator::OpEq
        | BinaryOperator::OpNe => infer_cmp_expr(db, left_type, right_type, op),
        _ => Ok(left_type),
    }
}

fn infer_binary_custom_operator(
    db: &DbIndex,
    left: &LuaType,
    right: &LuaType,
    op: LuaOperatorMetaMethod,
    site: BinarySite<'_>,
) -> InferResult {
    // An operand we could not resolve matches every overload, so it picks none.
    // Check whether left is a custom type first to avoid unnecessary clones
    if left.is_custom_type()
        && !right.is_unknown()
        && let Some(operators) = get_custom_type_operator(db, left.clone(), op)
    {
        for operator in operators {
            let operand = operator.get_operand(db);
            if check_type_compact(db, &operand, right).is_ok() {
                return operator.get_result(db);
            }
        }
    }

    if right.is_custom_type()
        && !left.is_unknown()
        && let Some(operators) = get_custom_type_operator(db, right.clone(), op)
    {
        for operator in operators {
            let operand = operator.get_operand(db);
            if check_type_compact(db, &operand, left).is_ok() {
                return operator.get_result(db);
            }
        }
    }

    if let Some(result) =
        infer_metamethod_result(db, left, op, site.map(|(file, left, _)| (file, left))).or_else(
            || infer_metamethod_result(db, right, op, site.map(|(file, _, right)| (file, right))),
        )
    {
        return result;
    }

    match op {
        LuaOperatorMetaMethod::Add
        | LuaOperatorMetaMethod::Sub
        | LuaOperatorMetaMethod::Mul
        | LuaOperatorMetaMethod::Div
        | LuaOperatorMetaMethod::Mod
        | LuaOperatorMetaMethod::Pow => {
            // An operand we could not resolve leaves the result unresolved
            // too; `any` would claim the author opted out of checking.
            if left.is_unknown() || right.is_unknown() {
                return Ok(LuaType::Unknown);
            }
            // GMod overloads arithmetic on Vector/Angle/VMatrix, so unlike
            // plain Lua the answer is not necessarily a number.
            let unconstrained_operand = left.is_nil()
                || right.is_nil()
                || left.is_any()
                || right.is_any()
                || left.is_custom_type()
                || right.is_custom_type();
            if unconstrained_operand {
                Ok(LuaType::Any)
            } else {
                Ok(LuaType::Number)
            }
        }
        // GMod: unreachable — Lua 5.3+ operators disabled in parser
        LuaOperatorMetaMethod::IDiv
        | LuaOperatorMetaMethod::BAnd
        | LuaOperatorMetaMethod::BOr
        | LuaOperatorMetaMethod::BXor
        | LuaOperatorMetaMethod::Shl
        | LuaOperatorMetaMethod::Shr => Ok(LuaType::Integer),

        LuaOperatorMetaMethod::Concat => Ok(LuaType::String),
        _ => Err(InferFailReason::None),
    }
}

fn infer_binary_expr_add(
    db: &DbIndex,
    left: LuaType,
    right: LuaType,
    site: BinarySite<'_>,
) -> InferResult {
    if left.is_number() && right.is_number() {
        return match (&left, &right) {
            (LuaType::IntegerConst(int1), LuaType::IntegerConst(int2)) => {
                Ok(LuaType::IntegerConst(int1 + int2))
            }
            (LuaType::FloatConst(num1), LuaType::FloatConst(num2)) => {
                Ok(LuaType::FloatConst(num1 + num2))
            }
            (LuaType::IntegerConst(int1), LuaType::FloatConst(num2)) => {
                Ok(LuaType::FloatConst(*int1 as f64 + *num2))
            }
            (LuaType::FloatConst(num1), LuaType::IntegerConst(int2)) => {
                Ok(LuaType::FloatConst(*num1 + *int2 as f64))
            }
            _ => {
                if left.is_integer() && right.is_integer() {
                    Ok(LuaType::Integer)
                } else {
                    Ok(LuaType::Number)
                }
            }
        };
    }

    let sum_with_unknown = |unknown_side: &LuaType, other: &LuaType| {
        if unknown_side.is_nil() && has_operator_taking_nil(db, other, BinaryOperator::OpAdd) {
            None
        } else if other.is_number()
            || matches!(other, LuaType::DocIntegerConst(_))
            || other.is_custom_type()
        {
            Some(other.clone())
        } else if other.is_string() {
            Some(LuaType::Number)
        } else {
            Some(LuaType::Unknown)
        }
    };
    let sum = match (
        left.is_nil() || left.is_any() || left.is_unknown(),
        right.is_nil() || right.is_any() || right.is_unknown(),
    ) {
        (true, false) => sum_with_unknown(&left, &right),
        (false, true) => sum_with_unknown(&right, &left),
        _ => None,
    };
    if let Some(sum) = sum {
        return Ok(sum);
    }

    infer_binary_custom_operator(db, &left, &right, LuaOperatorMetaMethod::Add, site)
}

fn infer_binary_expr_sub(
    db: &DbIndex,
    left: LuaType,
    right: LuaType,
    site: BinarySite<'_>,
) -> InferResult {
    if left.is_number() && right.is_number() {
        return match (&left, &right) {
            (LuaType::IntegerConst(int1), LuaType::IntegerConst(int2)) => {
                Ok(LuaType::IntegerConst(int1 - int2))
            }
            (LuaType::FloatConst(num1), LuaType::FloatConst(num2)) => {
                Ok(LuaType::FloatConst(num1 - num2))
            }
            (LuaType::IntegerConst(int1), LuaType::FloatConst(num2)) => {
                Ok(LuaType::FloatConst(*int1 as f64 - *num2))
            }
            (LuaType::FloatConst(num1), LuaType::IntegerConst(int2)) => {
                Ok(LuaType::FloatConst(*num1 - *int2 as f64))
            }
            _ => {
                if left.is_integer() && right.is_integer() {
                    Ok(LuaType::Integer)
                } else {
                    Ok(LuaType::Number)
                }
            }
        };
    }

    infer_binary_custom_operator(db, &left, &right, LuaOperatorMetaMethod::Sub, site)
}

fn infer_binary_expr_mul(
    db: &DbIndex,
    left: LuaType,
    right: LuaType,
    site: BinarySite<'_>,
) -> InferResult {
    if left.is_number() && right.is_number() {
        return match (&left, &right) {
            (LuaType::IntegerConst(int1), LuaType::IntegerConst(int2)) => {
                Ok(LuaType::IntegerConst(int1 * int2))
            }
            (LuaType::FloatConst(num1), LuaType::FloatConst(num2)) => {
                Ok(LuaType::FloatConst(num1 * num2))
            }
            (LuaType::IntegerConst(int1), LuaType::FloatConst(num2)) => {
                Ok(LuaType::FloatConst(*int1 as f64 * *num2))
            }
            (LuaType::FloatConst(num1), LuaType::IntegerConst(int2)) => {
                Ok(LuaType::FloatConst(*num1 * *int2 as f64))
            }
            _ => {
                if left.is_integer() && right.is_integer() {
                    Ok(LuaType::Integer)
                } else {
                    Ok(LuaType::Number)
                }
            }
        };
    }

    infer_binary_custom_operator(db, &left, &right, LuaOperatorMetaMethod::Mul, site)
}

fn infer_binary_expr_div(
    db: &DbIndex,
    left: LuaType,
    right: LuaType,
    site: BinarySite<'_>,
) -> InferResult {
    if left.is_number() && right.is_number() {
        return match (&left, &right) {
            (LuaType::IntegerConst(int1), LuaType::IntegerConst(int2)) => {
                if *int2 != 0 {
                    if int1 % int2 != 0 {
                        return Ok(LuaType::FloatConst(*int1 as f64 / *int2 as f64));
                    } else {
                        return Ok(LuaType::IntegerConst(int1 / int2));
                    }
                }
                Ok(LuaType::Number)
            }
            (LuaType::FloatConst(num1), LuaType::FloatConst(num2)) => {
                if *num2 != 0.0 {
                    return Ok(LuaType::FloatConst(num1 / num2));
                }
                Ok(LuaType::Number)
            }
            (LuaType::IntegerConst(int1), LuaType::FloatConst(num2)) => {
                if *num2 != 0.0 {
                    return Ok(LuaType::FloatConst(*int1 as f64 / *num2));
                }
                Ok(LuaType::Number)
            }
            (LuaType::FloatConst(num1), LuaType::IntegerConst(int2)) => {
                if *int2 != 0 {
                    return Ok(LuaType::FloatConst(*num1 / *int2 as f64));
                }
                Ok(LuaType::Number)
            }
            _ => Ok(LuaType::Number),
        };
    }

    infer_binary_custom_operator(db, &left, &right, LuaOperatorMetaMethod::Div, site)
}

fn infer_binary_expr_mod(
    db: &DbIndex,
    left: LuaType,
    right: LuaType,
    site: BinarySite<'_>,
) -> InferResult {
    if left.is_integer() && right.is_integer() {
        return match (&left, &right) {
            (LuaType::IntegerConst(int1), LuaType::IntegerConst(int2)) => {
                if *int2 != 0 {
                    return Ok(LuaType::IntegerConst(int1 % int2));
                }
                Ok(LuaType::Integer)
            }
            _ => Ok(LuaType::Integer),
        };
    }

    infer_binary_custom_operator(db, &left, &right, LuaOperatorMetaMethod::Mod, site)
}

fn infer_binary_expr_pow(
    db: &DbIndex,
    left: LuaType,
    right: LuaType,
    site: BinarySite<'_>,
) -> InferResult {
    if left.is_number() && right.is_number() {
        return match (&left, &right) {
            (LuaType::IntegerConst(int1), LuaType::IntegerConst(int2)) => {
                if let Some(int3) = int1.checked_pow(*int2 as u32) {
                    Ok(LuaType::IntegerConst(int3))
                } else {
                    Ok(LuaType::Number)
                }
            }
            (LuaType::FloatConst(num1), LuaType::IntegerConst(num2)) => {
                Ok(LuaType::FloatConst(num1.powf(*num2 as f64)))
            }
            _ => Ok(LuaType::Number),
        };
    }

    infer_binary_custom_operator(db, &left, &right, LuaOperatorMetaMethod::Pow, site)
}

fn infer_binary_expr_concat(
    db: &DbIndex,
    left: LuaType,
    right: LuaType,
    site: BinarySite<'_>,
) -> InferResult {
    if left.is_number() || left.is_string() || right.is_number() || right.is_string() {
        match (&left, &right) {
            (LuaType::StringConst(s1), LuaType::StringConst(s2)) => {
                return Ok(LuaType::StringConst(
                    SmolStr::new(format!("{}{}", s1.as_str(), s2.as_str())).into(),
                ));
            }
            (LuaType::StringConst(s1), LuaType::IntegerConst(i)) => {
                return Ok(LuaType::StringConst(
                    SmolStr::new(format!("{}{}", s1.as_str(), i)).into(),
                ));
            }
            (LuaType::IntegerConst(i), LuaType::StringConst(s2)) => {
                return Ok(LuaType::StringConst(
                    SmolStr::new(format!("{}{}", i, s2.as_str())).into(),
                ));
            }
            _ => return Ok(LuaType::String),
        }
    }

    infer_binary_custom_operator(db, &left, &right, LuaOperatorMetaMethod::Concat, site)
}

fn infer_cmp_expr(_: &DbIndex, left: LuaType, right: LuaType, op: BinaryOperator) -> InferResult {
    match (left, right) {
        (LuaType::IntegerConst(i), LuaType::IntegerConst(j)) => {
            Ok(LuaType::BooleanConst(integer_cmp(i, j, op)))
        }
        (LuaType::IntegerConst(i), LuaType::DocIntegerConst(j)) => {
            Ok(LuaType::BooleanConst(integer_cmp(i, j, op)))
        }
        (LuaType::DocIntegerConst(i), LuaType::IntegerConst(j)) => {
            Ok(LuaType::BooleanConst(integer_cmp(i, j, op)))
        }
        (LuaType::DocIntegerConst(i), LuaType::DocIntegerConst(j)) => {
            Ok(LuaType::BooleanConst(integer_cmp(i, j, op)))
        }
        (LuaType::FloatConst(i), LuaType::FloatConst(j)) => {
            Ok(LuaType::BooleanConst(float_cmp(i, j, op)))
        }
        (LuaType::IntegerConst(i), LuaType::FloatConst(j)) => {
            Ok(LuaType::BooleanConst(float_cmp(i as f64, j, op)))
        }
        (LuaType::FloatConst(i), LuaType::IntegerConst(j)) => {
            Ok(LuaType::BooleanConst(float_cmp(i, j as f64, op)))
        }
        (LuaType::DocIntegerConst(i), LuaType::FloatConst(j)) => {
            Ok(LuaType::BooleanConst(float_cmp(i as f64, j, op)))
        }
        (LuaType::FloatConst(i), LuaType::DocIntegerConst(j)) => {
            Ok(LuaType::BooleanConst(float_cmp(i, j as f64, op)))
        }
        (LuaType::DocBooleanConst(i), LuaType::DocBooleanConst(j)) => match op {
            BinaryOperator::OpEq => Ok(LuaType::BooleanConst(i == j)),
            BinaryOperator::OpNe => Ok(LuaType::BooleanConst(i != j)),
            _ => Ok(LuaType::Boolean),
        },
        (LuaType::BooleanConst(i), LuaType::BooleanConst(j)) => match op {
            BinaryOperator::OpEq => Ok(LuaType::BooleanConst(i == j)),
            BinaryOperator::OpNe => Ok(LuaType::BooleanConst(i != j)),
            _ => Ok(LuaType::Boolean),
        },
        (LuaType::DocStringConst(i), LuaType::DocStringConst(j)) => match op {
            BinaryOperator::OpEq => Ok(LuaType::BooleanConst(i == j)),
            BinaryOperator::OpNe => Ok(LuaType::BooleanConst(i != j)),
            _ => Ok(LuaType::Boolean),
        },
        (LuaType::DocStringConst(i), LuaType::StringConst(j)) => match op {
            BinaryOperator::OpEq => Ok(LuaType::BooleanConst(i == j)),
            BinaryOperator::OpNe => Ok(LuaType::BooleanConst(i != j)),
            _ => Ok(LuaType::Boolean),
        },
        (LuaType::StringConst(i), LuaType::StringConst(j)) => match op {
            BinaryOperator::OpEq => Ok(LuaType::BooleanConst(i == j)),
            BinaryOperator::OpNe => Ok(LuaType::BooleanConst(i != j)),
            _ => Ok(LuaType::Boolean),
        },
        (LuaType::StringConst(i), LuaType::DocStringConst(j)) => match op {
            BinaryOperator::OpEq => Ok(LuaType::BooleanConst(i == j)),
            BinaryOperator::OpNe => Ok(LuaType::BooleanConst(i != j)),
            _ => Ok(LuaType::Boolean),
        },
        (LuaType::TableConst(i), LuaType::TableConst(j)) => match op {
            BinaryOperator::OpEq => Ok(LuaType::BooleanConst(i == j)),
            BinaryOperator::OpNe => Ok(LuaType::BooleanConst(i != j)),
            _ => Ok(LuaType::Boolean),
        },
        (left, right) if left.is_const() && right.is_const() => Ok(LuaType::BooleanConst(false)),
        _ => Ok(LuaType::Boolean),
    }
}

fn integer_cmp(left: i64, right: i64, op: BinaryOperator) -> bool {
    match op {
        BinaryOperator::OpGt => left > right,
        BinaryOperator::OpGe => left >= right,
        BinaryOperator::OpLt => left < right,
        BinaryOperator::OpLe => left <= right,
        BinaryOperator::OpEq => left == right,
        BinaryOperator::OpNe => left != right,
        _ => false,
    }
}

fn float_cmp(left: f64, right: f64, op: BinaryOperator) -> bool {
    match op {
        BinaryOperator::OpGt => left > right,
        BinaryOperator::OpGe => left >= right,
        BinaryOperator::OpLt => left < right,
        BinaryOperator::OpLe => left <= right,
        BinaryOperator::OpEq => left == right,
        BinaryOperator::OpNe => left != right,
        _ => false,
    }
}
