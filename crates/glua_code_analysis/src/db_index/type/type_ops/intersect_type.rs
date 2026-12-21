use rustc_hash::FxHashSet;
use std::sync::Arc;

use crate::{DbIndex, LuaType, LuaUnionType, get_real_type, semantic::is_sub_type_of};

pub fn intersect_type(db: &DbIndex, source: LuaType, target: LuaType) -> LuaType {
    intersect_type_ref(db, &source, &target)
}

fn intersect_type_ref(db: &DbIndex, source: &LuaType, target: &LuaType) -> LuaType {
    let real_type = get_real_type(db, source).unwrap_or(source);

    match (real_type, target) {
        // ANY & T = T
        (LuaType::Any, _) => target.clone(),
        (_, LuaType::Any) => real_type.clone(),
        (LuaType::Never, _) | (_, LuaType::Never) => LuaType::Never,
        (LuaType::Unknown, _) => target.clone(),
        (_, LuaType::Unknown) => source.clone(),
        // int | int const
        (LuaType::Integer, LuaType::IntegerConst(i) | LuaType::DocIntegerConst(i)) => {
            LuaType::IntegerConst(*i)
        }
        (LuaType::IntegerConst(i) | LuaType::DocIntegerConst(i), LuaType::Integer) => {
            LuaType::IntegerConst(*i)
        }
        // number & any number type = the narrower one
        (LuaType::Number, right) if right.is_number() => right.clone(),
        (left, LuaType::Number) if left.is_number() => (*left).clone(),
        // string | string const
        (LuaType::String, LuaType::StringConst(s) | LuaType::DocStringConst(s)) => {
            LuaType::StringConst(s.clone())
        }
        (LuaType::StringConst(s) | LuaType::DocStringConst(s), LuaType::String) => {
            LuaType::StringConst(s.clone())
        }
        // boolean | boolean const
        (LuaType::Boolean, LuaType::BooleanConst(b)) => LuaType::BooleanConst(*b),
        (LuaType::BooleanConst(b), LuaType::Boolean) => LuaType::BooleanConst(*b),
        (LuaType::BooleanConst(left), LuaType::BooleanConst(right)) => {
            if left == right {
                LuaType::BooleanConst(*left)
            } else {
                LuaType::Never
            }
        }
        // table | table const
        (LuaType::Table, LuaType::TableConst(t)) => LuaType::TableConst(t.clone()),
        (LuaType::TableConst(t), LuaType::Table) => LuaType::TableConst(t.clone()),
        // function | function const
        (LuaType::Function, LuaType::DocFunction(_) | LuaType::Signature(_)) => target.clone(),
        (LuaType::DocFunction(_) | LuaType::Signature(_), LuaType::Function) => real_type.clone(),
        // class references: a value of both classes is one of the narrower
        (LuaType::Ref(id1), LuaType::Ref(id2)) => {
            if id1 == id2 || is_sub_type_of(db, id1, id2) {
                source.clone()
            } else if is_sub_type_of(db, id2, id1) {
                target.clone()
            } else {
                LuaType::Never
            }
        }
        (LuaType::MultiLineUnion(left), right) => {
            let include = match right {
                LuaType::StringConst(v) => left.get_unions().iter().any(|(t, _)| match t {
                    LuaType::DocStringConst(a) => a == v,
                    _ => false,
                }),
                LuaType::IntegerConst(v) => left.get_unions().iter().any(|(t, _)| match t {
                    LuaType::DocIntegerConst(a) => a == v,
                    _ => false,
                }),
                _ => false,
            };

            if include {
                return source.clone();
            }
            LuaType::from_vec(vec![source.clone(), target.clone()])
        }
        // union ∩ non-union: (A | B) ∩ C = (A ∩ C) | (B ∩ C)
        (LuaType::Union(left), right) if !right.is_union() => {
            let mut result_types = Vec::new();
            for left_type in left.types() {
                let intersected = intersect_type_ref(db, left_type, right);
                if !matches!(intersected, LuaType::Never) {
                    result_types.push(intersected);
                }
            }

            if result_types.is_empty() {
                LuaType::Never
            } else {
                LuaType::from_vec(result_types)
            }
        }
        // non-union ∩ union: A ∩ (B | C) = (A ∩ B) | (A ∩ C)
        (left, LuaType::Union(right)) if !left.is_union() => {
            let mut result_types = Vec::new();
            for right_type in right.types() {
                let intersected = intersect_type_ref(db, real_type, right_type);
                if !matches!(intersected, LuaType::Never) {
                    result_types.push(intersected);
                }
            }

            if result_types.is_empty() {
                LuaType::Never
            } else {
                LuaType::from_vec(result_types)
            }
        }
        // union ∩ union: (A | B) ∩ (C | D) = (A ∩ C) | (A ∩ D) | (B ∩ C) | (B ∩ D)
        (LuaType::Union(left), LuaType::Union(right)) => intersect_unions(db, left, right),
        // same type
        (left, right) if left == right => source.clone(),
        _ => LuaType::Never,
    }
}

fn union_len(u: &LuaUnionType) -> usize {
    match u {
        LuaUnionType::Nullable(_) => 2,
        LuaUnionType::Multi(types) => types.len(),
    }
}

fn can_short_circuit_same_union(db: &DbIndex, u: &LuaUnionType) -> bool {
    !u.types().any(|t| {
        matches!(
            t,
            LuaType::Never
                | LuaType::Any
                | LuaType::Unknown
                | LuaType::MultiLineUnion(_)
                | LuaType::Union(_)
                | LuaType::DocStringConst(_)
                | LuaType::DocIntegerConst(_)
        ) || (matches!(t, LuaType::Ref(_)) && get_real_type(db, t).is_some_and(|real| real != t))
    })
}

fn intersect_unions(db: &DbIndex, left: &Arc<LuaUnionType>, right: &Arc<LuaUnionType>) -> LuaType {
    if left.is_empty() || right.is_empty() {
        return LuaType::Never;
    }

    if (Arc::ptr_eq(left, right) || left == right) && can_short_circuit_same_union(db, left) {
        return LuaType::Union(left.clone());
    }

    let left_len = union_len(left);
    let right_len = union_len(right);
    if left_len.saturating_mul(right_len) <= 16 {
        let mut result_types = Vec::new();
        for left_type in left.types() {
            for right_type in right.types() {
                let intersected = intersect_type_ref(db, left_type, right_type);
                if !matches!(intersected, LuaType::Never) {
                    result_types.push(intersected);
                }
            }
        }
        return if result_types.is_empty() {
            LuaType::Never
        } else {
            LuaType::from_vec(result_types)
        };
    }

    // Partition right members so each left arm only visits right arms that can
    // produce a non-Never intersection, avoiding O(N × M) clones and checks on
    // large unions (e.g. merged entity/method tables).
    let mut right_exact = FxHashSet::with_capacity_and_hasher(right_len, Default::default());
    let mut right_all_matching: Vec<&LuaType> = Vec::new();
    let mut right_numbers: Vec<&LuaType> = Vec::new();
    let mut right_int_consts: Vec<&LuaType> = Vec::new();
    let mut right_str_consts: Vec<&LuaType> = Vec::new();
    let mut right_bool_consts: Vec<&LuaType> = Vec::new();
    let mut right_table_consts: Vec<&LuaType> = Vec::new();
    let mut right_callables: Vec<&LuaType> = Vec::new();
    let mut right_refs: Vec<&LuaType> = Vec::new();
    let mut right_has_integer = false;
    let mut right_has_number = false;
    let mut right_has_string = false;
    let mut right_has_boolean = false;
    let mut right_has_table = false;
    let mut right_has_function = false;

    for r in right.types() {
        right_exact.insert(r);
        match r {
            LuaType::Any | LuaType::Unknown | LuaType::Union(_) => right_all_matching.push(r),
            LuaType::Never => {}
            LuaType::Integer => {
                right_has_integer = true;
                right_numbers.push(r);
            }
            LuaType::Number => {
                right_has_number = true;
                right_numbers.push(r);
            }
            LuaType::IntegerConst(_) | LuaType::DocIntegerConst(_) => {
                right_int_consts.push(r);
                if r.is_number() {
                    right_numbers.push(r);
                }
            }
            LuaType::FloatConst(_) => {
                right_numbers.push(r);
            }
            LuaType::String => right_has_string = true,
            LuaType::StringConst(_) | LuaType::DocStringConst(_) => right_str_consts.push(r),
            LuaType::Boolean => right_has_boolean = true,
            LuaType::BooleanConst(_) => right_bool_consts.push(r),
            LuaType::Table => right_has_table = true,
            LuaType::TableConst(_) => right_table_consts.push(r),
            LuaType::Function => right_has_function = true,
            LuaType::DocFunction(_) | LuaType::Signature(_) => right_callables.push(r),
            LuaType::Ref(_) => right_refs.push(r),
            _ if r.is_number() => right_numbers.push(r),
            _ => {}
        }
    }

    let mut result_types = Vec::new();
    let mut push_non_never = |ty: LuaType| {
        if !matches!(ty, LuaType::Never) {
            result_types.push(ty);
        }
    };

    for l in left.types() {
        let real_l = get_real_type(db, l).unwrap_or(l);
        if matches!(real_l, LuaType::Never) {
            continue;
        }
        if matches!(
            real_l,
            LuaType::Any | LuaType::Unknown | LuaType::MultiLineUnion(_) | LuaType::Union(_)
        ) {
            for r in right.types() {
                push_non_never(intersect_type_ref(db, l, r));
            }
            continue;
        }

        for r in &right_all_matching {
            push_non_never(intersect_type_ref(db, l, r));
        }

        match real_l {
            LuaType::Integer => {
                if right_has_integer {
                    push_non_never(l.clone());
                }
                if right_has_number {
                    push_non_never(intersect_type_ref(db, l, &LuaType::Number));
                }
                for r in &right_int_consts {
                    push_non_never(intersect_type_ref(db, l, r));
                }
            }
            LuaType::Number => {
                for r in &right_numbers {
                    push_non_never(intersect_type_ref(db, l, r));
                }
            }
            LuaType::IntegerConst(i) | LuaType::DocIntegerConst(i) => {
                if right_has_integer {
                    push_non_never(LuaType::IntegerConst(*i));
                }
                if right_has_number {
                    push_non_never(intersect_type_ref(db, l, &LuaType::Number));
                }
                if right_exact.contains(real_l) {
                    push_non_never(l.clone());
                }
            }
            other if other.is_number() => {
                if right_has_number {
                    push_non_never(intersect_type_ref(db, l, &LuaType::Number));
                }
                if right_exact.contains(real_l) {
                    push_non_never(l.clone());
                }
            }
            LuaType::String => {
                if right_has_string {
                    push_non_never(l.clone());
                }
                for r in &right_str_consts {
                    push_non_never(intersect_type_ref(db, l, r));
                }
            }
            LuaType::StringConst(s) | LuaType::DocStringConst(s) => {
                if right_has_string {
                    push_non_never(LuaType::StringConst(s.clone()));
                }
                if right_exact.contains(real_l) {
                    push_non_never(l.clone());
                }
            }
            LuaType::Boolean => {
                if right_has_boolean {
                    push_non_never(l.clone());
                }
                for r in &right_bool_consts {
                    push_non_never(intersect_type_ref(db, l, r));
                }
            }
            LuaType::BooleanConst(b) => {
                if right_has_boolean {
                    push_non_never(LuaType::BooleanConst(*b));
                }
                if right_exact.contains(real_l) {
                    push_non_never(LuaType::BooleanConst(*b));
                }
            }
            LuaType::Table => {
                if right_has_table {
                    push_non_never(l.clone());
                }
                for r in &right_table_consts {
                    push_non_never(intersect_type_ref(db, l, r));
                }
            }
            LuaType::TableConst(t) => {
                if right_has_table {
                    push_non_never(LuaType::TableConst(t.clone()));
                }
                if right_exact.contains(real_l) {
                    push_non_never(l.clone());
                }
            }
            LuaType::Function => {
                if right_has_function {
                    push_non_never(l.clone());
                }
                for r in &right_callables {
                    push_non_never((*r).clone());
                }
            }
            LuaType::DocFunction(_) | LuaType::Signature(_) => {
                if right_has_function {
                    push_non_never(real_l.clone());
                }
                if right_exact.contains(real_l) {
                    push_non_never(l.clone());
                }
            }
            LuaType::Ref(_) => {
                for r in &right_refs {
                    push_non_never(intersect_type_ref(db, l, r));
                }
            }
            _ => {
                if right_exact.contains(real_l) {
                    push_non_never(l.clone());
                }
            }
        }
    }

    if result_types.is_empty() {
        LuaType::Never
    } else {
        LuaType::from_vec(result_types)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{FileId, InFiled, LuaSignatureId, LuaTypeDeclId};
    use rowan::{TextRange, TextSize};
    use smol_str::SmolStr;

    fn pairwise_union_intersect(
        db: &DbIndex,
        left: &LuaUnionType,
        right: &LuaUnionType,
    ) -> LuaType {
        let mut result_types = Vec::new();
        for l in left.types() {
            for r in right.types() {
                let intersected = intersect_type_ref(db, l, r);
                if !matches!(intersected, LuaType::Never) {
                    result_types.push(intersected);
                }
            }
        }
        if result_types.is_empty() {
            LuaType::Never
        } else {
            LuaType::from_vec(result_types)
        }
    }

    fn union(types: Vec<LuaType>) -> LuaType {
        LuaType::Union(LuaUnionType::from_vec(types).into())
    }

    #[test]
    fn numeric_union_buckets_keep_the_narrower_arm_in_both_orders() {
        let db = DbIndex::new();
        let broad = union(vec![
            LuaType::Number,
            LuaType::Table,
            LuaType::Function,
            LuaType::Nil,
            LuaType::Boolean,
        ]);
        let LuaType::Union(broad_arms) = &broad else {
            unreachable!()
        };
        for narrow in [
            LuaType::Integer,
            LuaType::IntegerConst(7),
            LuaType::DocIntegerConst(7),
            LuaType::FloatConst(7.5),
        ] {
            for count in [3, 4] {
                let mut arms = vec![narrow.clone(), LuaType::String, LuaType::Thread];
                if count == 4 {
                    arms.push(LuaType::Userdata);
                }
                let right = union(arms);
                let LuaType::Union(right_arms) = &right else {
                    unreachable!()
                };
                let expected = if matches!(narrow, LuaType::DocIntegerConst(_)) {
                    LuaType::Never
                } else {
                    narrow.clone()
                };
                assert_eq!(
                    pairwise_union_intersect(&db, broad_arms, right_arms),
                    expected
                );
                assert_eq!(intersect_type(&db, broad.clone(), right.clone()), expected);
                assert_eq!(intersect_type(&db, right, broad.clone()), expected);
            }
        }
    }

    #[test]
    fn intersecting_empty_unions_is_never() {
        let db = DbIndex::new();
        let empty = union(Vec::new());
        assert!(matches!(&empty, LuaType::Union(u) if u.is_empty()));

        assert_eq!(
            intersect_type(&db, empty.clone(), empty.clone()),
            LuaType::Never
        );
        assert_eq!(
            intersect_type(&db, empty.clone(), LuaType::String),
            LuaType::Never
        );
        assert_eq!(intersect_type(&db, LuaType::String, empty), LuaType::Never);
    }

    #[test]
    fn nullable_alias_intersection_returns_the_nullable_union() {
        let mut ws = crate::VirtualWorkspace::new();
        let file = ws.def_file("nullable_alias.lua", "---@alias MaybeName string?");
        let db = ws.analysis.compilation.get_db();
        let alias = LuaType::Ref(
            db.get_type_index()
                .find_type_decl(file, "MaybeName")
                .expect("the alias is declared")
                .get_id(),
        );
        let nullable = get_real_type(db, &alias)
            .expect("the alias resolves")
            .clone();
        assert_eq!(nullable, union(vec![LuaType::String, LuaType::Nil]));

        let alias_with_union = intersect_type(db, alias, nullable.clone());
        assert_eq!(alias_with_union, nullable);
        assert!(alias_with_union.is_nullable());

        let union_with_union = intersect_type(db, nullable.clone(), nullable.clone());
        assert_eq!(union_with_union, nullable);
        assert!(union_with_union.is_nullable());
    }

    #[test]
    fn doc_integer_literals_intersect_number_as_never() {
        let db = DbIndex::new();
        let literal = LuaType::DocIntegerConst(4);

        assert_eq!(
            intersect_type(&db, LuaType::Number, literal.clone()),
            LuaType::Never
        );
        assert_eq!(
            intersect_type(&db, literal.clone(), LuaType::Number),
            LuaType::Never
        );

        let padded = |ty: LuaType| {
            union(vec![
                ty,
                LuaType::Table,
                LuaType::Function,
                LuaType::Nil,
                LuaType::Boolean,
            ])
        };
        let tail = |ty: LuaType| union(vec![ty, LuaType::String, LuaType::Thread, LuaType::Never]);

        for (left, right, expected) in [
            (
                padded(LuaType::Number),
                tail(literal.clone()),
                LuaType::Never,
            ),
            (
                padded(literal.clone()),
                tail(LuaType::Number),
                LuaType::Never,
            ),
            (
                padded(LuaType::Integer),
                tail(literal.clone()),
                LuaType::IntegerConst(4),
            ),
        ] {
            let (LuaType::Union(left_members), LuaType::Union(right_members)) = (&left, &right)
            else {
                panic!("expected unions");
            };
            assert!(
                union_len(left_members) * union_len(right_members) > 16,
                "the intersection has to take the bucketed path"
            );
            assert_eq!(intersect_type(&db, left, right), expected);
        }
    }

    #[test]
    fn bucketed_union_intersection_matches_pairwise() {
        let db = DbIndex::new();
        let file = FileId::new(1);
        let sig = |pos: u32| LuaType::Signature(LuaSignatureId::new(file, TextSize::new(pos)));
        let tbl = |pos: u32| {
            LuaType::TableConst(InFiled::new(
                file,
                TextRange::new(TextSize::new(pos), TextSize::new(pos + 2)),
            ))
        };

        let left = LuaType::from_vec(vec![
            LuaType::Integer,
            LuaType::StringConst(SmolStr::new("a").into()),
            LuaType::StringConst(SmolStr::new("b").into()),
            LuaType::BooleanConst(true),
            LuaType::Nil,
            LuaType::Ref(LuaTypeDeclId::global("Entity")),
            sig(10),
            sig(20),
            tbl(30),
            tbl(40),
        ]);
        let right = LuaType::from_vec(vec![
            LuaType::IntegerConst(7),
            LuaType::String,
            LuaType::Boolean,
            LuaType::Table,
            LuaType::Function,
            LuaType::Nil,
            LuaType::Ref(LuaTypeDeclId::global("Entity")),
            sig(20),
            sig(50),
            tbl(40),
        ]);

        let (LuaType::Union(lu), LuaType::Union(ru)) = (&left, &right) else {
            panic!("expected unions");
        };
        let expected = pairwise_union_intersect(&db, lu, ru);
        let actual = intersect_type(&db, left.clone(), right.clone());
        assert_eq!(actual, expected);

        let expected_self = pairwise_union_intersect(&db, lu, lu);
        let actual_self = intersect_type(&db, left.clone(), left);
        assert_eq!(actual_self, expected_self);
    }
}
