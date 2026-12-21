use rowan::TextRange;

use crate::{
    DbIndex, FileId, LuaDeclTypeKind, LuaIntersectionType, LuaType, LuaTypeDecl, LuaTypeDeclId,
    LuaTypeFlag, LuaUnionType,
};

use super::{
    TypeCheckCheckLevel, TypeCheckContext, TypeCheckGuard, check_general_type_compact,
    check_type_compact,
};

fn alias_ref(name: &str) -> LuaType {
    LuaType::Ref(LuaTypeDeclId::global(name))
}

fn add_alias(db: &mut DbIndex, name: &str, origin: LuaType) -> LuaType {
    let id = LuaTypeDeclId::global(name);
    let file = FileId::new(1);
    let mut declaration = LuaTypeDecl::new(
        file,
        TextRange::empty(0.into()),
        name.to_owned(),
        LuaDeclTypeKind::Alias,
        LuaTypeFlag::None.into(),
        id.clone(),
    );
    declaration.add_alias_origin(origin);
    db.get_type_index_mut().add_type_decl(file, declaration);
    LuaType::Ref(id)
}

fn intersection(first: LuaType, second: LuaType) -> LuaType {
    LuaIntersectionType::new(vec![first, second]).into()
}

fn check_table_at_depth(db: &DbIndex, actual: &LuaType, depth: usize) -> bool {
    let mut context = TypeCheckContext::new(db, false, TypeCheckCheckLevel::Normal);
    let guard = (0..depth).fold(TypeCheckGuard::new(), |guard, _| {
        guard.next_level().unwrap()
    });
    check_general_type_compact(&mut context, &LuaType::Table, actual, guard).is_ok()
}

#[test]
fn table_intersection_rejects_unproductive_cycles() {
    let mut db = DbIndex::new();
    let direct_ref = alias_ref("Direct");
    let direct = add_alias(
        &mut db,
        "Direct",
        intersection(direct_ref.clone(), direct_ref),
    );
    let first_ref = alias_ref("First");
    let second_ref = alias_ref("Second");
    let first = add_alias(
        &mut db,
        "First",
        intersection(second_ref.clone(), second_ref),
    );
    add_alias(
        &mut db,
        "Second",
        intersection(first_ref.clone(), first_ref),
    );

    // Keep this test bounded even if memoization is removed: just twelve
    // recursive levels are left in the existing depth guard.
    assert!(!check_table_at_depth(&db, &direct, 88));
    assert!(!check_table_at_depth(&db, &first, 88));
}

#[test]
fn table_intersection_keeps_compatible_members_in_either_order() {
    let mut db = DbIndex::new();
    let first = add_alias(
        &mut db,
        "TableFirst",
        intersection(LuaType::Table, alias_ref("TableFirst")),
    );
    let last = add_alias(
        &mut db,
        "TableLast",
        intersection(alias_ref("TableLast"), LuaType::Table),
    );
    assert!(check_type_compact(&db, &LuaType::Table, &first).is_ok());
    assert!(check_type_compact(&db, &LuaType::Table, &last).is_ok());

    let mixed_union = LuaUnionType::from_multi_unchecked(vec![LuaType::Table, LuaType::String]);
    let incompatible = intersection(mixed_union.into(), LuaType::Number);
    assert!(check_type_compact(&db, &LuaType::Table, &incompatible).is_err());
}

#[test]
fn table_intersection_handles_shared_alias_subtrees_without_conflating_depths() {
    let mut db = DbIndex::new();
    let mut shared = LuaType::String;
    for level in 0..12 {
        shared = add_alias(
            &mut db,
            &format!("Shared{level}"),
            intersection(shared.clone(), shared),
        );
    }
    assert!(check_type_compact(&db, &LuaType::Table, &shared).is_err());

    let valid = add_alias(&mut db, "Valid", LuaType::Table);
    let deep = add_alias(
        &mut db,
        "Deep",
        intersection(valid.clone(), LuaType::String),
    );
    // Valid cannot finish expanding via Deep at this depth, but the direct
    // arm can. A cache key without the depth would discard the valid answer.
    assert!(check_table_at_depth(&db, &intersection(deep, valid), 97));
}
