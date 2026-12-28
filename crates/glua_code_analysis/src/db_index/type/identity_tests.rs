use super::*;
use crate::{FileRemap, LuaMemberKey, PositionMap};
use std::collections::BTreeMap;
use std::hash::{Hash, Hasher};

#[test]
fn owners_referencing_file_are_unique_across_identities() {
    let provider = FileId::new(1);
    let consumer = FileId::new(2);
    let other_consumer = FileId::new(3);
    let table = LuaType::TableConst(InFiled::new(provider, TextRange::new(2.into(), 4.into())));
    let signature = LuaType::Signature(LuaSignatureId::new(provider, 8.into()));
    let mut index = TypeCacheRefIndex::default();
    index.add(consumer, &table);
    index.add(consumer, &signature);
    index.add(other_consumer, &table);

    let mut owners: Vec<_> = index.owners_referencing_file(provider).collect();
    owners.sort_unstable();
    assert_eq!(owners, vec![consumer, other_consumer]);

    index.remove(consumer, &table);
    assert_eq!(index.owners_referencing_file(provider).count(), 2);
    index.remove_file(consumer);
    assert_eq!(
        index.owners_referencing_file(provider).collect::<Vec<_>>(),
        vec![other_consumer]
    );
    index.remove_file(other_consumer);
    assert_eq!(index.owners_referencing_file(provider).count(), 0);

    index.add(consumer, &signature);
    assert_eq!(
        index.owners_referencing_file(provider).collect::<Vec<_>>(),
        vec![consumer]
    );
}

fn nested_types(inner: LuaType) -> Vec<LuaType> {
    let param = GenericParam::new("T".into(), Some(inner.clone()), None);
    let tpl = Arc::new(GenericTpl::new(
        GenericTplId::Type(0),
        smol_str::SmolStr::new("T").into(),
        Some(inner.clone()),
    ));
    vec![
        LuaType::Instance(Arc::new(LuaInstanceType::new(
            inner.clone(),
            InFiled::new(FileId::new(2), TextRange::new(0.into(), 2.into())),
        ))),
        LuaType::DocAttribute(Arc::new(LuaAttributeType::new(vec![
            ("untyped".into(), None),
            ("value".into(), Some(inner.clone())),
        ]))),
        LuaType::TplRef(tpl.clone()),
        LuaType::ConstTplRef(tpl),
        LuaType::StrTplRef(Arc::new(LuaStringTplType::new(
            "prefix",
            "T",
            GenericTplId::Type(0),
            "suffix",
            Some(inner.clone()),
        ))),
        LuaType::Mapped(Arc::new(LuaMappedType::new(
            (GenericTplId::Type(0), param.clone()),
            LuaType::String,
            true,
            true,
        ))),
        LuaType::Mapped(Arc::new(LuaMappedType::new(
            (
                GenericTplId::Type(0),
                GenericParam::new("T".into(), None, None),
            ),
            inner.clone(),
            false,
            false,
        ))),
        LuaType::Conditional(Arc::new(LuaConditionalType::new(
            LuaType::Boolean,
            LuaType::String,
            LuaType::Number,
            vec![GenericParam::new("U".into(), None, None), param],
            true,
        ))),
        LuaType::Object(Arc::new(LuaObjectType::new_with_fields(
            BTreeMap::from([(
                LuaMemberKey::ExprType(Box::new(inner.clone())),
                LuaType::String,
            )]),
            vec![],
        ))),
        LuaType::Object(Arc::new(LuaObjectType::new_with_fields(
            BTreeMap::new(),
            vec![(inner.clone(), inner.clone())],
        ))),
        LuaType::TableOf(Box::new(inner.clone())),
        crate::LuaTableGenericType::new(vec![LuaType::String, inner.clone()]).into(),
        LuaType::Array(Arc::new(LuaArrayType::from_base_type(inner.clone()))),
        LuaType::Tuple(Arc::new(LuaTupleType::new(
            vec![inner.clone()],
            LuaTupleStatus::InferResolve,
        ))),
        LuaType::Union(Arc::new(LuaUnionType::from_vec(vec![
            inner.clone(),
            LuaType::Nil,
        ]))),
        LuaType::Union(Arc::new(LuaUnionType::from_vec(vec![
            inner.clone(),
            LuaType::String,
        ]))),
        LuaType::Intersection(Arc::new(LuaIntersectionType::new(vec![
            inner.clone(),
            LuaType::String,
        ]))),
        LuaType::MergedTable(Arc::new(LuaMergedTableType::new(vec![inner.clone()]))),
        LuaType::Generic(Arc::new(LuaGenericType::new(
            LuaTypeDeclId::global("Container"),
            vec![inner.clone()],
        ))),
        LuaType::Variadic(Arc::new(VariadicType::Base(inner.clone()))),
        LuaType::Variadic(Arc::new(VariadicType::Multi(vec![inner.clone()]))),
        LuaType::Call(Arc::new(LuaAliasCallType::new(
            LuaAliasCallKind::KeyOf,
            vec![inner.clone()],
        ))),
        LuaType::MultiLineUnion(Arc::new(LuaMultiLineUnion::new(vec![(
            inner.clone(),
            Some("member".into()),
        )]))),
        LuaType::TypeGuard(Arc::new(inner)),
    ]
}

fn identities() -> Vec<LuaType> {
    let range = InFiled::new(FileId::new(1), TextRange::new(2.into(), 4.into()));
    vec![
        LuaType::TableConst(range.clone()),
        LuaType::Signature(LuaSignatureId::new(range.file_id, 2.into())),
        LuaType::Instance(Arc::new(LuaInstanceType::new(
            LuaType::Table,
            range.clone(),
        ))),
        LuaType::from(LuaObjectType::new_with_fields(BTreeMap::new(), vec![]))
            .with_holders(vec![range.clone().into()]),
        LuaType::Array(LuaArrayType::from_base_type(LuaType::Integer).into())
            .with_holders(vec![range.into()]),
    ]
}

#[test]
fn nested_identity_dependencies_are_added_and_removed() {
    let provider = FileId::new(1);
    let consumer = FileId::new(2);
    for identity in identities() {
        for typ in nested_types(identity) {
            let mut index = TypeCacheRefIndex::default();
            index.add(consumer, &typ);
            assert_eq!(
                index.owners_referencing_file(provider).collect::<Vec<_>>(),
                vec![consumer],
                "{typ:?}"
            );
            index.remove(consumer, &typ);
            assert_eq!(
                index.owners_referencing_file(provider).count(),
                0,
                "{typ:?}"
            );
        }
    }
}

#[test]
fn nested_identities_move_revert_and_report_loss() {
    let provider = FileId::new(1);
    let shifted = FileRemap::unvalidated(provider, PositionMap::new("abcdef", "\nabcdef"));
    let reverted = FileRemap::unvalidated(provider, PositionMap::new("\nabcdef", "abcdef"));
    let deleted = FileRemap::unvalidated(provider, PositionMap::new("abcdef", ""));
    let unrelated = FileRemap::identity(FileId::new(3));
    for identity in identities() {
        let moved = remap_identities_in_type(&identity, &shifted).typ.unwrap();
        for (typ, expected) in nested_types(identity).into_iter().zip(nested_types(moved)) {
            let unchanged = remap_identities_in_type(&typ, &unrelated);
            assert!(unchanged.typ.is_none() && !unchanged.lost, "{typ:?}");
            let result = remap_identities_in_type(&typ, &shifted);
            assert!(!result.lost, "{typ:?}");
            assert_eq!(result.typ.as_ref(), Some(&expected), "{typ:?}");
            assert_eq!(
                remap_identities_in_type(&expected, &reverted).typ,
                Some(typ.clone())
            );
            let result = remap_identities_in_type(&typ, &deleted);
            assert!(result.lost && result.typ.is_none(), "{typ:?}");
        }
    }
}

/// A remap moves a union's members and keeps its shape: a monotone shift
/// leaves which members it holds, and their order, as they were.
#[test]
fn a_remapped_union_keeps_the_members_it_was_built_with() {
    let provider = FileId::new(1);
    let shifted = FileRemap::unvalidated(
        provider,
        PositionMap::new(
            "abcdefghij",
            "
abcdefghij",
        ),
    );
    let union = |position: u32| {
        LuaType::Union(Arc::new(LuaUnionType::Multi(vec![
            LuaType::Function,
            LuaType::Signature(LuaSignatureId::new(provider, position.into())),
        ])))
    };

    let moved = remap_identities_in_type(&union(8), &shifted).typ;

    assert_eq!(moved, Some(union(9)));
}

#[test]
fn table_merges_preserve_precise_components() {
    let named = LuaType::Object(Arc::new(LuaObjectType::new_with_fields(
        BTreeMap::from([(LuaMemberKey::name("foo"), LuaType::String)]),
        vec![],
    )));
    let components = vec![
        LuaType::Object(Arc::new(LuaObjectType::new_with_fields(
            BTreeMap::new(),
            vec![(LuaType::String, LuaType::Number)],
        ))),
        crate::LuaTableGenericType::new(vec![LuaType::String, LuaType::Number]).into(),
        LuaType::TableOf(Box::new(LuaType::Ref(LuaTypeDeclId::global("Entity")))),
        LuaType::TableConst(InFiled::new(
            FileId::new(1),
            TextRange::new(0.into(), 2.into()),
        )),
    ];
    for component in components {
        let merged =
            merge_table_assignment_types(vec![LuaType::Table, component.clone(), named.clone()]);
        let LuaType::MergedTable(merged) = merged else {
            panic!("lost {component:?}")
        };
        assert!(merged.get_types().contains(&component));
        assert!(merged.get_types().contains(&named));
        assert!(!merged.get_types().contains(&LuaType::Table));
    }
}

#[test]
fn a_file_local_type_keeps_its_id_where_positions_are_set_aside() {
    struct Naming(FileId);
    impl Hash for Naming {
        fn hash<H: Hasher>(&self, _: &mut H) {
            let kept = LuaTypeDeclId::local(self.0, "Player");
            clear_type_decl_id_intern_cache();
            assert_eq!(LuaTypeDeclId::local(self.0, "Player"), kept);
        }
    }

    let file_id = FileId::new(1);
    let kept = LuaTypeDeclId::local(file_id, "Player");
    clear_type_decl_id_intern_cache();
    crate::db_index::derivation::hash_apart_from_positions(&Naming(file_id));
    clear_type_decl_id_intern_cache();
    assert_eq!(LuaTypeDeclId::local(file_id, "Player"), kept);
}

#[test]
fn a_type_hashes_alike_whether_or_not_it_shares_what_it_holds() {
    let table = |file: u32, start: u32| {
        LuaType::TableConst(InFiled::new(
            FileId::new(file),
            TextRange::new(start.into(), (start + 2).into()),
        ))
    };
    let pair = |left: LuaType, right: LuaType| {
        LuaType::from(LuaObjectType::new_with_fields(
            BTreeMap::from([
                (LuaMemberKey::name("left"), left),
                (LuaMemberKey::name("right"), right),
            ]),
            vec![],
        ))
    };
    fn nested(depth: u32, leaf: &LuaType, pair: &impl Fn(LuaType, LuaType) -> LuaType) -> LuaType {
        if depth == 0 {
            return pair(leaf.clone(), LuaType::String);
        }
        pair(nested(depth - 1, leaf, pair), nested(depth - 1, leaf, pair))
    }
    let shared = |depth: u32, leaf: &LuaType| {
        (0..depth).fold(pair(leaf.clone(), LuaType::String), |held, _| {
            pair(held.clone(), held)
        })
    };
    let hashes = |typ: &LuaType| {
        (
            crate::db_index::derivation::fingerprint_of(typ),
            crate::db_index::derivation::hash_apart_from_positions(typ),
        )
    };

    let leaf = table(1, 4);
    assert_eq!(hashes(&shared(8, &leaf)), hashes(&nested(8, &leaf, &pair)));

    // Two tables apart from each other, in one place and in the other.
    let [first, second] = [table(1, 4), table(1, 9)].map(|leaf| shared(8, &leaf));
    let (_, (hash, positions)) = hashes(&pair(first.clone(), second.clone()));
    let (_, (same_hash, same_positions)) = hashes(&pair(first.clone(), first.clone()));
    assert_ne!((hash, positions), (same_hash, same_positions));
    assert_ne!(hashes(&first).0, hashes(&second).0);
    assert_eq!(hashes(&first).1.0, hashes(&second).1.0);

    // One template allocation held as both kinds of reference to it.
    let template = || {
        std::sync::Arc::new(GenericTpl::new(
            GenericTplId::Type(0),
            internment::ArcIntern::new("T".into()),
            None,
        ))
    };
    let held = template();
    let nested_pair = |left, right| pair(shared(8, &leaf), pair(left, right));
    assert_eq!(
        hashes(&nested_pair(
            LuaType::TplRef(held.clone()),
            LuaType::ConstTplRef(held)
        )),
        hashes(&nested_pair(
            LuaType::TplRef(template()),
            LuaType::ConstTplRef(template())
        ))
    );
}
