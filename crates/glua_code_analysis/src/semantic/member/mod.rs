mod find_index;
mod find_members;
mod get_member_map;
mod infer_raw_member;

use std::sync::Arc;

use rustc_hash::FxHashSet;

use crate::{
    DbIndex, FileId, GmodStateMask, InFiled, LuaDecl, LuaInstanceKind, LuaMemberFeature,
    LuaMemberId, LuaMemberKey, LuaMemberOwner, LuaSemanticDeclId, TypeOps,
    db_index::{LuaType, LuaTypeDeclId},
    semantic::{generic::key_type_to_member_key, type_check::check_type_compact},
};
pub use find_index::find_index_operations;
pub(crate) use find_index::{MetatableIndexField, find_filled_field, find_metatable_index_field};
pub(crate) use find_members::{
    cached_visible_super_types, find_structural_members,
    visible_super_types_in_workspace_for_file_at_offset,
};
pub use find_members::{
    find_members, find_members_in_workspace_for_file, find_members_in_workspace_for_file_at_offset,
    find_members_with_key, find_members_with_key_in_workspace_for_file,
    find_members_with_key_in_workspace_for_file_at_offset,
};
pub use get_member_map::{
    get_member_map, get_member_map_in_workspace_for_file,
    get_member_map_in_workspace_for_file_at_offset,
};
use glua_parser::{
    LuaAssignStat, LuaExpr, LuaFuncStat, LuaSyntaxKind, LuaTableExpr, LuaTableField,
};
use glua_parser::{LuaAstNode, LuaIndexExpr};
pub(crate) use infer_raw_member::{
    MatchedSlots, MemberReadSite, has_owner_raw_member_with_realm,
    infer_owner_raw_member_type_with_realm, infer_owner_raw_member_type_with_realm_cached,
    resolve_member_item_with_realm, source_survives_table_generation_cutoff,
};
pub use infer_raw_member::{infer_raw_member_type, infer_raw_member_type_with_cache};
use rowan::{TextRange, TextSize};
use smol_str::SmolStr;

#[cfg(test)]
thread_local! {
    pub(crate) static INSTALLED_DEFINITION_RHS_INFERENCES: std::cell::Cell<u64> =
        const { std::cell::Cell::new(0) };
}

use super::{
    InferFailReason, LuaInferCache, SemanticDeclLevel, infer::indexed_table,
    infer::member_owner_for_prefix, infer_expr, infer_expr_list_value_type_at,
    infer_node_semantic_decl, infer_table_should_be,
};

pub fn get_buildin_type_map_type_id(type_: &LuaType) -> Option<LuaTypeDeclId> {
    match type_ {
        LuaType::String
        | LuaType::StringConst(_)
        | LuaType::DocStringConst(_)
        | LuaType::Language(_) => Some(LuaTypeDeclId::global("string")),
        LuaType::Io => Some(LuaTypeDeclId::global("io")),
        _ => None,
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LuaMemberInfo {
    pub property_owner_id: Option<LuaSemanticDeclId>,
    pub key: LuaMemberKey,
    pub typ: LuaType,
    pub feature: Option<LuaMemberFeature>,
    pub overload_index: Option<usize>,
}

impl LuaMemberInfo {
    /// What this member of a value of type `typ` belongs to.
    pub(crate) fn owner(&self, db: &DbIndex, typ: &LuaType) -> Option<LuaMemberOwner> {
        let index = db.get_member_index();
        if let Some(LuaSemanticDeclId::Member(id)) = &self.property_owner_id
            && let Some(owner) = index.get_current_owner(id)
        {
            return Some(owner.clone());
        }
        member_owner_for_prefix(typ).map(|owner| index.canonical_owner(owner))
    }
}

type FindMembersResult = Option<Vec<LuaMemberInfo>>;
type RawGetMemberTypeResult = Result<LuaType, InferFailReason>;

pub(crate) fn intersect_member_types(db: &DbIndex, left: LuaType, right: LuaType) -> LuaType {
    if left == right {
        left
    } else {
        TypeOps::Intersect.apply(db, &left, &right)
    }
}

pub(crate) fn merge_open_table_types(db: &DbIndex, types: Vec<LuaType>) -> LuaType {
    let mut table_components = Vec::new();
    let mut other_types = Vec::new();
    let mut seen = FxHashSet::default();

    for typ in types {
        if typ.is_never() {
            continue;
        }

        if let LuaType::Union(union) = &typ {
            let components = union.into_vec();
            if components.iter().all(is_open_table_merge_component) {
                for component in components {
                    if seen.insert(component.clone()) {
                        table_components.push(component);
                    }
                }
            } else if seen.insert(typ.clone()) {
                other_types.push(typ);
            }
            continue;
        }

        if let LuaType::MergedTable(merged) = &typ {
            for component in merged.get_types() {
                if seen.insert(component.clone()) {
                    table_components.push(component.clone());
                }
            }
            continue;
        }

        if is_open_table_merge_component(&typ) {
            if seen.insert(typ.clone()) {
                table_components.push(typ);
            }
        } else if seen.insert(typ.clone()) {
            other_types.push(typ);
        }
    }

    let table_type = merge_open_table_components(table_components);
    let mut result = table_type;
    for typ in other_types {
        result = match result {
            Some(existing) => Some(TypeOps::Union.apply(db, &existing, &typ)),
            None => Some(typ),
        };
    }

    result.unwrap_or(LuaType::Never)
}

pub(crate) fn local_class_table_member_ids(
    db: &DbIndex,
    type_id: &LuaTypeDeclId,
    member_key: &LuaMemberKey,
) -> Vec<LuaMemberId> {
    table_member_ids(db, &local_class_tables(db, type_id), member_key)
}

/// The table literals that back the class `type_id`: what the local
/// declarations bound to it were initialised with.
fn local_class_tables(db: &DbIndex, type_id: &LuaTypeDeclId) -> Vec<LuaMemberOwner> {
    let Some(type_decl) = db.get_type_index().get_type_decl(type_id) else {
        return Vec::new();
    };
    if !type_decl.is_class() {
        return Vec::new();
    }

    // Only declarations bound to this class can back it with a table
    // literal. The type index tracks those bindings on every type-cache
    // write, so resolving them is a lookup of the class's own declarations
    // instead of a scan over every declaration in the class's files.
    //
    // The class's files bound where the tables may live; binds outside them
    // cannot contribute, so the lookup only reads those (type, file) slots.
    let class_files: FxHashSet<FileId> = type_decl
        .get_location_flags()
        .map(|(file_id, _)| file_id)
        .collect();
    let mut bound_decls: Vec<crate::LuaDeclId> = db
        .get_type_index()
        .decls_bound_to_type(type_id, &class_files)
        .collect();
    bound_decls.sort_by_key(|decl_id| (decl_id.file_id.id, decl_id.position));
    bound_decls
        .iter()
        .filter_map(|decl_id| db.get_decl_index().get_decl(decl_id))
        .filter_map(local_table_decl_member_owner)
        .collect()
}

fn table_member_ids(
    db: &DbIndex,
    tables: &[LuaMemberOwner],
    member_key: &LuaMemberKey,
) -> Vec<LuaMemberId> {
    let member_index = db.get_member_index();
    let mut member_ids = Vec::new();
    for owner in tables {
        let Some(member_item) = member_index.get_member_item(owner, member_key) else {
            continue;
        };
        member_ids.extend(
            member_item
                .member_ids_slice()
                .iter()
                .copied()
                .filter(|member_id| {
                    member_index
                        .get_member(member_id)
                        .is_some_and(|member| member.get_key() == member_key)
                }),
        );
    }

    member_ids.sort_by_key(|member_id| {
        let syntax_id = member_id.get_syntax_id();
        (
            member_id.file_id.id,
            u32::from(member_id.get_position()),
            u32::from(syntax_id.get_range().end()),
            syntax_id.get_kind() as u16,
        )
    });
    member_ids.dedup();
    member_ids
}

/// [`local_class_tables`], or `None` when no table backs the class, looked up
/// once for every key read from it.
fn cached_local_class_tables(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    type_id: &LuaTypeDeclId,
) -> Option<Arc<[LuaMemberOwner]>> {
    let revision = db.type_structure_revision();
    if let Some((cached_revision, tables)) =
        cache.tracked_get(|cache| &mut cache.local_class_tables_cache, type_id)
        && cached_revision.is_none_or(|cached| cached == revision)
    {
        return tables;
    }

    let frame = crate::db_index::derivation::open_frame();
    let tables = local_class_tables(db, type_id);
    let tables: Option<Arc<[LuaMemberOwner]>> = (!tables.is_empty()).then(|| tables.into());
    let provenance = cache.close_frame(frame);
    cache.local_class_tables_cache.insert(
        type_id.clone(),
        (provenance.is_err().then_some(revision), tables.clone()),
        provenance,
    );
    tables
}

/// Memo for [`local_class_table_member_ids`], checked against the tables it
/// was read from and its recorded reads, or against the revision where nothing
/// recorded them.
///
/// The answer derives from the type-bound-decl map plus the live member
/// slots, both covered by `DbIndex::type_structure_revision`. An entry without
/// provenance is returned only when its revision still matches; any mutable
/// type/member/signature/module write, remove or clear bumps the revision
/// and forces a recompute, so mutable analysis never observes a stale hit.
/// Within the immutable diagnostics phase the revision is fixed and repeated
/// reads of one class member share a single scan.
pub(crate) fn cached_local_class_table_member_ids(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    type_id: &LuaTypeDeclId,
    member_key: &LuaMemberKey,
) -> Arc<Vec<LuaMemberId>> {
    let Some(tables) = cached_local_class_tables(db, cache, type_id) else {
        return Arc::default();
    };
    let revision = db.type_structure_revision();
    let cache_key = (type_id.clone(), member_key.clone());
    if let Some((cached_revision, cached_tables, member_ids)) = cache.tracked_get(
        |cache| &mut cache.local_class_table_member_ids_cache,
        &cache_key,
    ) && cached_revision.is_none_or(|cached| cached == revision)
        && cached_tables == tables
    {
        return member_ids;
    }

    let frame = crate::db_index::derivation::open_frame();
    let member_ids = Arc::new(table_member_ids(db, &tables, member_key));
    let provenance = cache.close_frame(frame);
    cache.local_class_table_member_ids_cache.insert(
        cache_key,
        (
            provenance.is_err().then_some(revision),
            tables,
            Arc::clone(&member_ids),
        ),
        provenance,
    );
    member_ids
}

/// What `item` holds, merging several writers once for every read that sees
/// the same ones.
pub(crate) fn resolve_member_item_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    item: &crate::LuaMemberIndexItem,
) -> Result<LuaType, InferFailReason> {
    if item.is_one() {
        return item.resolve_type(db);
    }
    if let Some(typ) = cache.tracked_get(|cache| &mut cache.merged_member_type_cache, item) {
        return Ok(typ);
    }
    let frame = crate::db_index::derivation::open_frame();
    let result = item.resolve_type(db);
    match &result {
        Ok(typ) if crate::db_index::is_informative_type(typ) => cache.tracked_insert(
            |cache| &mut cache.merged_member_type_cache,
            item.clone(),
            typ.clone(),
            frame,
        ),
        _ => {
            let _ = cache.close_frame(frame);
        }
    }
    result
}

fn local_table_decl_member_owner(decl: &LuaDecl) -> Option<LuaMemberOwner> {
    let expr_id = decl.table_literal_initializer()?;
    Some(LuaMemberOwner::Element(InFiled::new(
        decl.get_id().file_id,
        expr_id.get_range(),
    )))
}

fn merge_open_table_components(mut components: Vec<LuaType>) -> Option<LuaType> {
    if components
        .iter()
        .any(|component| !matches!(component, LuaType::Table))
    {
        components.retain(|component| !matches!(component, LuaType::Table));
    }

    match components.as_slice() {
        [] => None,
        [only] => Some(only.clone()),
        _ => Some(crate::LuaMergedTableType::new(components).into()),
    }
}

fn is_open_table_merge_component(typ: &LuaType) -> bool {
    matches!(
        typ,
        LuaType::Table
            | LuaType::TableConst(_)
            | LuaType::Object(_)
            | LuaType::MergedTable(_)
            | LuaType::TableOf(_)
    )
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;
    use std::sync::Arc;

    use crate::{
        DbIndex, LuaInferCache, LuaMemberKey, LuaObjectType, LuaType, LuaTypeDeclId,
        VirtualWorkspace,
    };

    use rowan::{TextRange, TextSize};

    use crate::{FileId, InFiled, LuaMemberOwner};

    use super::{
        AccessKeyMatcher, cached_local_class_table_member_ids,
        infer_owner_raw_member_type_with_realm_cached, local_class_table_member_ids,
        member_key_as_type, member_key_matches_type, merge_open_table_types,
    };

    fn table_owner(file_id: FileId, content: &str) -> LuaMemberOwner {
        let start = content.find('{').expect("a table literal") as u32;
        let end = content.find('}').expect("a table literal") as u32 + 1;
        LuaMemberOwner::Element(InFiled::new(
            file_id,
            TextRange::new(start.into(), end.into()),
        ))
    }

    /// A read before a same-file write and one after it each take the answer
    /// at their own offset, though they share one cache.
    #[test]
    fn a_same_file_member_is_read_at_each_offset_through_one_cache() {
        const CONTENT: &str = r#"
            local t = {}
            local before = t.x
            t.x = 1
            local after = t.x
        "#;
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def_file("lua/autorun/shared/order.lua", CONTENT);
        let db = ws.analysis.compilation.get_db();
        let owner = table_owner(file_id, CONTENT);
        let key = LuaMemberKey::name("x");
        let before = TextSize::from(CONTENT.find("t.x").expect("the read before") as u32);
        let after = TextSize::from(CONTENT.rfind("t.x").expect("the read after") as u32);
        let read = |cache: &mut LuaInferCache, position| {
            infer_owner_raw_member_type_with_realm_cached(
                db,
                cache,
                owner.clone(),
                &key,
                file_id,
                Some(position),
                None,
            )
        };

        let mut cache = LuaInferCache::new(file_id, Default::default());
        let shared = [read(&mut cache, before), read(&mut cache, after)];
        let fresh = [before, after].map(|position| {
            read(
                &mut LuaInferCache::new(file_id, Default::default()),
                position,
            )
        });

        assert_ne!(fresh[0], fresh[1], "the write lands between the reads");
        assert_eq!(shared, fresh);
    }

    /// A member another file writes reads the same at every offset in one
    /// realm, so one answer serves them all.
    #[test]
    fn a_member_another_file_writes_is_resolved_once_per_realm() {
        const LIBRARY: &str = r#"
            Config = { size = 1 }
        "#;
        const CALLER: &str = r#"
            local a = Config.size
            local b = Config.size
        "#;
        let mut ws = VirtualWorkspace::new();
        let library = ws.def_file("lua/autorun/shared/config.lua", LIBRARY);
        let caller = ws.def_file("lua/autorun/shared/use.lua", CALLER);
        let db = ws.analysis.compilation.get_db();
        let owner = table_owner(library, LIBRARY);
        let key = LuaMemberKey::name("size");
        let mut cache = LuaInferCache::new(caller, Default::default());

        let reads = [CALLER.find("Config"), CALLER.rfind("Config")].map(|offset| {
            let position = TextSize::from(offset.expect("a read") as u32);
            infer_owner_raw_member_type_with_realm_cached(
                db,
                &mut cache,
                owner.clone(),
                &key,
                caller,
                Some(position),
                None,
            )
        });

        assert!(reads[0].is_ok(), "the member resolves: {:?}", reads[0]);
        assert_eq!(reads[0], reads[1]);
        assert_eq!(cache.owner_raw_member_type_cache.len(), 1);
    }

    /// A keyed read of `_G` finds the declarations of that global the full
    /// scan finds, in the same order.
    #[test]
    fn a_keyed_global_read_finds_what_the_global_scan_finds() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file(
            "lua/autorun/shared/b.lua",
            r#"
                Shared = 2
                Other = true
            "#,
        );
        ws.def_file("lua/autorun/shared/a.lua", "Shared = 1");
        let db = ws.analysis.compilation.get_db();
        let key = LuaMemberKey::name("Shared");

        let scanned = crate::find_members(db, &LuaType::Global)
            .expect("globals are found")
            .into_iter()
            .filter(|member| member.key == key)
            .collect::<Vec<_>>();
        let keyed = crate::find_members_with_key(db, &LuaType::Global, key.clone(), true)
            .expect("the global is found");

        assert_eq!(scanned.len(), 2, "both declarations of the global");
        assert_eq!(keyed, scanned);
    }

    /// A primitive access decides literal keys without the type check, and
    /// answers as the check would.
    #[test]
    fn a_primitive_access_matches_literal_keys_as_the_type_check_does() {
        let db = DbIndex::new();
        let accesses = [
            LuaType::Any,
            LuaType::Unknown,
            LuaType::Integer,
            LuaType::Number,
            LuaType::String,
            LuaType::Boolean,
        ];
        let keys = [LuaMemberKey::Integer(3), LuaMemberKey::name("name")];
        for access in &accesses {
            for key in &keys {
                let key_type = member_key_as_type(key).expect("a literal key has a type");
                let checked = crate::check_type_compact(&db, access, &key_type).is_ok()
                    || crate::check_type_compact(&db, &key_type, access).is_ok();
                assert_eq!(
                    member_key_matches_type(&db, access, key),
                    checked,
                    "{access:?} against {key:?}",
                );
            }
        }
    }

    /// A matcher shares the keys the previous one prepared only for the same
    /// union.
    #[test]
    fn matchers_probing_unions_in_turn_keep_their_own_keys() {
        let db = DbIndex::new();
        let union = |from: i64| {
            LuaType::from_vec((from..from + 20).map(LuaType::DocIntegerConst).collect())
        };
        let (low, high) = (union(0), union(100));
        for _ in 0..3 {
            for (access, own, other) in [(&low, 5, 105), (&high, 105, 5)] {
                let matcher = AccessKeyMatcher::new(access);
                for _ in 0..10 {
                    assert!(matcher.matches(&db, &LuaMemberKey::Integer(own)));
                    assert!(!matcher.matches(&db, &LuaMemberKey::Integer(other)));
                }
            }
        }
    }

    #[test]
    fn literal_union_keys_match_only_their_own_members() {
        let db = DbIndex::new();
        let text = |value: &str| LuaType::DocStringConst(smol_str::SmolStr::new(value).into());
        let access = LuaType::from_vec(vec![text("a"), text("b")]);
        for (key, expected) in [
            (LuaMemberKey::name("a"), true),
            (LuaMemberKey::name("b"), true),
            (LuaMemberKey::name("callback"), false),
            (LuaMemberKey::Integer(1), false),
            (LuaMemberKey::ExprType(Box::new(LuaType::String)), true),
            (LuaMemberKey::ExprType(Box::new(LuaType::Table)), false),
            (
                LuaMemberKey::ExprType(Box::new(LuaType::from_vec(vec![text("b"), text("c")]))),
                true,
            ),
            (
                LuaMemberKey::ExprType(Box::new(LuaType::from_vec(vec![text("c"), text("d")]))),
                false,
            ),
        ] {
            assert_eq!(
                member_key_matches_type(&db, &access, &key),
                expected,
                "{key:?}"
            );
        }

        let access = LuaType::from_vec(vec![LuaType::IntegerConst(1), LuaType::DocIntegerConst(2)]);
        assert!(member_key_matches_type(
            &db,
            &access,
            &LuaMemberKey::Integer(1)
        ));
        assert!(!member_key_matches_type(
            &db,
            &access,
            &LuaMemberKey::Integer(3)
        ));
    }

    #[test]
    fn typed_keys_preserve_domains_and_unknown_key_fallbacks() {
        let db = DbIndex::new();
        let numeric = LuaMemberKey::ExprType(Box::new(LuaType::Integer));
        let table = LuaMemberKey::ExprType(Box::new(LuaType::Table));
        let unknown = LuaMemberKey::ExprType(Box::new(LuaType::Unknown));
        assert!(member_key_matches_type(&db, &LuaType::Integer, &numeric));
        assert!(!member_key_matches_type(&db, &LuaType::Integer, &table));
        assert!(member_key_matches_type(&db, &LuaType::Table, &table));
        assert!(!member_key_matches_type(&db, &LuaType::Table, &numeric));
        let either = LuaType::from_vec(vec![LuaType::Integer, LuaType::Table]);
        assert!(member_key_matches_type(&db, &either, &numeric));
        assert!(member_key_matches_type(&db, &either, &table));
        assert!(member_key_matches_type(&db, &LuaType::Unknown, &numeric));
        assert!(member_key_matches_type(&db, &LuaType::Unknown, &table));
        assert!(member_key_matches_type(&db, &LuaType::Integer, &unknown));
        assert!(!member_key_matches_type(
            &db,
            &LuaType::DocIntegerConst(3),
            &unknown
        ));
    }

    #[test]
    fn merge_open_table_types_keeps_tableof_as_table_component() {
        let db = DbIndex::new();
        let table_of = LuaType::TableOf(Box::new(LuaType::Ref(LuaTypeDeclId::global("Entity"))));

        let mut fields = BTreeMap::new();
        fields.insert(LuaMemberKey::name("flags"), LuaType::Table);
        let object = LuaType::Object(LuaObjectType::new_with_fields(fields, Vec::new()).into());

        let merged = merge_open_table_types(&db, vec![table_of.clone(), object.clone()]);
        let LuaType::MergedTable(merged_table) = merged else {
            panic!("expected tableof and object fragments to merge as an open table");
        };

        assert_eq!(merged_table.get_types(), &[table_of, object]);
    }

    #[test]
    fn merge_open_table_types_keeps_mixed_union_alternatives_distinct() {
        let db = DbIndex::new();
        let mut left_fields = BTreeMap::new();
        left_fields.insert(LuaMemberKey::name("left"), LuaType::Integer);
        let left = LuaType::Object(LuaObjectType::new_with_fields(left_fields, Vec::new()).into());
        let mut right_fields = BTreeMap::new();
        right_fields.insert(LuaMemberKey::name("right"), LuaType::String);
        let right =
            LuaType::Object(LuaObjectType::new_with_fields(right_fields, Vec::new()).into());
        let mixed = LuaType::from_vec_structural(vec![left, right, LuaType::BooleanConst(false)]);

        assert_eq!(merge_open_table_types(&db, vec![mixed.clone()]), mixed);
    }

    /// A table literal bound to a class backs it while its file is open, stops
    /// when the file is deleted, and backs it again once the file reopens, as
    /// a cold build of the reopened workspace does.
    #[test]
    fn local_class_table_lookup_follows_delete_and_reopen() {
        use crate::VirtualWorkspace;

        use super::local_class_table_member_ids;

        const BOUND: &str = r#"
            ---@class BoundClass

            ---@type BoundClass
            local instance = { speed = 10 }
        "#;
        let path = "lua/autorun/shared/bound.lua";
        let bound = LuaTypeDeclId::global("BoundClass");
        let speed = LuaMemberKey::name("speed");
        let mut ws = VirtualWorkspace::new();
        let uri = ws.virtual_url_generator.new_uri(path);
        ws.def_file(path, BOUND);
        let db = ws.analysis.compilation.get_db();
        assert_eq!(local_class_table_member_ids(db, &bound, &speed).len(), 1);

        ws.analysis.remove_file_by_uri(&uri);
        let db = ws.analysis.compilation.get_db();
        assert!(local_class_table_member_ids(db, &bound, &speed).is_empty());

        ws.def_file(path, BOUND);
        let mut cold = VirtualWorkspace::new();
        cold.def_file(path, BOUND);
        let reopened =
            local_class_table_member_ids(ws.analysis.compilation.get_db(), &bound, &speed);
        let built =
            local_class_table_member_ids(cold.analysis.compilation.get_db(), &bound, &speed);
        assert_eq!(reopened.len(), 1, "reopened {reopened:?}, cold {built:?}");
        fn sites(ids: &[crate::LuaMemberId]) -> Vec<glua_parser::LuaSyntaxId> {
            ids.iter().map(|id| id.get_syntax_id()).collect()
        }
        assert_eq!(sites(&reopened), sites(&built));
        assert_eq!(ws.semantic_digest(), cold.semantic_digest());
    }

    /// A field of a class's table literal in one of the class's files types a
    /// read through the class in another file.
    #[test]
    fn local_class_table_member_types_a_read_in_another_file() {
        use crate::VirtualWorkspace;

        use super::local_class_table_member_ids;

        let mut ws = VirtualWorkspace::new();
        ws.def_files(vec![
            (
                "lua/autorun/shared/sh_radio.lua",
                r#"
                ---@class RadioPreset
                "#,
            ),
            (
                "lua/autorun/shared/sh_radio_presets.lua",
                r#"
                ---@class RadioPreset

                ---@type RadioPreset
                local preset = { volume = 1 }
                "#,
            ),
        ]);
        let reader = ws.def_file(
            "lua/autorun/client/cl_radio.lua",
            r#"
            ---@param preset RadioPreset
            local function apply(preset)
                local volume = preset.volume
                print(volume)
            end
            "#,
        );
        let preset = LuaTypeDeclId::global("RadioPreset");
        let volume = LuaMemberKey::name("volume");
        assert_eq!(
            local_class_table_member_ids(ws.analysis.compilation.get_db(), &preset, &volume).len(),
            1
        );
        assert_eq!(ws.humanize_type(ws.local_ty(reader, "volume")), "1");
    }

    /// A local without a table literal settled to a class by its uses is not
    /// a table backing the class: the class's bindings do not move.
    #[test]
    fn a_local_settled_to_a_class_without_a_table_literal_binds_nothing() {
        use crate::db_index::derivation::{ABSENT, FactKey};
        use crate::{Emmyrc, VirtualWorkspace};

        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        let file_id = ws.def_file(
            "lua/autorun/client/cl_tuner.lua",
            r#"
            ---@class Entity
            ---@class Radio: Entity
            ---@field Tune fun(self: Radio)

            ---@type Entity
            local tuned
            tuned:Tune()
            print(tuned)
            "#,
        );
        assert_eq!(ws.humanize_type(ws.local_ty(file_id, "tuned")), "Radio");
        let db = ws.analysis.compilation.get_db();
        let radio = LuaTypeDeclId::global("Radio");
        let files = rustc_hash::FxHashSet::from_iter([file_id]);
        assert_eq!(
            db.get_type_index()
                .decls_bound_to_type(&radio, &files)
                .count(),
            0
        );
        assert_eq!(
            db.fact_fingerprint(&FactKey::BoundDecls(radio, file_id)),
            ABSENT
        );
    }

    /// The class→table-owner lookup answers the live decl bindings: editing
    /// the annotation that binds a local table to a class moves the table's
    /// members to the newly bound class without any cache to invalidate.
    #[test]
    fn local_class_table_lookup_follows_decl_rebinds_across_edits() {
        use crate::VirtualWorkspace;

        use super::local_class_table_member_ids;

        const INITIAL: &str = r#"
            ---@class BoundClass
            ---@class OtherClass

            ---@type BoundClass
            local instance = { speed = 10 }

            ---@type OtherClass
            local other = { power = 5 }
        "#;
        const REBOUND: &str = r#"
            ---@class BoundClass
            ---@class OtherClass

            ---@type OtherClass
            local instance = { speed = 10 }

            ---@type OtherClass
            local other = { power = 5 }
        "#;

        let mut ws = VirtualWorkspace::new();
        let uri = ws
            .virtual_url_generator
            .new_uri("lua/autorun/shared/bound.lua");
        ws.analysis
            .update_file_by_uri(&uri, Some(INITIAL.to_string()))
            .map(|(id, _)| id)
            .expect("initial file indexed");
        let bound = LuaTypeDeclId::global("BoundClass");
        let other = LuaTypeDeclId::global("OtherClass");
        let speed = LuaMemberKey::name("speed");
        let db = ws.analysis.compilation.get_db();
        assert_eq!(
            local_class_table_member_ids(db, &bound, &speed).len(),
            1,
            "the table bound to BoundClass backs it",
        );
        assert!(
            local_class_table_member_ids(db, &other, &speed).is_empty(),
            "no table bound to OtherClass carries speed yet",
        );

        ws.analysis
            .update_file_by_uri(&uri, Some(REBOUND.to_string()))
            .map(|(id, _)| id)
            .expect("rebound file indexed");
        let db = ws.analysis.compilation.get_db();
        assert!(
            local_class_table_member_ids(db, &bound, &speed).is_empty(),
            "rebinding the only table away leaves BoundClass with no backer",
        );
        assert_eq!(
            local_class_table_member_ids(db, &other, &speed).len(),
            1,
            "the rebound table now backs OtherClass",
        );
    }

    fn assert_cached_matches_uncached(
        ws: &VirtualWorkspace,
        cache: &mut LuaInferCache,
        type_id: &LuaTypeDeclId,
        key: &LuaMemberKey,
    ) -> Vec<crate::LuaMemberId> {
        let db = ws.analysis.compilation.get_db();
        let uncached = local_class_table_member_ids(db, type_id, key);
        let cached = cached_local_class_table_member_ids(db, cache, type_id, key);
        assert_eq!(
            cached.as_ref(),
            &uncached,
            "cached and uncached agree for {}::{:?}",
            type_id.get_name(),
            key,
        );
        uncached
    }

    #[test]
    fn cached_local_class_table_ids_reuse_hit_and_stay_sorted() {
        const CONTENT: &str = r#"
            ---@class SortedClass
            ---@type SortedClass
            local first = { speed = 1 }
            ---@type SortedClass
            local second = { speed = 2 }
        "#;

        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def_file("lua/autorun/shared/sorted.lua", CONTENT);
        let type_id = LuaTypeDeclId::global("SortedClass");
        let key = LuaMemberKey::name("speed");
        let mut cache = LuaInferCache::new(file_id, Default::default());

        let db = ws.analysis.compilation.get_db();
        let uncached = local_class_table_member_ids(db, &type_id, &key);
        assert_eq!(uncached.len(), 2, "both bound tables back the class");
        let first_hit = cached_local_class_table_member_ids(db, &mut cache, &type_id, &key);
        assert_eq!(first_hit.as_ref(), &uncached);
        let second_hit = cached_local_class_table_member_ids(db, &mut cache, &type_id, &key);
        assert!(
            Arc::ptr_eq(&first_hit, &second_hit),
            "unchanged query reuses the cached allocation",
        );
        assert_eq!(second_hit.as_ref(), &uncached);
        let positions: Vec<_> = second_hit.iter().map(|id| id.get_position()).collect();
        assert!(
            positions.windows(2).all(|w| w[0] <= w[1]),
            "repeated query returns the same sorted ids: {:?}",
            positions,
        );
    }

    #[test]
    fn cached_local_class_table_ids_see_first_member_insertion() {
        const EMPTY: &str = r#"
            ---@class GrowingClass
            ---@type GrowingClass
            local box = {}
        "#;
        const FILLED: &str = r#"
            ---@class GrowingClass
            ---@type GrowingClass
            local box = { speed = 1 }
        "#;

        let mut ws = VirtualWorkspace::new();
        let path = "lua/autorun/shared/growing.lua";
        let file_id = ws.def_file(path, EMPTY);
        let type_id = LuaTypeDeclId::global("GrowingClass");
        let key = LuaMemberKey::name("speed");
        let mut cache = LuaInferCache::new(file_id, Default::default());

        let found = assert_cached_matches_uncached(&ws, &mut cache, &type_id, &key);
        assert!(found.is_empty(), "no table field backs the key yet");

        let uri = ws.virtual_url_generator.new_uri(path);
        ws.analysis
            .update_file_by_uri(&uri, Some(FILLED.to_string()))
            .expect("filled file indexed");
        let found = assert_cached_matches_uncached(&ws, &mut cache, &type_id, &key);
        assert_eq!(
            found.len(),
            1,
            "the cached empty hit is invalidated by the member insertion",
        );
    }

    #[test]
    fn cached_local_class_table_ids_follow_rekey_rehome_and_removal() {
        const SPEED: &str = r#"
            ---@class RekeyClass
            ---@type RekeyClass
            local item = { speed = 1 }
        "#;
        const REKEYED: &str = r#"
            ---@class RekeyClass
            ---@type RekeyClass
            local item = { velocity = 1 }
        "#;
        const SHIFTED: &str = r#"
            ---@class RekeyClass
            -- shifting the table down rehomes its members to a new owner range
            ---@type RekeyClass
            local item = { velocity = 1 }
        "#;
        const REMOVED: &str = r#"
            ---@class RekeyClass
            ---@type RekeyClass
            local item = {}
        "#;

        let mut ws = VirtualWorkspace::new();
        let path = "lua/autorun/shared/rekey.lua";
        let file_id = ws.def_file(path, SPEED);
        let type_id = LuaTypeDeclId::global("RekeyClass");
        let speed = LuaMemberKey::name("speed");
        let velocity = LuaMemberKey::name("velocity");
        let mut cache = LuaInferCache::new(file_id, Default::default());

        let found = assert_cached_matches_uncached(&ws, &mut cache, &type_id, &speed);
        assert_eq!(found.len(), 1, "initial hit populates the cache");

        let uri = ws.virtual_url_generator.new_uri(path);
        ws.analysis
            .update_file_by_uri(&uri, Some(REKEYED.to_string()))
            .expect("rekeyed file indexed");
        let found = assert_cached_matches_uncached(&ws, &mut cache, &type_id, &speed);
        assert!(
            found.is_empty(),
            "the rekeyed-away member is gone after the hit",
        );
        let found = assert_cached_matches_uncached(&ws, &mut cache, &type_id, &velocity);
        assert_eq!(found.len(), 1, "the rekeyed-to member appears");

        ws.analysis
            .update_file_by_uri(&uri, Some(SHIFTED.to_string()))
            .expect("shifted file indexed");
        let found = assert_cached_matches_uncached(&ws, &mut cache, &type_id, &velocity);
        assert_eq!(
            found.len(),
            1,
            "rehoming the table keeps the member visible through the cache",
        );

        ws.analysis
            .update_file_by_uri(&uri, Some(REMOVED.to_string()))
            .expect("emptied file indexed");
        let found = assert_cached_matches_uncached(&ws, &mut cache, &type_id, &velocity);
        assert!(
            found.is_empty(),
            "removing the field after a hit reads empty again",
        );
    }

    #[test]
    fn cached_local_class_table_ids_handle_multiple_decls_across_files() {
        const FILE_A: &str = r#"
            ---@class MultiClass
            ---@type MultiClass
            local a = { speed = 1 }
            ---@type MultiClass
            local b = { speed = 2 }
        "#;
        const FILE_B: &str = r#"
            ---@class MultiClass
            ---@type MultiClass
            local c = { speed = 3 }
        "#;
        const FILE_B_UNBOUND: &str = r#"
            ---@class MultiClass
            ---@class OtherMulti
            ---@type OtherMulti
            local c = { speed = 3 }
        "#;

        let mut ws = VirtualWorkspace::new();
        let path_a = "lua/autorun/shared/multi_a.lua";
        let path_b = "lua/autorun/shared/multi_b.lua";
        let file_a = ws.def_file(path_a, FILE_A);
        ws.def_file(path_b, FILE_B);
        let type_id = LuaTypeDeclId::global("MultiClass");
        let key = LuaMemberKey::name("speed");
        let mut cache = LuaInferCache::new(file_a, Default::default());

        let found = assert_cached_matches_uncached(&ws, &mut cache, &type_id, &key);
        assert_eq!(
            found.len(),
            3,
            "two bound decls in one file plus one across files",
        );
        let order: Vec<_> = found
            .iter()
            .map(|id| (id.file_id, id.get_position()))
            .collect();
        let mut sorted = order.clone();
        sorted.sort();
        assert_eq!(order, sorted, "ids stay in deterministic sorted order");

        let uri_b = ws.virtual_url_generator.new_uri(path_b);
        ws.analysis
            .update_file_by_uri(&uri_b, Some(FILE_B_UNBOUND.to_string()))
            .expect("unbound file indexed");
        let found = assert_cached_matches_uncached(&ws, &mut cache, &type_id, &key);
        assert_eq!(
            found.len(),
            2,
            "unbinding the cross-file table leaves the single-file pair",
        );
    }

    #[test]
    fn cached_local_class_table_ids_ignore_non_table_and_multivalue_initializers() {
        const CONTENT: &str = r#"
            ---@class FilteredClass
            ---@type FilteredClass
            local nontable = 42
            ---@type FilteredClass
            local good = { wanted = 1 }
            local function make() return 1 end
            ---@type FilteredClass
            local x, y = make()
        "#;

        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def_file("lua/autorun/shared/filtered.lua", CONTENT);
        let type_id = LuaTypeDeclId::global("FilteredClass");
        let wanted = LuaMemberKey::name("wanted");
        let mut cache = LuaInferCache::new(file_id, Default::default());

        let found = assert_cached_matches_uncached(&ws, &mut cache, &type_id, &wanted);
        assert_eq!(
            found.len(),
            1,
            "only the table literal backs the class; the number and the call decls do not",
        );
    }

    #[test]
    fn cached_local_class_table_ids_follow_decl_bind_and_clear_drops() {
        const BOUND: &str = r#"
            ---@class CachedBound
            ---@class CachedOther
            ---@type CachedBound
            local instance = { speed = 10 }
        "#;
        const REBOUND: &str = r#"
            ---@class CachedBound
            ---@class CachedOther
            ---@type CachedOther
            local instance = { speed = 10 }
        "#;

        let mut ws = VirtualWorkspace::new();
        let path = "lua/autorun/shared/cached_bound.lua";
        let file_id = ws.def_file(path, BOUND);
        let bound = LuaTypeDeclId::global("CachedBound");
        let other = LuaTypeDeclId::global("CachedOther");
        let speed = LuaMemberKey::name("speed");
        let mut cache = LuaInferCache::new(file_id, Default::default());

        let found = assert_cached_matches_uncached(&ws, &mut cache, &bound, &speed);
        assert_eq!(found.len(), 1, "bound table backs its class");
        let found = assert_cached_matches_uncached(&ws, &mut cache, &other, &speed);
        assert!(found.is_empty(), "no table backs the other class yet");

        let uri = ws.virtual_url_generator.new_uri(path);
        ws.analysis
            .update_file_by_uri(&uri, Some(REBOUND.to_string()))
            .expect("rebound file indexed");
        let found = assert_cached_matches_uncached(&ws, &mut cache, &bound, &speed);
        assert!(
            found.is_empty(),
            "rebinding away invalidates the earlier hit",
        );
        let found = assert_cached_matches_uncached(&ws, &mut cache, &other, &speed);
        assert_eq!(found.len(), 1, "the rebound table backs the other class");

        cache.clear();
        assert!(
            cache.local_class_table_member_ids_cache.is_empty(),
            "full clear drops the entries",
        );
        let found = assert_cached_matches_uncached(&ws, &mut cache, &other, &speed);
        assert_eq!(found.len(), 1, "lookup still agrees after a clear");
    }
}

#[derive(Debug, Clone)]
pub(crate) struct DynamicFieldResolution {
    pub typ: LuaType,
    pub base_typ: LuaType,
    pub semantic_decl: Option<LuaSemanticDeclId>,
    pub installed_present: bool,
    pub slot_absent_without_runtime: bool,
    /// Whether only fallback writers give the type.
    pub is_fallback: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DynamicFieldDefinitionVisibility {
    Runtime,
    ShapeOnly,
}

#[derive(Clone)]
struct InstalledFieldSource {
    site: InFiled<TextRange>,
    binding: crate::InstalledBinding,
}

struct VisibleDynamicFieldDefinition {
    member_id: Option<LuaMemberId>,
    visibility: DynamicFieldDefinitionVisibility,
    installed: Option<InstalledFieldSource>,
}

impl VisibleDynamicFieldDefinition {
    fn is_fallback(&self) -> bool {
        self.installed
            .as_ref()
            .is_some_and(|installed| installed.binding.fallback)
    }

    /// Whether an assignment that names the field writes it, not a call that
    /// passes the owner to a function.
    fn is_direct_write(&self) -> bool {
        self.installed.is_none() && self.member_id.is_some()
    }
}

/// Where in the caller file the answer of a dynamic field read holds.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum DynamicFieldSite {
    /// Anywhere: the read named no offset.
    File,
    /// Wherever these states run: no writer in the file was consulted.
    States(GmodStateMask),
    /// Wherever these states run in one function, or outside all of them.
    Function(GmodStateMask, Option<TextRange>),
    /// Only at this offset.
    At(TextSize),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum AccessNeed {
    States,
    Function,
    Position,
}

/// Where a dynamic field is read from, noting how much of that its visible
/// writers depend on.
struct DynamicFieldAccess {
    position: Option<TextSize>,
    need: std::cell::Cell<AccessNeed>,
}

impl DynamicFieldAccess {
    fn new(position: Option<TextSize>) -> Self {
        Self {
            position,
            need: std::cell::Cell::new(AccessNeed::States),
        }
    }

    fn needs(&self, need: AccessNeed) {
        self.need.set(self.need.get().max(need));
    }
}

/// Whether `expr` is the `BaseClass` of a scripted class, a `DEFINE_BASECLASS`
/// local or a `BaseClass` field: the base's own table, never a subtype of it.
pub(crate) fn holds_base_class_table(
    db: &DbIndex,
    file_id: FileId,
    expr: &glua_parser::LuaExpr,
) -> bool {
    use glua_parser::{LuaAstNode, LuaExpr, LuaIndexKey};

    match expr {
        LuaExpr::NameExpr(name) => {
            name.get_name_text().as_deref() == Some("BaseClass")
                && db
                    .get_reference_index()
                    .get_local_reference(&file_id)
                    .and_then(|references| references.get_decl_id(&name.get_range()))
                    .is_some_and(|decl_id| is_base_class_local(db, &decl_id))
        }
        LuaExpr::IndexExpr(index) => matches!(
            index.get_index_key(),
            Some(LuaIndexKey::Name(name)) if name.get_name_text() == "BaseClass"
        ),
        _ => false,
    }
}

pub(crate) fn is_base_class_local(db: &DbIndex, decl_id: &crate::LuaDeclId) -> bool {
    db.get_decl_index()
        .get_decl(decl_id)
        .is_some_and(|decl| decl.is_macro_local())
}

pub(crate) fn resolve_dynamic_field_member(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    prefix_type: &LuaType,
    member_key: &LuaMemberKey,
    access_position: Option<TextSize>,
) -> Result<Option<DynamicFieldResolution>, InferFailReason> {
    resolve_dynamic_field_member_as(db, cache, prefix_type, member_key, access_position, false)
}

/// Installed dynamic writers of `member_key` alone, without legacy writers.
pub(crate) fn resolve_installed_dynamic_field_member_as(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    prefix_type: &LuaType,
    member_key: &LuaMemberKey,
    access_position: Option<TextSize>,
    inherited: bool,
) -> Result<Option<DynamicFieldResolution>, InferFailReason> {
    resolve_dynamic_field_member_mode(
        db,
        cache,
        prefix_type,
        member_key,
        access_position,
        inherited,
        true,
    )
}

/// A table whose fields fill those another table lacks.
pub(crate) struct FillingTable {
    pub(crate) typ: LuaType,
    /// The function whose code fills them, or the file outside of any: what
    /// fills them in one of these does so in the order it is listed.
    pub(crate) scope: (FileId, Option<TextRange>),
    /// Whether the code that fills them may not run.
    pub(crate) conditional: bool,
}

/// The tables that fill the fields `prefix_type` lacks at `access_position`.
pub(crate) fn filling_tables(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    prefix_type: &LuaType,
    access_position: Option<TextSize>,
) -> Vec<FillingTable> {
    let visible = cache.dynamic_fields_visible();
    filling_sources(
        db,
        cache.get_file_id(),
        visible,
        prefix_type,
        access_position,
    )
    .into_iter()
    .filter_map(|source| {
        let typ = installed_binding_type(db, cache, &source).filter(|typ| !typ.is_unknown())?;
        Some(filling_table(db, source, typ))
    })
    .collect()
}

/// The tables that ever fill the fields `table` lacks, as the index alone tells
/// them, without inferring: one it does not tell has the type `unknown`.
fn indexed_filling_tables(db: &DbIndex, table: &InFiled<TextRange>) -> Vec<FillingTable> {
    indexed_filling_sources(db, table)
        .into_iter()
        .map(|source| {
            let typ = source
                .binding
                .rhs
                .as_ref()
                .and_then(|rhs| indexed_table_type(db, rhs))
                .unwrap_or(LuaType::Unknown);
            filling_table(db, source, typ)
        })
        .collect()
}

/// The type of the table literal, never rebound local or `table.Inherit` result
/// at `expr`.
fn indexed_table_type(db: &DbIndex, expr: &InFiled<TextRange>) -> Option<LuaType> {
    match unparen_rhs_expr(&installed_rhs_expr(db, expr)?) {
        LuaExpr::TableExpr(table) => Some(LuaType::TableConst(InFiled::new(
            expr.file_id,
            table.get_range(),
        ))),
        LuaExpr::NameExpr(name) => {
            let references = db.get_reference_index();
            let decl_id = references.get_var_reference_decl(&expr.file_id, name.get_range())?;
            if references.decl_references(&decl_id)?.mutable {
                return None;
            }
            let fact = db.get_type_index().get_type_fact(&decl_id.into())?;
            Some(fact.typ().clone())
        }
        LuaExpr::CallExpr(call) => {
            let site = InFiled::new(expr.file_id, call.get_range());
            let target = call.get_args_list()?.get_args().next()?;
            let target = InFiled::new(expr.file_id, target.get_range());
            let LuaType::TableConst(table) = indexed_table_type(db, &target)? else {
                return None;
            };
            let filled_here = indexed_filling_sources(db, &table)
                .iter()
                .any(|source| source.site == site);
            filled_here.then_some(LuaType::TableConst(table))
        }
        _ => None,
    }
}

fn indexed_filling_sources(db: &DbIndex, table: &InFiled<TextRange>) -> Vec<InstalledFieldSource> {
    let visible = crate::db_index::derivation::dynamic_fields_visible();
    let table_type = LuaType::TableConst(table.clone());
    filling_sources(db, table.file_id, visible, &table_type, None)
}

fn filling_sources(
    db: &DbIndex,
    file_id: FileId,
    dynamic_fields_visible: bool,
    prefix_type: &LuaType,
    access_position: Option<TextSize>,
) -> Vec<InstalledFieldSource> {
    let gmod = &db.get_file_emmyrc(file_id).gmod;
    if !gmod.enabled || !gmod.infer_dynamic_fields {
        return Vec::new();
    }
    if !dynamic_fields_visible {
        record_dynamic_field_read_for_prefix(db, prefix_type, crate::FILLING_TABLE_FIELD);
        return Vec::new();
    }
    if !has_installed_binding(db, prefix_type, crate::FILLING_TABLE_FIELD) {
        return Vec::new();
    }
    let mut sources = dynamic_field_definitions_of(
        db,
        file_id,
        prefix_type,
        crate::FILLING_TABLE_FIELD,
        &DynamicFieldAccess::new(access_position),
        false,
        true,
    )
    .into_iter()
    .filter_map(|definition| definition.installed)
    .collect::<Vec<_>>();
    sources.sort_by_key(|source| source.site.value.start());
    sources
}

fn filling_table(db: &DbIndex, source: InstalledFieldSource, typ: LuaType) -> FillingTable {
    let InFiled { file_id, value } = source.site;
    let function = db
        .get_member_index()
        .enclosing_function_scope_range(file_id, value.start());
    FillingTable {
        typ,
        scope: (file_id, function),
        conditional: source.binding.conditional,
    }
}

/// The type of a field `read` looks up on each of `fillings`: in each scope, the
/// first that has it gives it. Nil is part of it unless one surely does.
pub(crate) fn filled_field_type<E>(
    db: &DbIndex,
    fillings: Vec<FillingTable>,
    mut read: impl FnMut(&LuaType) -> Result<Option<LuaType>, E>,
) -> Result<Option<LuaType>, E> {
    let mut types = Vec::new();
    let mut filled_in = Vec::new();
    let mut surely_filled = false;
    for filling in fillings {
        if filled_in.contains(&filling.scope) {
            continue;
        }
        let Some(typ) = read(&filling.typ)? else {
            continue;
        };
        surely_filled |= !filling.conditional;
        if !filling.conditional && !typ.is_nullable() {
            filled_in.push(filling.scope);
        }
        types.push(typ);
    }
    if types.is_empty() {
        return Ok(None);
    }
    let typ = TypeOps::union_all(db, types);
    Ok(Some(if !filled_in.is_empty() {
        TypeOps::Remove.apply(db, &typ, &LuaType::Nil)
    } else if surely_filled {
        typ
    } else {
        TypeOps::Union.apply(db, &typ, &LuaType::Nil)
    }))
}

/// [`resolve_dynamic_field_member`] for a lookup that reached `prefix_type`
/// from one of its subclasses: a class passes down only the fields written on
/// it, not those its other subclasses' writes put there.
pub(crate) fn resolve_inherited_dynamic_field_member(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    prefix_type: &LuaType,
    member_key: &LuaMemberKey,
    access_position: Option<TextSize>,
) -> Result<Option<DynamicFieldResolution>, InferFailReason> {
    resolve_dynamic_field_member_as(db, cache, prefix_type, member_key, access_position, true)
}

/// `inherited` as for [`resolve_inherited_dynamic_field_member`].
fn resolve_dynamic_field_member_as(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    prefix_type: &LuaType,
    member_key: &LuaMemberKey,
    access_position: Option<TextSize>,
    inherited: bool,
) -> Result<Option<DynamicFieldResolution>, InferFailReason> {
    resolve_dynamic_field_member_mode(
        db,
        cache,
        prefix_type,
        member_key,
        access_position,
        inherited,
        false,
    )
}

fn resolve_dynamic_field_member_mode(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    prefix_type: &LuaType,
    member_key: &LuaMemberKey,
    access_position: Option<TextSize>,
    inherited: bool,
    installed_only: bool,
) -> Result<Option<DynamicFieldResolution>, InferFailReason> {
    let gmod = &db.get_file_emmyrc(cache.get_file_id()).gmod;
    if !gmod.enabled || !gmod.infer_dynamic_fields || !cache.dynamic_fields_visible() {
        if gmod.enabled && gmod.infer_dynamic_fields && !cache.dynamic_fields_visible() {
            if let Some(field_name) = member_key.get_name() {
                record_dynamic_field_read_for_prefix(db, prefix_type, field_name);
            }
        }
        return Ok(None);
    }

    let Some(field_name) = member_key.get_name() else {
        return Ok(None);
    };
    if installed_only && !has_installed_binding(db, prefix_type, field_name) {
        return Ok(None);
    }

    let caller_file_id = cache.get_file_id();
    let mut cache_key = (
        prefix_type.clone(),
        member_key.clone(),
        DynamicFieldSite::File,
        inherited,
        installed_only,
    );
    let mut shared_sites = None;
    if let Some(position) = access_position {
        let states = effective_dynamic_field_state_mask(db, caller_file_id, access_position);
        let function = db
            .get_member_index()
            .enclosing_function_scope_range(caller_file_id, position);
        let sites = [
            DynamicFieldSite::States(states),
            DynamicFieldSite::Function(states, function),
        ];
        for site in sites {
            cache_key.2 = site;
            if let Some(cached) = cache.tracked_get(
                |cache| &mut cache.dynamic_field_resolution_cache,
                &cache_key,
            ) {
                return Ok(cached);
            }
        }
        shared_sites = Some(sites);
        cache_key.2 = DynamicFieldSite::At(position);
    }
    if let Some(cached) = cache.tracked_get(
        |cache| &mut cache.dynamic_field_resolution_cache,
        &cache_key,
    ) {
        return Ok(cached);
    }

    let frame = crate::db_index::derivation::open_frame();
    let access = DynamicFieldAccess::new(access_position);
    let resolved = resolve_dynamic_field_uncached(
        db,
        cache,
        prefix_type,
        field_name,
        &access,
        inherited,
        installed_only,
    );
    let provenance = cache.close_frame(frame);
    // An answer the frame does not vouch for may have been cut short by the
    // evaluation around this read, so it stays with the read. That no writer
    // is visible is read off the index alone.
    if let Some([states, function]) = shared_sites
        && (provenance.is_ok() || resolved.is_none())
    {
        match access.need.get() {
            AccessNeed::States => cache_key.2 = states,
            AccessNeed::Function => cache_key.2 = function,
            AccessNeed::Position => {}
        }
    }
    cache
        .dynamic_field_resolution_cache
        .insert(cache_key, resolved.clone(), provenance);
    Ok(resolved)
}

fn has_installed_binding(db: &DbIndex, prefix_type: &LuaType, name: &str) -> bool {
    use crate::DynamicFieldOwner;
    let has = |owner: DynamicFieldOwner| {
        if db.has_installed_binding(&owner, name) {
            return true;
        }
        crate::db_index::derivation::note_installed_field_read(&owner, name);
        false
    };
    let table_has = |table: &InFiled<TextRange>| {
        has(crate::canonical_dynamic_field_owner(
            db,
            DynamicFieldOwner::Table(table.clone()),
        ))
    };
    match prefix_type {
        LuaType::Ref(id) | LuaType::Def(id) => has(DynamicFieldOwner::Type(id.clone())),
        LuaType::TableConst(range) => table_has(range),
        LuaType::Instance(instance) => {
            (instance.get_kind() != LuaInstanceKind::Shared && table_has(instance.get_range()))
                || has_installed_binding(db, instance.get_base(), name)
        }
        _ => false,
    }
}

fn resolve_dynamic_field_uncached(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    prefix_type: &LuaType,
    field_name: &str,
    access: &DynamicFieldAccess,
    inherited: bool,
    installed_only: bool,
) -> Option<DynamicFieldResolution> {
    let caller_file_id = cache.get_file_id();
    let mut definitions = match prefix_type {
        LuaType::Ref(type_id) | LuaType::Def(type_id) if inherited => {
            dynamic_field_definitions_for_owner(
                db,
                caller_file_id,
                &crate::DynamicFieldOwner::Type(type_id.clone()),
                field_name,
                access,
                None,
                true,
                installed_only,
            )
        }
        _ => dynamic_field_definitions_of(
            db,
            caller_file_id,
            prefix_type,
            field_name,
            access,
            false,
            installed_only,
        ),
    };
    if definitions
        .iter()
        .any(|definition| !definition.is_direct_write())
        && is_annotated_member(db, cache, prefix_type, field_name, access)
    {
        definitions.retain(VisibleDynamicFieldDefinition::is_direct_write);
    }
    if definitions.is_empty() {
        return None;
    }
    Some(dynamic_field_definitions_type(
        db,
        cache,
        definitions,
        false,
    ))
}

/// Whether a generated accessor method says nothing of the value it returns.
fn is_untyped_accessor(feature: LuaMemberFeature, typ: &LuaType) -> bool {
    feature == LuaMemberFeature::FileMethodDecl
        && matches!(typ, LuaType::DocFunction(func) if func.get_ret().is_any())
}

/// Whether an annotation states the type of the member `field_name` that
/// `prefix_type` has or, where it has none, inherits: what functions write to
/// it does not change it.
fn is_annotated_member(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    prefix_type: &LuaType,
    field_name: &str,
    access: &DynamicFieldAccess,
) -> bool {
    let Some(key) = key_type_to_member_key(&crate::installed_key_lua_type(field_name)) else {
        return false;
    };
    let file_id = cache.get_file_id();
    let members = db.get_member_index();
    let mut pending = vec![prefix_type.clone()];
    let mut seen = FxHashSet::default();
    while let Some(typ) = pending.pop() {
        if !seen.insert(typ.clone()) {
            continue;
        }
        let class_id = match &typ {
            LuaType::Ref(id) | LuaType::Def(id) => Some(id.clone()),
            LuaType::Generic(generic) => Some(generic.get_base_type_id()),
            _ => None,
        };
        let owners = match &class_id {
            Some(id) => [
                Some(LuaMemberOwner::Type(id.clone())),
                id.global_member_owner(db),
            ],
            None => [member_owner_for_prefix(&typ), None],
        };
        for owner in owners.into_iter().flatten() {
            let Some(item) = members.get_member_item(&owner, &key) else {
                continue;
            };
            access.needs(AccessNeed::Position);
            let visible = match access.position {
                Some(position) => {
                    item.visible_member_ids_with_realm_at_offset(db, &file_id, position)
                }
                None => item.visible_member_ids_with_realm(db, &file_id),
            };
            if !visible.is_empty() {
                return visible.into_iter().any(|id| {
                    let Some(feature) = members.get_member(&id).map(crate::LuaMember::get_feature)
                    else {
                        return false;
                    };
                    feature.is_meta_decl()
                        || db
                            .get_type_index()
                            .get_type_cache(&id.into())
                            .is_some_and(|cache| {
                                cache.is_doc() && !is_untyped_accessor(feature, cache.as_type())
                            })
                });
            }
        }
        if let LuaType::Instance(instance) = &typ {
            pending.push(instance.get_base().clone());
        }
        let Some(id) = class_id else {
            continue;
        };
        let super_types = match access.position {
            Some(position) => cached_visible_super_types(db, cache, &id, position),
            None => db.get_type_index().get_super_types(&id).map(Into::into),
        };
        if let Some(super_types) = super_types {
            access.needs(AccessNeed::Position);
            pending.extend(super_types.iter().rev().cloned());
        }
    }
    false
}

/// What `field_name` holds on `prefix_type` at `access_position`, from every
/// dynamic writer but those `skip` names: `None` when it names none of them,
/// and an inner `None` when no other writer is left.
pub(crate) fn dynamic_field_type_without(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    prefix_type: &LuaType,
    field_name: &str,
    access_position: TextSize,
    skip: impl Fn(&mut LuaInferCache, LuaMemberId) -> bool,
) -> Option<Option<LuaType>> {
    let caller_file_id = cache.get_file_id();
    let gmod = &db.get_file_emmyrc(caller_file_id).gmod;
    if !gmod.enabled || !gmod.infer_dynamic_fields {
        return None;
    }
    let mut skipped = Vec::new();
    let mut kept = Vec::new();
    for definition in dynamic_field_definitions(
        db,
        caller_file_id,
        prefix_type,
        field_name,
        Some(access_position),
    ) {
        match definition.member_id {
            Some(member_id) if skip(cache, member_id) => skipped.push(definition),
            _ => kept.push(definition),
        }
    }
    if skipped.is_empty() {
        return None;
    }
    if kept.is_empty() {
        return Some(None);
    }
    Some(Some(
        dynamic_field_definitions_type(db, cache, kept, true).typ,
    ))
}

/// The type the dynamic writers `definitions` give a field, with the member
/// the first of them names. `informative_only` leaves out writers whose value
/// is `any` or `unknown`, which say nothing of the field. A writer whose value
/// is unresolved adds no type while another writer has one, as a member
/// slot's untyped writers do not: otherwise the floor a cycle of writers took
/// before one of them landed stays in the field for good. The fallback writers
/// give the type only when the others have none.
fn dynamic_field_definitions_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    definitions: Vec<VisibleDynamicFieldDefinition>,
    informative_only: bool,
) -> DynamicFieldResolution {
    let installed_present = definitions
        .iter()
        .any(|definition| definition.installed.is_some());
    let (fallbacks, others): (Vec<_>, Vec<_>) = definitions
        .into_iter()
        .partition(VisibleDynamicFieldDefinition::is_fallback);
    let mut joined = joined_definitions_type(db, cache, others, informative_only);
    let is_fallback = joined.0.is_unknown() && !fallbacks.is_empty();
    if is_fallback {
        joined = joined_definitions_type(db, cache, fallbacks, informative_only);
    }
    let (base_typ, semantic_decl, slot_absent_without_runtime) = joined;
    let typ = if slot_absent_without_runtime {
        TypeOps::Union.apply(db, &base_typ, &LuaType::Nil)
    } else {
        base_typ.clone()
    };
    DynamicFieldResolution {
        typ,
        base_typ,
        semantic_decl,
        installed_present,
        slot_absent_without_runtime,
        is_fallback,
    }
}

fn joined_definitions_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    definitions: Vec<VisibleDynamicFieldDefinition>,
    informative_only: bool,
) -> (LuaType, Option<LuaSemanticDeclId>, bool) {
    let mut member_types = Vec::new();
    let mut semantic_decl = None;
    let mut has_runtime_type = false;
    for definition in definitions {
        if let Some(installed) = &definition.installed {
            if semantic_decl.is_none()
                && let Some(member_id) = definition.member_id
            {
                semantic_decl = Some(LuaSemanticDeclId::Member(member_id));
            }
            if installed.binding.deferred {
                continue;
            }
            if let Some(typ) = installed_binding_type(db, cache, installed)
                && !(informative_only && matches!(typ, LuaType::Any | LuaType::Unknown))
            {
                member_types.push(typ);
                if definition.visibility == DynamicFieldDefinitionVisibility::Runtime {
                    if !installed.binding.conditional {
                        has_runtime_type = true;
                    } else if let Some(id) = installed.binding.prior_element
                        && id.file_id == cache.get_file_id()
                        && !db.get_file_emmyrc(id.file_id).strict.array_index
                        && let Some(member) = db.get_member_index().get_member(&id)
                        && matches!(member.get_key(), LuaMemberKey::ExprType(t) if matches!(t.as_ref(), LuaType::Integer | LuaType::Number))
                        && let Some(value) = dynamic_field_member_type(db, cache, &id)
                        && crate::db_index::is_informative_type(&value)
                    {
                        member_types.push(value);
                        has_runtime_type = true;
                    }
                }
            }
            continue;
        }
        let Some(member_id) = definition.member_id else {
            continue;
        };
        if semantic_decl.is_none() {
            semantic_decl = Some(LuaSemanticDeclId::Member(member_id));
        }
        if let Some(typ) = dynamic_field_member_type(db, cache, &member_id)
            && !(informative_only && matches!(typ, LuaType::Any | LuaType::Unknown))
        {
            member_types.push(typ);
            if definition.visibility == DynamicFieldDefinitionVisibility::Runtime {
                has_runtime_type = true;
            }
        }
    }
    if member_types.iter().any(|typ| !typ.is_unknown()) {
        member_types.retain(|typ| !typ.is_unknown());
    }

    let slot_absent_without_runtime = !member_types.is_empty() && !has_runtime_type;

    let typ = match member_types.as_slice() {
        // Finding no contributing member says nothing about what the field
        // holds, so the honest answer is unresolved rather than unconstrained.
        [] => LuaType::Unknown,
        [only] => only.clone(),
        _ => LuaType::from_vec(member_types),
    };
    (typ, semantic_decl, slot_absent_without_runtime)
}

fn dynamic_field_member_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    member_id: &LuaMemberId,
) -> Option<LuaType> {
    if let Some(cached) = cache.tracked_get(|cache| &mut cache.dynamic_field_type_cache, member_id)
    {
        return cached;
    }

    if let Some(mark) = cache.dynamic_field_resolving.get(member_id) {
        crate::db_index::derivation::consult_cycle(*mark);
        return None;
    }

    let frame = crate::db_index::derivation::open_frame();
    cache
        .dynamic_field_resolving
        .insert(*member_id, crate::db_index::derivation::scope_mark());
    let result = dynamic_field_member_type_inner(db, cache, member_id);
    cache.dynamic_field_resolving.remove(member_id);
    cache.tracked_insert(
        |cache| &mut cache.dynamic_field_type_cache,
        *member_id,
        result.clone(),
        frame,
    );
    result
}

fn dynamic_field_member_type_inner(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    member_id: &LuaMemberId,
) -> Option<LuaType> {
    if let Some(type_cache) = db.get_type_index().get_type_cache(&(*member_id).into()) {
        let typ = type_cache.as_type().clone();
        if !matches!(
            typ,
            LuaType::Any | LuaType::Unknown | LuaType::Nil | LuaType::Table
        ) {
            return Some(typ);
        }
    }

    let root = db
        .get_vfs()
        .syntax_tree_around(&member_id.file_id, member_id.get_syntax_id().get_range())?
        .get_red_root();
    let node = member_id.get_syntax_id().to_node_from_root(&root)?;

    if let Some(table_field) = LuaTableField::cast(node.clone()) {
        let value_expr = table_field.get_value_expr()?;
        if member_id.file_id == cache.get_file_id() {
            return infer_expr(db, cache, value_expr).ok();
        }
        return cache.with_definition_cache(member_id.file_id, |cache| {
            infer_expr(db, cache, value_expr).ok()
        });
    }

    if let Some(index_expr) = LuaIndexExpr::cast(node.clone()) {
        let assign_node = index_expr.syntax().parent()?;
        let assign_stat = LuaAssignStat::cast(assign_node)?;
        let (vars, exprs) = assign_stat.get_var_and_expr_list();
        let value_idx = vars
            .iter()
            .position(|var| var.syntax().text_range() == node.text_range())?;
        let infer = |cache: &mut LuaInferCache| {
            infer_expr_list_value_type_at(db, cache, &exprs, value_idx)
                .ok()
                .map(|typ| typ.unwrap_or(LuaType::Nil))
        };
        if member_id.file_id == cache.get_file_id() {
            return infer(cache);
        }
        return cache.with_definition_cache(member_id.file_id, infer);
    }

    None
}

fn installed_binding_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    installed: &InstalledFieldSource,
) -> Option<LuaType> {
    let cache_key = crate::semantic::cache::InstalledBindingCacheKey {
        site: installed.site.clone(),
        binding: installed.binding.clone(),
    };
    if let Some(cached) =
        cache.tracked_get(|cache| &mut cache.installed_binding_type_cache, &cache_key)
    {
        return cached;
    }
    if let Some(mark) = cache.installed_binding_resolving.get(&cache_key) {
        crate::db_index::derivation::consult_cycle(*mark);
        return None;
    }
    let frame = crate::db_index::derivation::open_frame();
    cache
        .installed_binding_resolving
        .insert(cache_key.clone(), crate::db_index::derivation::scope_mark());
    let result = installed_binding_type_inner(db, cache, installed);
    cache.installed_binding_resolving.remove(&cache_key);
    cache.tracked_insert(
        |cache| &mut cache.installed_binding_type_cache,
        cache_key,
        result.clone(),
        frame,
    );
    result
}

fn installed_binding_type_inner(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    installed: &InstalledFieldSource,
) -> Option<LuaType> {
    if installed.binding.rhs_unknown {
        return Some(LuaType::Unknown);
    }
    if matches!(
        installed.binding.rhs_access,
        crate::InstalledRhsAccess::KeyValue
    ) {
        return Some(crate::installed_key_lua_type(&installed.binding.field_name));
    }
    let Some(rhs) = &installed.binding.rhs else {
        return Some(LuaType::Nil);
    };
    let expr = installed_rhs_expr(db, rhs)?;
    let call_realm = db
        .get_gmod_infer_index()
        .get_realm_at_offset(&installed.site.file_id, installed.site.value.start());
    let rhs_construction = installed_rhs_construction(&expr, rhs.file_id);
    let definition_key = (rhs.clone(), call_realm);
    let previous_realm = cache.set_query_realm(Some(call_realm));
    let base_type = if let Some(cached) = cache.tracked_get(
        |cache| &mut cache.installed_definition_rhs_cache,
        &definition_key,
    ) {
        cached
    } else {
        #[cfg(test)]
        INSTALLED_DEFINITION_RHS_INFERENCES.with(|count| count.set(count.get() + 1));
        let frame = crate::db_index::derivation::open_frame();
        let result = if rhs.file_id == cache.get_file_id() {
            infer_expr(db, cache, expr).ok()
        } else {
            cache.with_definition_cache(rhs.file_id, |cache| {
                let previous = cache.set_query_realm(Some(call_realm));
                let result = infer_expr(db, cache, expr).ok();
                cache.restore_query_realm(previous);
                result
            })
        };
        cache.tracked_insert(
            |cache| &mut cache.installed_definition_rhs_cache,
            definition_key,
            result.clone(),
            frame,
        );
        result
    };
    cache.restore_query_realm(previous_realm);
    let typ = base_type?;
    let typ = match rhs_construction {
        Some((origin, is_table)) => {
            let shared_call_owner = another_installed_rhs_may_allocate(db, installed, rhs);
            give_constructed_rhs_call_identity(
                db,
                &installed.site,
                &origin,
                is_table,
                shared_call_owner,
                typ,
            )
        }
        None => typ,
    };
    Some(
        match apply_installed_rhs_access(db, &installed.binding, call_realm, typ) {
            LuaType::Def(id) => LuaType::Ref(id),
            typ => typ,
        },
    )
}

fn installed_rhs_expr(db: &DbIndex, rhs: &InFiled<TextRange>) -> Option<LuaExpr> {
    let root = db
        .get_vfs()
        .syntax_tree_around(&rhs.file_id, rhs.value)?
        .get_red_root();
    root.covering_element(rhs.value)
        .ancestors()
        .find_map(LuaExpr::cast)
        .filter(|expr| expr.get_range() == rhs.value)
}

fn installed_rhs_construction(
    expr: &LuaExpr,
    file_id: FileId,
) -> Option<(InFiled<TextRange>, bool)> {
    let range = expr.get_range();
    match unparen_rhs_expr(expr) {
        LuaExpr::TableExpr(_) => Some((InFiled::new(file_id, range), true)),
        LuaExpr::CallExpr(_) => Some((InFiled::new(file_id, range), false)),
        LuaExpr::BinaryExpr(binary)
            if binary
                .get_op_token()
                .is_some_and(|op| op.get_op() == glua_parser::BinaryOperator::OpOr) =>
        {
            let (_, fallback) = binary.get_exprs()?;
            let LuaExpr::TableExpr(literal) = unparen_rhs_expr(&fallback) else {
                return None;
            };
            // The fallback literal is allocated anew at each installer call.
            Some((InFiled::new(file_id, literal.get_range()), true))
        }
        _ => None,
    }
}

fn another_installed_rhs_may_allocate(
    db: &DbIndex,
    installed: &InstalledFieldSource,
    rhs: &InFiled<TextRange>,
) -> bool {
    db.dynamic_field_index_for_owner(&installed.binding.owner)
        .get_installed_site(&installed.site)
        .is_some_and(|record| {
            record.bindings.iter().any(|binding| {
                !binding.rhs_unknown
                    && !matches!(binding.rhs_access, crate::InstalledRhsAccess::KeyValue)
                    && binding.rhs.as_ref().is_some_and(|other| {
                        if other == rhs {
                            // An actual argument is evaluated once at the
                            // outer call. A definition can be evaluated by
                            // multiple distinct forwarded calls instead.
                            let is_actual = rhs.file_id == installed.site.file_id
                                && installed.site.value.contains_range(rhs.value);
                            return !is_actual
                                && binding.forwarding != installed.binding.forwarding;
                        }
                        installed_rhs_expr(db, other).is_some_and(|expr| {
                            installed_rhs_construction(&expr, other.file_id).is_some()
                        })
                    })
            })
        })
}

fn snapshot_unowned_installed_table(db: &DbIndex, typ: &LuaType) -> LuaType {
    // One source call range cannot distinguish separate allocations made
    // inside that call. Preserve known fields; leave later mutations open
    // rather than filing them under an owner shared with the other table.
    let mut fields = std::collections::BTreeMap::new();
    let mut index_access = Vec::new();
    for member in find_structural_members(db, typ).into_iter().flatten() {
        match member.key {
            LuaMemberKey::ExprType(key) => index_access.push((*key, member.typ)),
            key => {
                fields
                    .entry(key)
                    .and_modify(|existing| {
                        *existing = TypeOps::Union.apply(db, existing, &member.typ);
                    })
                    .or_insert(member.typ);
            }
        }
    }
    index_access.push((LuaType::Any, LuaType::Unknown));
    LuaType::from(crate::LuaObjectType::new_with_fields(fields, index_access))
}

fn unparen_rhs_expr(expr: &LuaExpr) -> LuaExpr {
    let mut current = expr.clone();
    while let LuaExpr::ParenExpr(paren) = &current {
        let Some(inner) = paren.get_expr() else {
            break;
        };
        current = inner;
    }
    current
}

fn give_constructed_rhs_call_identity(
    db: &DbIndex,
    site: &InFiled<TextRange>,
    rhs: &InFiled<TextRange>,
    is_table_literal: bool,
    shared_call_owner: bool,
    typ: LuaType,
) -> LuaType {
    let site_range = InFiled::new(site.file_id, site.value);
    match typ {
        LuaType::TableConst(range)
            if is_table_literal && range.file_id == rhs.file_id && range.value == rhs.value =>
        {
            if shared_call_owner {
                return snapshot_unowned_installed_table(db, &LuaType::TableConst(range));
            }
            LuaType::Instance(
                crate::LuaInstanceType::with_kind(
                    LuaType::TableConst(range),
                    site_range,
                    crate::LuaInstanceKind::Made,
                )
                .into(),
            )
        }
        LuaType::Instance(instance)
            if !is_table_literal
                && instance.get_range().file_id == rhs.file_id
                && rhs.value.contains_range(instance.get_range().value) =>
        {
            if shared_call_owner {
                return snapshot_unowned_installed_table(db, &LuaType::Instance(instance));
            }
            match instance.get_kind() {
                crate::LuaInstanceKind::Shared => indexed_table(
                    LuaType::Instance(instance),
                    site_range,
                    crate::LuaInstanceKind::Made,
                ),
                kind => indexed_table(instance.get_base().clone(), site_range, kind),
            }
        }
        LuaType::Union(union_type) => {
            let arms = union_type
                .types()
                .map(|arm| {
                    give_constructed_rhs_call_identity(
                        db,
                        site,
                        rhs,
                        is_table_literal,
                        shared_call_owner,
                        arm.clone(),
                    )
                })
                .collect::<Vec<_>>();
            LuaType::from_vec(arms)
        }
        LuaType::MultiLineUnion(union_type) => {
            let arms = union_type
                .get_unions()
                .iter()
                .map(|(arm, _)| {
                    give_constructed_rhs_call_identity(
                        db,
                        site,
                        rhs,
                        is_table_literal,
                        shared_call_owner,
                        arm.clone(),
                    )
                })
                .collect::<Vec<_>>();
            LuaType::from_vec(arms)
        }
        LuaType::TypeGuard(inner) => {
            LuaType::TypeGuard(std::sync::Arc::new(give_constructed_rhs_call_identity(
                db,
                site,
                rhs,
                is_table_literal,
                shared_call_owner,
                (*inner).clone(),
            )))
        }
        other => other,
    }
}

fn apply_installed_rhs_access(
    db: &DbIndex,
    binding: &crate::InstalledBinding,
    realm: crate::GmodRealm,
    typ: LuaType,
) -> LuaType {
    match &binding.rhs_access {
        crate::InstalledRhsAccess::Whole | crate::InstalledRhsAccess::KeyValue => typ,
        crate::InstalledRhsAccess::Field(field) => {
            project_installed_rhs_type(db, &typ, field, realm)
        }
        crate::InstalledRhsAccess::CorrelatedArm {
            key_field,
            rhs_field,
        } => {
            let filtered =
                filter_installed_rhs_arms_by_key(db, &typ, key_field, &binding.field_name, realm);
            match rhs_field {
                Some(field) => project_installed_rhs_type(db, &filtered, field, realm),
                None => filtered,
            }
        }
    }
}

fn project_installed_rhs_type(
    db: &DbIndex,
    typ: &LuaType,
    field: &str,
    realm: crate::GmodRealm,
) -> LuaType {
    match typ {
        LuaType::Union(union_type) => {
            let projected = union_type
                .types()
                .map(|member| project_installed_rhs_type(db, member, field, realm))
                .collect::<Vec<_>>();
            TypeOps::union_all(db, projected)
        }
        LuaType::MultiLineUnion(union_type) => {
            let projected = union_type
                .get_unions()
                .iter()
                .map(|(member, _)| project_installed_rhs_type(db, member, field, realm))
                .collect::<Vec<_>>();
            TypeOps::union_all(db, projected)
        }
        LuaType::TypeGuard(inner) => project_installed_rhs_type(db, inner, field, realm),
        LuaType::Nil => LuaType::Nil,
        LuaType::Any | LuaType::Unknown => LuaType::Unknown,
        _ => {
            let infos = find_members_with_key(db, typ, LuaMemberKey::name(field), true);
            let Some(infos) = infos else {
                return LuaType::Unknown;
            };
            if infos.is_empty() {
                return LuaType::Nil;
            }
            let types = infos
                .into_iter()
                .filter(|info| {
                    if realm == crate::GmodRealm::Unknown {
                        return true;
                    }
                    let Some(LuaSemanticDeclId::Member(id)) = info.property_owner_id else {
                        return true;
                    };
                    let provider = db
                        .get_gmod_infer_index()
                        .get_realm_at_offset(&id.file_id, id.get_syntax_id().get_range().start());
                    realm.is_compatible_with(provider)
                })
                .map(|info| info.typ)
                .collect::<Vec<_>>();
            if types.is_empty() {
                LuaType::Nil
            } else {
                TypeOps::union_all(db, types)
            }
        }
    }
}

fn filter_installed_rhs_arms_by_key(
    db: &DbIndex,
    typ: &LuaType,
    key_field: &str,
    key_field_name: &str,
    realm: crate::GmodRealm,
) -> LuaType {
    let key_literal = crate::decode_installed_field_name(key_field_name);
    match typ {
        LuaType::Union(union_type) => {
            let kept = union_type
                .types()
                .filter(|arm| {
                    let projected = project_installed_rhs_type(db, arm, key_field, realm);
                    installed_key_may_match_type(&projected, &key_literal)
                })
                .cloned()
                .collect::<Vec<_>>();
            if kept.is_empty() {
                typ.clone()
            } else {
                LuaType::from_vec(kept)
            }
        }
        LuaType::MultiLineUnion(union_type) => {
            let kept = union_type
                .get_unions()
                .iter()
                .filter(|(arm, _)| {
                    let projected = project_installed_rhs_type(db, arm, key_field, realm);
                    installed_key_may_match_type(&projected, &key_literal)
                })
                .map(|(arm, _)| arm.clone())
                .collect::<Vec<_>>();
            if kept.is_empty() {
                typ.clone()
            } else {
                LuaType::from_vec(kept)
            }
        }
        LuaType::TypeGuard(inner) => {
            filter_installed_rhs_arms_by_key(db, inner, key_field, key_field_name, realm)
        }
        _ => typ.clone(),
    }
}

fn installed_key_may_match_type(typ: &LuaType, key: &crate::InstalledKeyLiteral) -> bool {
    match typ {
        LuaType::Union(union_type) => union_type
            .types()
            .any(|member| installed_key_may_match_type(member, key)),
        LuaType::MultiLineUnion(union_type) => union_type
            .get_unions()
            .iter()
            .any(|(member, _)| installed_key_may_match_type(member, key)),
        LuaType::TypeGuard(inner) => installed_key_may_match_type(inner, key),
        LuaType::Any | LuaType::Unknown => true,
        LuaType::StringConst(value) | LuaType::DocStringConst(value) => {
            matches!(key, crate::InstalledKeyLiteral::String(expected) if value.as_str() == expected.as_str())
        }
        LuaType::IntegerConst(value) | LuaType::DocIntegerConst(value) => {
            matches!(key, crate::InstalledKeyLiteral::Integer(expected) if value == expected)
        }
        LuaType::BooleanConst(value) | LuaType::DocBooleanConst(value) => {
            matches!(key, crate::InstalledKeyLiteral::Boolean(expected) if value == expected)
        }
        LuaType::String => matches!(key, crate::InstalledKeyLiteral::String(_)),
        LuaType::Integer => matches!(key, crate::InstalledKeyLiteral::Integer(_)),
        LuaType::Boolean => matches!(key, crate::InstalledKeyLiteral::Boolean(_)),
        LuaType::Number | LuaType::FloatConst(_) => {
            matches!(key, crate::InstalledKeyLiteral::Integer(_))
        }
        _ => false,
    }
}

fn dynamic_field_definitions(
    db: &DbIndex,
    caller_file_id: FileId,
    prefix_type: &LuaType,
    field_name: &str,
    access_position: Option<TextSize>,
) -> Vec<VisibleDynamicFieldDefinition> {
    dynamic_field_definitions_of(
        db,
        caller_file_id,
        prefix_type,
        field_name,
        &DynamicFieldAccess::new(access_position),
        false,
        false,
    )
}

/// The dynamic writers of `field_name` on `prefix_type`. `direct_only` leaves
/// out, on a table, the writes other tables propagated to it: a table one call
/// made sees the writes through itself and those into the constructor's own
/// table, not those into the tables other calls made.
fn dynamic_field_definitions_of(
    db: &DbIndex,
    caller_file_id: FileId,
    prefix_type: &LuaType,
    field_name: &str,
    access: &DynamicFieldAccess,
    direct_only: bool,
    installed_only: bool,
) -> Vec<VisibleDynamicFieldDefinition> {
    match prefix_type {
        LuaType::Ref(type_id) | LuaType::Def(type_id) => dynamic_field_definitions_for_owner(
            db,
            caller_file_id,
            &crate::DynamicFieldOwner::Type(type_id.clone()),
            field_name,
            access,
            None,
            direct_only,
            installed_only,
        ),
        LuaType::TableConst(table_range) => dynamic_field_definitions_for_table(
            db,
            caller_file_id,
            table_range,
            field_name,
            access,
            direct_only,
            installed_only,
        ),
        LuaType::Instance(instance) if instance.get_kind() != LuaInstanceKind::Shared => {
            let mut definitions = dynamic_field_definitions_for_table(
                db,
                caller_file_id,
                instance.get_range(),
                field_name,
                access,
                false,
                installed_only,
            );
            definitions.extend(dynamic_field_definitions_of(
                db,
                caller_file_id,
                instance.get_base(),
                field_name,
                access,
                true,
                installed_only,
            ));
            definitions
        }
        LuaType::Instance(instance) => dynamic_field_definitions_of(
            db,
            caller_file_id,
            instance.get_base(),
            field_name,
            access,
            direct_only,
            installed_only,
        ),
        _ => Vec::new(),
    }
}

fn dynamic_field_definitions_for_table(
    db: &DbIndex,
    caller_file_id: FileId,
    table_range: &InFiled<TextRange>,
    field_name: &str,
    access: &DynamicFieldAccess,
    direct_only: bool,
    installed_only: bool,
) -> Vec<VisibleDynamicFieldDefinition> {
    let table_owner = crate::DynamicFieldOwner::Table(table_range.clone());
    let owner = crate::canonical_dynamic_field_owner(db, table_owner.clone());
    let source_min_position = (owner != table_owner)
        .then(|| InFiled::new(table_range.file_id, table_range.value.start()));
    dynamic_field_definitions_for_owner(
        db,
        caller_file_id,
        &owner,
        field_name,
        access,
        source_min_position.as_ref(),
        direct_only,
        installed_only,
    )
}
/// Reads `owner`'s `key` slot and its dynamic field, which register a lookup
/// as their reader; the pass collecting dynamic fields never sees them, so it
/// reads only the slot.
pub(crate) fn record_member_slot_read(db: &DbIndex, owner: &LuaMemberOwner, key: &LuaMemberKey) {
    db.get_member_index().note_member_slot_read(owner, key);
    if let LuaMemberKey::Name(name) = key
        && crate::db_index::derivation::dynamic_fields_visible()
        && let Some(dynamic_owner) = crate::dynamic_field_owner_of(db, owner)
    {
        db.dynamic_field_index_for_field(&dynamic_owner, name.as_str(), false)
            .field_definitions(&dynamic_owner, name.as_str());
        if crate::installed_string_key_has_sentinel(name.as_str()) {
            let installed_name = crate::encode_installed_string_key(name.as_str());
            db.dynamic_field_index_for_field(&dynamic_owner, &installed_name, false)
                .field_definitions(&dynamic_owner, &installed_name);
        }
    }
}

/// Records the masked `(owner, field)` read a visible pass re-derives from;
/// the pass collecting dynamic fields never sees them, so it records none.
fn record_dynamic_field_read_for_prefix(db: &DbIndex, prefix_type: &LuaType, field_name: &str) {
    if !crate::db_index::derivation::dynamic_fields_visible() {
        return;
    }
    // `field_definitions` records the `(owner, field)` read itself.
    fn flag_masked_if_present(db: &DbIndex, owner: &crate::DynamicFieldOwner, field_name: &str) {
        db.dynamic_field_index_for_field(owner, field_name, false)
            .field_definitions(owner, field_name);
    }

    match prefix_type {
        LuaType::Ref(type_id) | LuaType::Def(type_id) => {
            flag_masked_if_present(
                db,
                &crate::DynamicFieldOwner::Type(type_id.clone()),
                field_name,
            );
        }
        LuaType::TableConst(table_range) => {
            let owner = crate::canonical_dynamic_field_owner(
                db,
                crate::DynamicFieldOwner::Table(table_range.clone()),
            );
            flag_masked_if_present(db, &owner, field_name);
        }
        LuaType::Instance(instance) => {
            if instance.get_kind() != LuaInstanceKind::Shared {
                let owner = crate::canonical_dynamic_field_owner(
                    db,
                    crate::DynamicFieldOwner::Table(instance.get_range().clone()),
                );
                flag_masked_if_present(db, &owner, field_name);
            }
            record_dynamic_field_read_for_prefix(db, instance.get_base(), field_name);
        }
        _ => {}
    }
}

fn dynamic_field_definitions_for_owner(
    db: &DbIndex,
    caller_file_id: FileId,
    owner: &crate::DynamicFieldOwner,
    field_name: &str,
    access: &DynamicFieldAccess,
    source_min_position: Option<&InFiled<TextSize>>,
    direct_only: bool,
    installed_only: bool,
) -> Vec<VisibleDynamicFieldDefinition> {
    let dynamic_fields_global = db
        .get_file_emmyrc(caller_file_id)
        .gmod
        .dynamic_fields_global;
    let caller_mask = effective_dynamic_field_state_mask(db, caller_file_id, access.position);
    let access_function = access.position.and_then(|position| {
        db.get_member_index()
            .enclosing_function_scope_range(caller_file_id, position)
    });
    let mut visible = Vec::new();
    // Consulted in the index's canonical order, unfiltered and unsorted: the
    // elected arm and the elected semantic decl both follow it.
    let legacy_index = db.dynamic_field_index_for_field(owner, field_name, direct_only);
    let encoded_installed_name = (!installed_only
        && crate::installed_string_key_has_sentinel(field_name))
    .then(|| crate::encode_installed_string_key(field_name));
    let installed_field_name = encoded_installed_name.as_deref().unwrap_or(field_name);
    let installed_index = if installed_field_name == field_name {
        legacy_index
    } else {
        db.dynamic_field_index_for_field(owner, installed_field_name, direct_only)
    };
    let installed_bindings =
        installed_index.installed_bindings_for_slot(owner, installed_field_name);
    if !installed_only {
        let definitions = if direct_only {
            legacy_index.direct_definitions_of(owner, field_name)
        } else {
            legacy_index.field_definitions(owner, field_name)
        };
        for definition in definitions {
            if installed_bindings
                .iter()
                .any(|(_, binding)| !binding.fallback && binding.definition == *definition)
            {
                continue;
            }
            if source_min_position.is_some_and(|source_min_position| {
                !source_survives_table_generation_cutoff(
                    db,
                    definition.file_id,
                    definition.value.start(),
                    source_min_position,
                )
            }) {
                continue;
            }
            if !(dynamic_fields_global || definition.file_id == caller_file_id) {
                continue;
            }
            if !is_dynamic_field_realm_compatible(db, caller_mask, definition) {
                continue;
            }
            let syntax = db.get_vfs().field_definition_syntax(definition);
            if let Some(visibility) = dynamic_field_definition_visibility_at(
                db,
                caller_file_id,
                definition,
                syntax.enclosing_assign_range,
                access,
                access_function,
            ) {
                visible.push(VisibleDynamicFieldDefinition {
                    member_id: syntax.member_id,
                    visibility,
                    installed: None,
                });
            }
        }
    }
    for (site, binding) in installed_bindings {
        if binding.fallback && installed_only {
            continue;
        }
        if source_min_position.is_some_and(|source_min_position| {
            !source_survives_table_generation_cutoff(
                db,
                site.file_id,
                site.value.start(),
                source_min_position,
            )
        }) {
            continue;
        }
        if !(dynamic_fields_global || site.file_id == caller_file_id) {
            continue;
        }
        let call_site = InFiled::new(site.file_id, site.value);
        if !is_dynamic_field_realm_compatible(db, caller_mask, &call_site) {
            continue;
        }
        if db.get_emmyrc().gmod.enabled
            && matches!(caller_mask, GmodStateMask::CLIENT | GmodStateMask::SERVER)
            && (!caller_mask.is_compatible_with(effective_dynamic_field_state_mask(
                db,
                binding.signature_id.get_file_id(),
                Some(binding.signature_id.get_position()),
            )) || !is_dynamic_field_realm_compatible(db, caller_mask, &binding.definition))
        {
            continue;
        }
        if binding.definition.file_id == caller_file_id {
            access.needs(AccessNeed::Function);
        }
        if binding.definition.file_id == caller_file_id
            && access_function
                == db.get_member_index().enclosing_function_scope_range(
                    binding.definition.file_id,
                    binding.definition.value.start(),
                )
        {
            continue;
        }
        let visibility_definition = if binding.deferred {
            &binding.definition
        } else {
            &call_site
        };
        let visibility = dynamic_field_definition_visibility_at(
            db,
            caller_file_id,
            visibility_definition,
            None,
            access,
            access_function,
        );
        if let Some(mut visibility) = visibility {
            if visibility == DynamicFieldDefinitionVisibility::ShapeOnly
                && !binding.conditional
                && !binding.deferred
                && site.file_id == caller_file_id
                && access_function.is_some_and(|scope| site.value.end() <= scope.start())
                && prior_direct_chunk_installer(db, &call_site)
            {
                visibility = DynamicFieldDefinitionVisibility::Runtime;
            }
            let syntax = db.get_vfs().field_definition_syntax(&binding.definition);
            let installed_definition = VisibleDynamicFieldDefinition {
                member_id: syntax.member_id,
                visibility,
                installed: Some(InstalledFieldSource { site, binding }),
            };
            if let Some(existing) = visible.iter_mut().find(|definition| {
                !installed_definition.is_fallback()
                    && definition.installed.is_none()
                    && definition.member_id.is_some()
                    && definition.member_id == installed_definition.member_id
                    && definition.visibility == installed_definition.visibility
            }) {
                *existing = installed_definition;
            } else {
                visible.push(installed_definition);
            }
        }
    }
    visible
}

/// An unconditional direct chunk call which can precede creation of a later
/// closure. A jump to a label in the chunk could otherwise skip the call.
fn prior_direct_chunk_installer(db: &DbIndex, site: &InFiled<TextRange>) -> bool {
    use glua_parser::{LuaBlock, LuaCallExprStat, LuaChunk, LuaStat};

    let Some(tree) = db.get_vfs().get_syntax_tree(&site.file_id) else {
        return false;
    };
    let root = tree.get_red_root();
    let Some(call) = root
        .covering_element(site.value)
        .ancestors()
        .find_map(glua_parser::LuaCallExpr::cast)
        .filter(|call| call.get_range() == site.value)
    else {
        return false;
    };
    let Some(block) = call
        .get_parent::<LuaCallExprStat>()
        .and_then(|statement| statement.get_parent::<LuaBlock>())
        .filter(|block| block.get_parent::<LuaChunk>().is_some())
    else {
        return false;
    };
    !block
        .get_stats()
        .any(|stat| matches!(stat, LuaStat::LabelStat(_)))
}

#[cfg(test)]
#[test]
fn prior_chunk_installer_rejects_reachable_bypass() {
    use crate::VirtualWorkspace;

    let mut ws = VirtualWorkspace::new();
    let hook = "Install()";
    for (label, source, expected) in [
        ("direct", "Install()\nfunction Read() end", true),
        (
            "jump",
            "if choice then goto done end\nInstall()\n::done::\nfunction Read() end",
            false,
        ),
        (
            "conditional",
            "if choice then Install() end\nfunction Read() end",
            false,
        ),
        (
            "local",
            "local value = Install()\nfunction Read() end",
            false,
        ),
    ] {
        let file_id = ws.def_file(&format!("lua/{label}.lua"), source);
        let start = TextSize::new(source.find(hook).expect("exact call") as u32);
        let site = InFiled::new(
            file_id,
            TextRange::new(start, start + TextSize::new(hook.len() as u32)),
        );
        assert_eq!(
            prior_direct_chunk_installer(ws.analysis.compilation.get_db(), &site),
            expected,
            "{label}",
        );
    }
}

fn dynamic_field_definition_visibility_at(
    db: &DbIndex,
    caller_file_id: FileId,
    definition: &crate::InFiled<TextRange>,
    enclosing_assign_range: Option<TextRange>,
    access: &DynamicFieldAccess,
    access_function: Option<TextRange>,
) -> Option<DynamicFieldDefinitionVisibility> {
    let Some(access_position) = access.position else {
        return Some(DynamicFieldDefinitionVisibility::Runtime);
    };
    if definition.file_id != caller_file_id {
        return Some(DynamicFieldDefinitionVisibility::Runtime);
    }
    let enclosing_assign_range = enclosing_assign_range.filter(|range| *range != definition.value);
    let definition_function = db
        .get_member_index()
        .enclosing_function_scope_range(definition.file_id, definition.value.start());
    // Functions nest, so a writer in another function is before, after or
    // around all of the reading one alike.
    let function_decides = definition_function != access_function
        && enclosing_assign_range.is_none_or(|assign| {
            definition_function.is_some_and(|function| function.contains_range(assign))
                || access_function.is_some_and(|function| {
                    assign.contains_range(function)
                        || assign
                            .intersect(function)
                            .is_none_or(|shared| shared.is_empty())
                })
        });
    access.needs(if function_decides {
        AccessNeed::Function
    } else {
        AccessNeed::Position
    });
    if enclosing_assign_range.is_some_and(|range| range.contains(access_position)) {
        return None;
    }

    if definition_function != access_function
        && (definition_function.is_some() || access_function.is_some())
    {
        // A write in a function that encloses the reading one runs before the
        // inner function can be called, so it is at least as good evidence as
        // the cross-file write trusted unconditionally above.
        if let (Some(definition_function), Some(access_function)) =
            (definition_function, access_function)
            && definition_function.contains_range(access_function)
            && definition.value.start() <= access_position
        {
            return Some(DynamicFieldDefinitionVisibility::Runtime);
        }
        return Some(DynamicFieldDefinitionVisibility::ShapeOnly);
    }

    (definition.value.start() <= access_position)
        .then_some(DynamicFieldDefinitionVisibility::Runtime)
}

fn member_assignment_guaranteed_at(
    db: &DbIndex,
    caller_file_id: FileId,
    member_id: LuaMemberId,
    access_position: TextSize,
) -> bool {
    if db.get_member_index().get_member(&member_id).is_none() {
        return false;
    }
    let syntax_id = member_id.get_syntax_id();
    let Some(tree) = db
        .get_vfs()
        .syntax_tree_at_statement(&member_id.file_id, syntax_id.get_range())
    else {
        return false;
    };
    let root = tree.get_red_root();
    let Some(node) = syntax_id.to_node_from_root(&root) else {
        return false;
    };
    let mut child = node.clone();
    let mut first = true;
    for ancestor in node.ancestors() {
        if first {
            first = false;
            continue;
        }
        let kind: LuaSyntaxKind = ancestor.kind().into();
        if matches!(
            kind,
            LuaSyntaxKind::IfStat
                | LuaSyntaxKind::ElseIfClauseStat
                | LuaSyntaxKind::ElseClauseStat
                | LuaSyntaxKind::WhileStat
                | LuaSyntaxKind::RepeatStat
                | LuaSyntaxKind::ForStat
                | LuaSyntaxKind::ForRangeStat
        ) && !(member_id.file_id == caller_file_id
            && child.text_range().contains(access_position))
        {
            return false;
        }
        child = ancestor;
    }
    true
}

fn member_writer_guarantees_present_at(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    caller_file_id: FileId,
    member_id: LuaMemberId,
    access_position: TextSize,
    access_function: Option<TextRange>,
) -> bool {
    let Some(member) = db.get_member_index().get_member(&member_id) else {
        return false;
    };
    let definition = InFiled::new(member_id.file_id, member.get_range());
    if dynamic_field_definition_visibility_at(
        db,
        caller_file_id,
        &definition,
        None,
        &DynamicFieldAccess::new(Some(access_position)),
        access_function,
    ) != Some(DynamicFieldDefinitionVisibility::Runtime)
    {
        return false;
    }
    if !member_assignment_guaranteed_at(db, caller_file_id, member_id, access_position) {
        return false;
    }
    dynamic_field_member_type(db, cache, &member_id)
        .is_some_and(|typ| crate::db_index::is_informative_type(&typ) && !typ.is_nullable())
}

pub(crate) fn legacy_member_guarantees_present_for_owner(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    caller_file_id: FileId,
    owner: &LuaMemberOwner,
    key: &LuaMemberKey,
    access_position: TextSize,
    source_min_position: Option<&InFiled<TextSize>>,
    legacy_type: &LuaType,
) -> bool {
    if !crate::db_index::is_informative_type(legacy_type) || legacy_type.is_nullable() {
        return false;
    }
    let Some(item) = db.get_member_index().get_member_item(owner, key) else {
        return false;
    };
    let access_function = db
        .get_member_index()
        .enclosing_function_scope_range(caller_file_id, access_position);
    let visible_ids =
        item.visible_member_ids_with_realm_at_offset(db, &caller_file_id, access_position);
    visible_ids.into_iter().any(|member_id| {
        if source_min_position.is_some_and(|source_min_position| {
            !source_survives_table_generation_cutoff(
                db,
                member_id.file_id,
                member_id.get_position(),
                source_min_position,
            )
        }) {
            return false;
        }
        member_writer_guarantees_present_at(
            db,
            cache,
            caller_file_id,
            member_id,
            access_position,
            access_function,
        )
    })
}

pub(crate) fn legacy_field_guarantees_present_for_prefix(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    prefix_type: &LuaType,
    key: &LuaMemberKey,
    access_position: TextSize,
    inherited: bool,
    member_type: &LuaType,
) -> bool {
    if !crate::db_index::is_informative_type(member_type) || member_type.is_nullable() {
        return false;
    }
    let Some(field_name) = key.get_name() else {
        return false;
    };
    let caller_file_id = cache.get_file_id();
    let access_function = db
        .get_member_index()
        .enclosing_function_scope_range(caller_file_id, access_position);
    let access = DynamicFieldAccess::new(Some(access_position));
    let definitions = match prefix_type {
        LuaType::Ref(type_id) | LuaType::Def(type_id) if inherited => {
            dynamic_field_definitions_for_owner(
                db,
                caller_file_id,
                &crate::DynamicFieldOwner::Type(type_id.clone()),
                field_name,
                &access,
                None,
                true,
                false,
            )
        }
        _ => dynamic_field_definitions_of(
            db,
            caller_file_id,
            prefix_type,
            field_name,
            &access,
            false,
            false,
        ),
    };
    let mut saw_legacy = false;
    for definition in definitions {
        if definition.installed.is_some() {
            continue;
        }
        saw_legacy = true;
        if definition.visibility != DynamicFieldDefinitionVisibility::Runtime {
            continue;
        }
        let Some(member_id) = definition.member_id else {
            continue;
        };
        if member_writer_guarantees_present_at(
            db,
            cache,
            caller_file_id,
            member_id,
            access_position,
            access_function,
        ) {
            return true;
        }
    }
    !saw_legacy
}

fn effective_dynamic_field_state_mask(
    db: &DbIndex,
    file_id: FileId,
    position: Option<TextSize>,
) -> GmodStateMask {
    let infer_index = db.get_gmod_infer_index();
    let Some(position) = position else {
        return infer_index
            .get_realm_file_metadata(&file_id)
            .map_or(GmodStateMask::empty(), |metadata| {
                metadata.inferred_realm.state_mask()
            });
    };

    infer_index
        .get_member_annotation_realm_at_offset(&file_id, position)
        .map(crate::GmodRealm::state_mask)
        .unwrap_or_else(|| infer_index.get_state_mask_at_offset(&file_id, position))
}

fn is_dynamic_field_realm_compatible(
    db: &DbIndex,
    caller_mask: GmodStateMask,
    definition: &crate::InFiled<TextRange>,
) -> bool {
    if !db.get_emmyrc().gmod.enabled {
        return true;
    }

    caller_mask.is_compatible_with(effective_dynamic_field_state_mask(
        db,
        definition.file_id,
        Some(definition.value.start()),
    ))
}

pub(crate) fn member_key_as_type(key: &LuaMemberKey) -> Option<LuaType> {
    match key {
        LuaMemberKey::None => None,
        LuaMemberKey::Integer(i) => Some(LuaType::IntegerConst(*i)),
        LuaMemberKey::Name(name) => Some(LuaType::StringConst(name.clone())),
        LuaMemberKey::ExprType(typ) => Some(typ.as_ref().clone()),
    }
}

pub fn get_member_value_expr(db: &DbIndex, member_id: LuaMemberId) -> Option<LuaExpr> {
    let root = db
        .get_vfs()
        .syntax_tree_around(&member_id.file_id, member_id.get_syntax_id().get_range())?
        .get_red_root();
    let node = member_id.get_syntax_id().to_node_from_root(&root)?;

    if let Some(field) = LuaTableField::cast(node.clone()) {
        return field.get_value_expr();
    }

    if let Some(index_expr) = LuaIndexExpr::cast(node) {
        if let Some(assign_stat) = index_expr.get_parent::<LuaAssignStat>() {
            let (vars, value_exprs) = assign_stat.get_var_and_expr_list();
            let value_idx = vars
                .iter()
                .position(|var| var.get_syntax_id() == index_expr.get_syntax_id())?;
            return value_exprs.get(value_idx).cloned();
        }

        if let Some(func_stat) = index_expr.get_parent::<LuaFuncStat>() {
            return func_stat.get_closure().map(LuaExpr::ClosureExpr);
        }
    }

    None
}

pub(crate) fn member_key_matches_type(
    db: &DbIndex,
    access_key_type: &LuaType,
    member_key: &LuaMemberKey,
) -> bool {
    if let LuaMemberKey::ExprType(member_key_type) = member_key
        && member_key_type.is_unknown()
    {
        return unknown_index_key_matches_access(access_key_type);
    }

    if let LuaType::Union(union) = access_key_type
        && let Some(matched) = match_literal_union_member_key(union, member_key)
    {
        return matched;
    }

    let Some(member_key_type) = member_key_as_type(member_key) else {
        return false;
    };
    member_key_types_overlap(db, access_key_type, &member_key_type)
}

struct LiteralKeySet {
    names: FxHashSet<SmolStr>,
    integers: FxHashSet<i64>,
}

/// The literal keys of one union, prepared once it has been probed enough to
/// repay it.
struct LiteralUnionKeys {
    union: Arc<crate::LuaUnionType>,
    probes: std::cell::Cell<u8>,
    keys: std::cell::OnceCell<Option<LiteralKeySet>>,
}

thread_local! {
    static LAST_LITERAL_UNION: std::cell::RefCell<Option<std::rc::Rc<LiteralUnionKeys>>> =
        const { std::cell::RefCell::new(None) };
}

impl LiteralUnionKeys {
    const BUILD_SET_AFTER_PROBES: u8 = 8;

    /// The keys of `union`, shared with the thread's previous matcher when that
    /// one probed the same union: a key is matched against the members of one
    /// table after another.
    fn of(union: &Arc<crate::LuaUnionType>) -> std::rc::Rc<Self> {
        LAST_LITERAL_UNION.with(|last| {
            let mut last = last.borrow_mut();
            if let Some(keys) = last.as_ref()
                && Arc::ptr_eq(&keys.union, union)
            {
                return keys.clone();
            }
            let keys = std::rc::Rc::new(Self {
                union: union.clone(),
                probes: std::cell::Cell::new(0),
                keys: std::cell::OnceCell::new(),
            });
            *last = Some(keys.clone());
            keys
        })
    }

    fn probe(&self) -> Option<&LiteralKeySet> {
        if let Some(keys) = self.keys.get() {
            return keys.as_ref();
        }
        let probes = self.probes.get().saturating_add(1);
        self.probes.set(probes);
        if probes < Self::BUILD_SET_AFTER_PROBES {
            return None;
        }
        self.keys
            .get_or_init(|| build_literal_key_set(&self.union))
            .as_ref()
    }
}

/// An access key prepared once for matching against many member keys.
pub(crate) struct AccessKeyMatcher<'a> {
    access_key_type: &'a LuaType,
    literal_union: std::cell::OnceCell<std::rc::Rc<LiteralUnionKeys>>,
}

impl<'a> AccessKeyMatcher<'a> {
    const LITERAL_SET_THRESHOLD: usize = 12;

    pub(crate) fn new(access_key_type: &'a LuaType) -> Self {
        Self {
            access_key_type,
            literal_union: std::cell::OnceCell::new(),
        }
    }

    pub(crate) fn matches(&self, db: &DbIndex, member_key: &LuaMemberKey) -> bool {
        if let LuaMemberKey::ExprType(member_key_type) = member_key
            && member_key_type.is_unknown()
        {
            return unknown_index_key_matches_access(self.access_key_type);
        }

        if let LuaType::Union(union) = self.access_key_type {
            let set = if union.len() >= Self::LITERAL_SET_THRESHOLD {
                self.literal_union
                    .get_or_init(|| LiteralUnionKeys::of(union))
                    .probe()
            } else {
                None
            };

            if let Some(literal_keys) = set {
                match member_key {
                    LuaMemberKey::Name(name) => return literal_keys.names.contains(name.as_str()),
                    LuaMemberKey::Integer(value) => return literal_keys.integers.contains(value),
                    LuaMemberKey::ExprType(typ) => match &**typ {
                        LuaType::StringConst(name) | LuaType::DocStringConst(name) => {
                            return literal_keys.names.contains(name.as_str());
                        }
                        LuaType::IntegerConst(value) | LuaType::DocIntegerConst(value) => {
                            return literal_keys.integers.contains(value);
                        }
                        _ => {}
                    },
                    LuaMemberKey::None => return false,
                }
            } else if let Some(matched) = match_literal_union_member_key(union, member_key) {
                return matched;
            }
        }

        let Some(member_key_type) = member_key_as_type(member_key) else {
            return false;
        };
        member_key_types_overlap(db, self.access_key_type, &member_key_type)
    }
}

fn build_literal_key_set(union: &crate::LuaUnionType) -> Option<LiteralKeySet> {
    let mut names = FxHashSet::default();
    let mut integers = FxHashSet::default();
    for arm in union.types() {
        match arm {
            LuaType::StringConst(name) | LuaType::DocStringConst(name) => {
                names.insert((**name).clone());
            }
            LuaType::IntegerConst(value) | LuaType::DocIntegerConst(value) => {
                integers.insert(*value);
            }
            _ => return None,
        }
    }
    Some(LiteralKeySet { names, integers })
}

fn match_literal_union_member_key(
    union: &crate::LuaUnionType,
    member_key: &LuaMemberKey,
) -> Option<bool> {
    enum KeyRef<'a> {
        Name(&'a str),
        Integer(i64),
    }

    let key_ref = match member_key {
        LuaMemberKey::Name(name) => KeyRef::Name(name.as_str()),
        LuaMemberKey::Integer(value) => KeyRef::Integer(*value),
        LuaMemberKey::ExprType(typ) => match &**typ {
            LuaType::StringConst(name) | LuaType::DocStringConst(name) => {
                KeyRef::Name(name.as_str())
            }
            LuaType::IntegerConst(value) | LuaType::DocIntegerConst(value) => {
                KeyRef::Integer(*value)
            }
            _ => return None,
        },
        LuaMemberKey::None => {
            return union
                .types()
                .all(is_literal_member_key_type)
                .then_some(false);
        }
    };

    let mut matched = false;
    for arm in union.types() {
        match arm {
            LuaType::StringConst(name) | LuaType::DocStringConst(name) => {
                if let KeyRef::Name(target) = key_ref
                    && name.as_str() == target
                {
                    matched = true;
                }
            }
            LuaType::IntegerConst(value) | LuaType::DocIntegerConst(value) => {
                if let KeyRef::Integer(target) = key_ref
                    && *value == target
                {
                    matched = true;
                }
            }
            _ => return None,
        }
    }
    Some(matched)
}

fn is_literal_member_key_type(typ: &LuaType) -> bool {
    matches!(
        typ,
        LuaType::StringConst(_)
            | LuaType::DocStringConst(_)
            | LuaType::IntegerConst(_)
            | LuaType::DocIntegerConst(_)
    )
}

fn member_key_types_overlap(db: &DbIndex, access: &LuaType, member: &LuaType) -> bool {
    match (access, member) {
        (LuaType::Union(union), _) => union
            .types()
            .any(|arm| member_key_types_overlap(db, arm, member)),
        (_, LuaType::Union(union)) => union
            .types()
            .any(|arm| member_key_types_overlap(db, access, arm)),
        (LuaType::TypeGuard(inner), _) => member_key_types_overlap(db, inner, member),
        (_, LuaType::TypeGuard(inner)) => member_key_types_overlap(db, access, inner),
        _ => literal_member_key_match(access, member).unwrap_or_else(|| {
            check_type_compact(db, access, member).is_ok()
                || check_type_compact(db, member, access).is_ok()
        }),
    }
}

/// Whether an access typed `access_key_type` reaches a member keyed by
/// `member_key_type` when a literal decides it: a literal matches only its
/// equal, and a primitive access reaches every literal key of its kind.
fn literal_member_key_match(access_key_type: &LuaType, member_key_type: &LuaType) -> Option<bool> {
    match (access_key_type, member_key_type) {
        (LuaType::StringConst(left), LuaType::StringConst(right))
        | (LuaType::StringConst(left), LuaType::DocStringConst(right))
        | (LuaType::DocStringConst(left), LuaType::StringConst(right))
        | (LuaType::DocStringConst(left), LuaType::DocStringConst(right)) => Some(left == right),
        (LuaType::IntegerConst(left), LuaType::IntegerConst(right))
        | (LuaType::IntegerConst(left), LuaType::DocIntegerConst(right))
        | (LuaType::DocIntegerConst(left), LuaType::IntegerConst(right))
        | (LuaType::DocIntegerConst(left), LuaType::DocIntegerConst(right)) => Some(left == right),
        (LuaType::BooleanConst(left), LuaType::BooleanConst(right))
        | (LuaType::BooleanConst(left), LuaType::DocBooleanConst(right))
        | (LuaType::DocBooleanConst(left), LuaType::BooleanConst(right))
        | (LuaType::DocBooleanConst(left), LuaType::DocBooleanConst(right)) => Some(left == right),
        (LuaType::Any | LuaType::Unknown, LuaType::StringConst(_) | LuaType::IntegerConst(_))
        | (LuaType::Integer | LuaType::Number, LuaType::IntegerConst(_))
        | (LuaType::String, LuaType::StringConst(_)) => Some(true),
        _ => None,
    }
}

fn unknown_index_key_matches_access(access_key_type: &LuaType) -> bool {
    match access_key_type {
        LuaType::Any | LuaType::Unknown | LuaType::String | LuaType::Number | LuaType::Integer => {
            true
        }
        LuaType::TypeGuard(inner) => unknown_index_key_matches_access(inner),
        LuaType::Union(union) => union.types().any(unknown_index_key_matches_access),
        _ => false,
    }
}

pub fn find_member_origin_owner(
    db: &DbIndex,
    infer_config: &mut LuaInferCache,
    member_id: LuaMemberId,
) -> Option<LuaSemanticDeclId> {
    find_member_origin_owner_inner(db, infer_config, member_id, None)
}

pub fn find_member_origin_owner_at_offset(
    db: &DbIndex,
    infer_config: &mut LuaInferCache,
    member_id: LuaMemberId,
    caller_position: rowan::TextSize,
) -> Option<LuaSemanticDeclId> {
    find_member_origin_owner_inner(db, infer_config, member_id, Some(caller_position))
}

fn find_member_origin_owner_inner(
    db: &DbIndex,
    infer_config: &mut LuaInferCache,
    member_id: LuaMemberId,
    caller_position: Option<rowan::TextSize>,
) -> Option<LuaSemanticDeclId> {
    let mut visited_members = FxHashSet::default();

    let mut current_owner = resolve_member_owner(db, infer_config, &member_id, caller_position);
    let mut final_owner = current_owner.clone();

    while let Some(LuaSemanticDeclId::Member(current_member_id)) = &current_owner {
        if visited_members.contains(current_member_id) {
            break;
        }

        visited_members.insert(*current_member_id);

        match resolve_member_owner(db, infer_config, current_member_id, caller_position) {
            Some(next_owner) => {
                final_owner = Some(next_owner.clone());
                current_owner = Some(next_owner);
            }
            None => break,
        }
    }

    final_owner
}

fn resolve_member_owner(
    db: &DbIndex,
    infer_config: &mut LuaInferCache,
    member_id: &LuaMemberId,
    caller_position: Option<rowan::TextSize>,
) -> Option<LuaSemanticDeclId> {
    let root = db
        .get_vfs()
        .syntax_tree_around(&member_id.file_id, member_id.get_syntax_id().get_range())?
        .get_red_root();
    let current_node = member_id.get_syntax_id().to_node_from_root(&root)?;
    match member_id.get_syntax_id().get_kind() {
        LuaSyntaxKind::TableFieldAssign => {
            if LuaTableField::can_cast(current_node.kind().into()) {
                let table_field = LuaTableField::cast(current_node.clone())?;
                if let Some(owner_id) = resolve_table_field_through_type_inference(
                    db,
                    infer_config,
                    &table_field,
                    caller_position,
                ) {
                    return Some(owner_id);
                }
                let value_expr = table_field.get_value_expr()?;
                let value_node = value_expr.get_syntax_id().to_node_from_root(&root)?;
                infer_node_semantic_decl(db, infer_config, value_node, SemanticDeclLevel::default())
            } else {
                None
            }
        }
        LuaSyntaxKind::IndexExpr => {
            let assign_node = current_node.parent()?;
            let assign_stat = LuaAssignStat::cast(assign_node)?;
            let (vars, exprs) = assign_stat.get_var_and_expr_list();

            for (var, expr) in vars.iter().zip(exprs.iter()) {
                if var.syntax().text_range() == current_node.text_range() {
                    let expr_node = expr.get_syntax_id().to_node_from_root(&root)?;
                    return infer_node_semantic_decl(
                        db,
                        infer_config,
                        expr_node,
                        SemanticDeclLevel::default(),
                    );
                }
            }
            None
        }
        _ => None,
    }
}

fn resolve_table_field_through_type_inference(
    db: &DbIndex,
    infer_config: &mut LuaInferCache,
    table_field: &LuaTableField,
    caller_position: Option<rowan::TextSize>,
) -> Option<LuaSemanticDeclId> {
    let parent = table_field.syntax().parent()?;
    let table_expr = LuaTableExpr::cast(parent)?;
    let table_type = infer_table_should_be(db, infer_config, table_expr).ok()?;

    if !matches!(table_type, LuaType::Ref(_) | LuaType::Def(_)) {
        return None;
    }

    let field_key = table_field.get_field_key()?;
    let key = LuaMemberKey::from_index_key(db, infer_config, &field_key).ok()?;
    let caller_file_id = infer_config.get_file_id();
    let workspace_id = db.get_module_index().get_workspace_id(caller_file_id);
    let member_infos = match (workspace_id, caller_position) {
        (Some(workspace_id), Some(caller_position)) => {
            find_members_with_key_in_workspace_for_file_at_offset(
                db,
                &table_type,
                key,
                false,
                workspace_id,
                caller_file_id,
                caller_position,
            )?
        }
        (Some(workspace_id), None) => find_members_with_key_in_workspace_for_file(
            db,
            &table_type,
            key,
            false,
            workspace_id,
            caller_file_id,
        )?,
        (None, _) => find_members_with_key(db, &table_type, key, false)?,
    };

    member_infos
        .first()
        .cloned()
        .and_then(|m| m.property_owner_id)
}
