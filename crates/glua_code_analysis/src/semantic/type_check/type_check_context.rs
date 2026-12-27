use rustc_hash::FxHashMap;

use crate::{
    DbIndex, Emmyrc, FileId, InferFailReason, LuaMemberId, LuaMemberIndexItem, LuaSignatureId,
    LuaType, LuaTypeFact,
};

use super::{check_general_type_compact, type_check_guard::TypeCheckGuard};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypeCheckCheckLevel {
    Normal,
    GenericConditional,
}

type ComparedFunctions = Vec<(LuaSignatureId, LuaSignatureId)>;
type IntersectionMemberCheck = (LuaType, LuaType, TypeCheckGuard, ComparedFunctions);

#[derive(Debug, Clone)]
pub struct TypeCheckContext<'db> {
    pub detail: bool,
    pub db: &'db DbIndex,
    /// The config the check reads its strictness from: the checked file's, or
    /// else the shared one.
    pub emmyrc: &'db Emmyrc,
    /// The file the check is for, when known.
    pub file_id: Option<FileId>,
    pub level: TypeCheckCheckLevel,
    member_facts: FxHashMap<LuaMemberId, LuaTypeFact>,
    table_intersection_members: FxHashMap<IntersectionMemberCheck, bool>,
    /// The functions under comparison: ones that return each other match if
    /// nothing else tells them apart.
    pub(super) comparing: ComparedFunctions,
}

impl<'db> TypeCheckContext<'db> {
    pub fn new(db: &'db DbIndex, detail: bool, level: TypeCheckCheckLevel) -> Self {
        Self {
            detail,
            db,
            emmyrc: db.get_emmyrc(),
            file_id: None,
            level,
            member_facts: FxHashMap::default(),
            table_intersection_members: FxHashMap::default(),
            comparing: Vec::new(),
        }
    }

    /// Checks with the config of `file_id`.
    pub fn in_file(mut self, file_id: FileId) -> Self {
        self.emmyrc = self.db.get_file_emmyrc(file_id);
        self.file_id = Some(file_id);
        self
    }

    pub fn with_member_facts(mut self, member_facts: FxHashMap<LuaMemberId, LuaTypeFact>) -> Self {
        self.member_facts = member_facts;
        self
    }

    pub(super) fn table_intersection_member_matches(
        &mut self,
        expected: &LuaType,
        member: &LuaType,
        guard: TypeCheckGuard,
    ) -> bool {
        // Aliases can lead back to the same intersection, and different arms
        // can share the same alias subtree. Reuse completed checks at this exact
        // depth so an exhausted recursion limit cannot poison a shallower arm,
        // and only while the same functions are taken to match.
        let key = (
            expected.clone(),
            member.clone(),
            guard,
            self.comparing.clone(),
        );
        if let Some(&matches) = self.table_intersection_members.get(&key) {
            return matches;
        }

        let matches = check_general_type_compact(self, expected, member, guard).is_ok();
        self.table_intersection_members.insert(key, matches);
        matches
    }

    pub fn member_type(&self, member_id: LuaMemberId) -> Option<LuaType> {
        self.member_facts
            .get(&member_id)
            .cloned()
            .or_else(|| self.db.get_type_index().get_type_fact(&member_id.into()))
            .map(|fact| fact.typ().clone())
    }

    pub fn resolve_member_item_type(
        &self,
        member_item: &LuaMemberIndexItem,
    ) -> Result<LuaType, InferFailReason> {
        if let LuaMemberIndexItem::One(member_id) = member_item
            && let Some(fact) = self.member_facts.get(member_id)
        {
            return Ok(fact.typ().clone());
        }

        member_item.resolve_type(self.db)
    }
}
