use crate::db_index::derivation::hash_local;
use rowan::{TextRange, TextSize};
use std::hash::{Hash, Hasher};

use crate::FileId;

use super::LuaDeclId;

#[derive(Debug, Eq, PartialEq, Hash, Clone, Copy)]
pub enum LuaScopeKind {
    Normal,
    Repeat,
    LocalOrAssignStat,
    ForRange,
    FuncStat,
    // defined in function xxx:aaa() end
    MethodStat,
}

#[derive(Debug, Eq, PartialEq, Clone)]
pub struct LuaScope {
    parent: Option<LuaScopeId>,
    children: Vec<ScopeChild>,
    range: TextRange,
    kind: LuaScopeKind,
    id: LuaScopeId,
}

impl Hash for LuaScope {
    fn hash<H: Hasher>(&self, state: &mut H) {
        let Self {
            parent,
            children,
            range,
            kind,
            id,
        } = self;
        parent.hash(state);
        children.len().hash(state);
        for child in children {
            child.resolve(id.file_id).hash(state);
        }
        hash_local(range, state);
        kind.hash(state);
        id.hash(state);
    }
}

impl LuaScope {
    pub fn new(range: TextRange, kind: LuaScopeKind, id: LuaScopeId) -> Self {
        Self {
            parent: None,
            children: Vec::new(),
            range,
            kind,
            id,
        }
    }

    pub fn add_decl(&mut self, decl: LuaDeclId) {
        debug_assert_eq!(decl.file_id, self.id.file_id);
        self.children.push(ScopeChild::decl(decl));
    }

    pub fn add_child(&mut self, child: LuaScopeId) {
        debug_assert_eq!(child.file_id, self.id.file_id);
        self.children.push(ScopeChild::scope(child));
    }

    pub fn get_parent(&self) -> Option<LuaScopeId> {
        self.parent
    }

    pub(crate) fn set_parent(&mut self, parent: Option<LuaScopeId>) {
        self.parent = parent;
    }

    pub fn get_children(&self) -> impl ExactSizeIterator<Item = ScopeOrDeclId> {
        self.children
            .iter()
            .map(|child| child.resolve(self.id.file_id))
    }

    pub(super) fn children(&self) -> &[ScopeChild] {
        &self.children
    }

    pub(super) fn shrink_to_fit(&mut self) {
        self.children.shrink_to_fit();
    }

    pub fn get_range(&self) -> TextRange {
        self.range
    }

    pub fn get_kind(&self) -> LuaScopeKind {
        self.kind
    }

    pub fn get_position(&self) -> TextSize {
        self.range.start()
    }

    pub fn get_id(&self) -> LuaScopeId {
        self.id
    }
}

#[derive(Debug, Eq, PartialEq, Hash, Clone, Copy)]
pub struct LuaScopeId {
    pub file_id: FileId,
    pub id: u32,
}

/// A [`ScopeOrDeclId`] of the file it is stored for: a scope's index, marked by
/// the top bit, or a declaration's position.
#[derive(Debug, Eq, PartialEq, Clone, Copy)]
pub(super) struct ScopeChild(u32);

impl ScopeChild {
    const SCOPE: u32 = 1 << 31;

    pub(super) fn decl(decl_id: LuaDeclId) -> Self {
        let position = u32::from(decl_id.position);
        debug_assert!(position < Self::SCOPE);
        Self(position)
    }

    pub(super) fn scope(scope_id: LuaScopeId) -> Self {
        debug_assert!(scope_id.id < Self::SCOPE);
        Self(scope_id.id | Self::SCOPE)
    }

    pub(super) fn is_scope(self) -> bool {
        self.0 & Self::SCOPE != 0
    }

    pub(super) fn resolve(self, file_id: FileId) -> ScopeOrDeclId {
        if self.is_scope() {
            ScopeOrDeclId::Scope(LuaScopeId {
                file_id,
                id: self.0 & !Self::SCOPE,
            })
        } else {
            ScopeOrDeclId::Decl(LuaDeclId::new(file_id, TextSize::from(self.0)))
        }
    }
}

#[derive(Debug, Eq, PartialEq, Hash, Clone, Copy)]
pub enum ScopeOrDeclId {
    Scope(LuaScopeId),
    Decl(LuaDeclId),
}

impl From<LuaDeclId> for ScopeOrDeclId {
    fn from(decl_id: LuaDeclId) -> Self {
        Self::Decl(decl_id)
    }
}

impl From<LuaScopeId> for ScopeOrDeclId {
    fn from(scope_id: LuaScopeId) -> Self {
        Self::Scope(scope_id)
    }
}

impl From<&LuaDeclId> for ScopeOrDeclId {
    fn from(decl_id: &LuaDeclId) -> Self {
        Self::Decl(*decl_id)
    }
}

impl From<&LuaScopeId> for ScopeOrDeclId {
    fn from(scope_id: &LuaScopeId) -> Self {
        Self::Scope(*scope_id)
    }
}
