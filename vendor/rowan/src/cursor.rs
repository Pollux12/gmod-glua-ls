use std::{
    hash::{Hash, Hasher},
    rc::Rc,
    sync::Arc,
};

use crate::tree::{At, SyntaxTree, TreeData, ROOT};

/// A place in a tree. Clones share one count that only this thread touches.
#[derive(Clone)]
pub(crate) struct Cursor {
    tree: Rc<SyntaxTree>,
    at: At,
}

impl Cursor {
    pub(crate) fn root(tree: SyntaxTree) -> Self {
        Self { tree: Rc::new(tree), at: ROOT }
    }

    #[inline]
    pub(crate) fn tree(&self) -> &TreeData {
        &self.tree.0
    }

    #[inline]
    pub(crate) fn at(&self) -> At {
        self.at
    }

    /// The same tree's element at `at`.
    #[inline]
    pub(crate) fn to(&self, at: At) -> Self {
        Self { tree: Rc::clone(&self.tree), at }
    }
}

impl PartialEq for Cursor {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.at == other.at
            && (Rc::ptr_eq(&self.tree, &other.tree) || Arc::ptr_eq(&self.tree.0, &other.tree.0))
    }
}

impl Eq for Cursor {}

impl Hash for Cursor {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        Arc::as_ptr(&self.tree.0).hash(state);
        self.at.hash(state);
    }
}
