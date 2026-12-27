//! Checking a file part by part, so that a fact that moves checks again only
//! the parts of the file that read it; see [`Parts`].

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use glua_parser::LuaAstNode;
use rowan::TextSize;
use rustc_hash::FxHashMap;

use super::shared_reads::SharedRead;
use crate::db_index::derivation::{self, Parts};
use crate::{LuaType, SemanticModel};

/// The least text a stretch of a file holds.
const LEAST_STRETCH: u32 = 512;

/// The part being checked, and what its checks keep for each other.
#[derive(Debug, Default)]
pub(super) struct CurrentPart {
    parts: Cell<Parts>,
    pub(super) open_class_index: RefCell<FxHashMap<LuaType, bool>>,
    shared_reads: RefCell<FxHashMap<SharedRead, Parts>>,
}

impl CurrentPart {
    pub(super) fn parts(&self) -> Parts {
        self.parts.get()
    }

    /// Has what follows checked, and charged with its reads, as `parts`: it
    /// answers as if nothing had been checked before it.
    pub(super) fn enter(&self, semantic_model: &SemanticModel, parts: Parts) {
        self.parts.set(parts);
        self.open_class_index.borrow_mut().clear();
        semantic_model.forget_local_memos();
        derivation::charge_parts(parts);
    }

    /// Records a read of the data every file's diagnostics share.
    pub(super) fn read_shared(&self, read: SharedRead) {
        *self.shared_reads.borrow_mut().entry(read).or_default() |= self.parts();
    }

    pub(super) fn take_shared_reads(&self) -> FxHashMap<SharedRead, Parts> {
        self.shared_reads.take()
    }
}

/// The nodes of a slice in source order that start in a stretch of text to
/// check. What a checker finds and reads for a node belongs to the stretch the
/// node starts in.
pub(super) struct NodesByPart<'a, T> {
    nodes: std::slice::Iter<'a, T>,
    semantic_model: &'a SemanticModel<'a>,
    length: u32,
    stretches: u32,
    checked: Parts,
    current: Rc<CurrentPart>,
    /// The checker walking the nodes, whichever stretch it is at.
    checker: Parts,
    stretch: Option<u32>,
    entered: bool,
}

impl<'a, T: LuaAstNode + Clone> NodesByPart<'a, T> {
    pub(super) fn new(
        nodes: &'a [T],
        semantic_model: &'a SemanticModel<'a>,
        checked: Parts,
        current: Rc<CurrentPart>,
    ) -> Self {
        let length = u32::from(semantic_model.get_root().get_range().end()).max(1);
        Self {
            nodes: nodes.iter(),
            semantic_model,
            length,
            stretches: (length / LEAST_STRETCH).clamp(1, Parts::STRETCHES),
            checked,
            checker: current.parts(),
            current,
            stretch: None,
            entered: false,
        }
    }

    /// Whether the last node is the first of its stretch: what a checker keeps
    /// from one node to the next starts over there.
    pub(super) fn entered_part(&self) -> bool {
        self.entered
    }

    fn stretch_at(&self, position: TextSize) -> u32 {
        let stretch =
            u64::from(u32::from(position)) * u64::from(self.stretches) / u64::from(self.length);
        (stretch as u32).min(self.stretches - 1)
    }
}

impl<T: LuaAstNode + Clone> Iterator for NodesByPart<'_, T> {
    type Item = T;

    fn next(&mut self) -> Option<T> {
        loop {
            let node = self.nodes.next()?;
            let stretch = self.stretch_at(node.get_position());
            let part = self.checker.at(stretch);
            if !self.checked.intersects(part) {
                continue;
            }
            self.entered = self.stretch != Some(stretch);
            if self.entered {
                self.stretch = Some(stretch);
                self.current.enter(self.semantic_model, part);
            }
            return Some(node.clone());
        }
    }
}

impl<T> Drop for NodesByPart<'_, T> {
    fn drop(&mut self) {
        if self.stretch.is_some() {
            self.current.enter(self.semantic_model, self.checker);
        }
    }
}
