use std::{fmt, sync::Arc};

use crate::{TextRange, TextSize};

/// The kind of a node or token. A node's kind has [`SyntaxKind::NODE`] set, a
/// token's does not, and the rest of the value is below 512.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SyntaxKind(pub u16);

impl SyntaxKind {
    pub const NODE: u16 = 0x8000;
}

const KIND_BITS: u32 = 10;
const KIND_MASK: u32 = (1 << KIND_BITS) - 1;
const NODE_BIT: u32 = 1 << (KIND_BITS - 1);
const VALUE_MASK: u16 = (NODE_BIT - 1) as u16;
const MAX_UP: u32 = u32::MAX >> KIND_BITS;

/// The place of a node or token in [`TreeData::slots`].
pub(crate) type At = u32;

/// One entry of [`TreeData::slots`].
#[derive(Debug, Clone, Copy)]
struct Slot {
    /// Where a token starts in the text, or how many slots a node's subtree
    /// takes, its own included.
    word: u32,
    /// The packed kind in the low [`KIND_BITS`], and above it how many slots
    /// back the parent is; zero for the root and for [`TreeData::far_parents`].
    meta: u32,
}

const _: () = assert!(std::mem::size_of::<Slot>() == 8);

/// Nodes and tokens in preorder, one slot each, then a token's slot that
/// starts at the end of the text.
///
/// The text has no gaps between elements, so a node starts where the first
/// token at or after it does, an element ends where the first element after
/// its subtree starts, and starts never decrease along the array: finding the
/// token at an offset is one binary search.
pub(crate) struct TreeData {
    slots: Box<[Slot]>,
    /// The elements more than [`MAX_UP`] slots after their parent, with it.
    far_parents: Box<[(At, At)]>,
    text: Arc<String>,
}

pub(crate) const ROOT: At = 0;

impl TreeData {
    #[inline]
    fn slot(&self, at: At) -> Slot {
        self.slots[at as usize]
    }

    #[inline]
    pub(crate) fn is_node(&self, at: At) -> bool {
        self.slot(at).meta & NODE_BIT != 0
    }

    #[inline]
    pub(crate) fn kind(&self, at: At) -> SyntaxKind {
        let packed = self.slot(at).meta & KIND_MASK;
        let node = if packed & NODE_BIT != 0 { SyntaxKind::NODE } else { 0 };
        SyntaxKind(node | (packed as u16 & VALUE_MASK))
    }

    /// The first element after `at`'s subtree.
    #[inline]
    pub(crate) fn after(&self, at: At) -> At {
        let slot = self.slot(at);
        at + if slot.meta & NODE_BIT != 0 { slot.word } else { 1 }
    }

    #[inline]
    fn start(&self, mut at: At) -> u32 {
        loop {
            let slot = self.slot(at);
            if slot.meta & NODE_BIT == 0 {
                return slot.word;
            }
            at += 1;
        }
    }

    #[inline]
    fn end(&self, at: At) -> u32 {
        self.start(self.after(at))
    }

    #[inline]
    pub(crate) fn range(&self, at: At) -> TextRange {
        TextRange::new(self.start(at).into(), self.end(at).into())
    }

    #[inline]
    pub(crate) fn text(&self, at: At) -> &str {
        &self.text[self.start(at) as usize..self.end(at) as usize]
    }

    #[inline]
    pub(crate) fn parent(&self, at: At) -> Option<At> {
        match self.slot(at).meta >> KIND_BITS {
            0 if at == ROOT => None,
            0 => self.far_parent(at),
            up => Some(at - up),
        }
    }

    #[cold]
    fn far_parent(&self, at: At) -> Option<At> {
        let index = self.far_parents.binary_search_by_key(&at, |(child, _)| *child).ok()?;
        Some(self.far_parents[index].1)
    }

    /// The child of `node` whose subtree holds `inner`.
    fn child_holding(&self, node: At, mut inner: At) -> At {
        loop {
            match self.parent(inner) {
                Some(parent) if parent != node => inner = parent,
                _ => return inner,
            }
        }
    }

    pub(crate) fn first_child(&self, node: At) -> Option<At> {
        let child = node + 1;
        (child < self.after(node)).then_some(child)
    }

    pub(crate) fn last_child(&self, node: At) -> Option<At> {
        let last = self.after(node) - 1;
        (last > node).then(|| self.child_holding(node, last))
    }

    pub(crate) fn next_sibling(&self, at: At) -> Option<At> {
        let next = self.after(at);
        (next < self.after(self.parent(at)?)).then_some(next)
    }

    pub(crate) fn prev_sibling(&self, at: At) -> Option<At> {
        let parent = self.parent(at)?;
        (at > parent + 1).then(|| self.child_holding(parent, at - 1))
    }

    /// The token reached from `at` through first children; `None` when that
    /// ends at a node without children.
    pub(crate) fn first_token(&self, mut at: At) -> Option<At> {
        while self.is_node(at) {
            at = self.first_child(at)?;
        }
        Some(at)
    }

    /// The token reached from `at` through last children; `None` when that
    /// ends at a node without children.
    pub(crate) fn last_token(&self, at: At) -> Option<At> {
        let last = self.after(at) - 1;
        (!self.is_node(last)).then_some(last)
    }

    pub(crate) fn next_token(&self, token: At) -> Option<At> {
        let next = token + 1;
        (next < self.after(ROOT)).then(|| self.first_token(next)).flatten()
    }

    pub(crate) fn prev_token(&self, token: At) -> Option<At> {
        let mut at = token;
        loop {
            let parent = self.parent(at)?;
            if at > parent + 1 {
                return (!self.is_node(at - 1)).then_some(at - 1);
            }
            at = parent;
        }
    }

    /// The first element of `node`'s subtree that starts at or after `offset`,
    /// or the end of the subtree.
    #[inline]
    fn first_starting_at(&self, node: At, offset: u32) -> At {
        let mut base = node;
        let mut size = self.after(node) - node;
        while size > 1 {
            let half = size / 2;
            let mid = base + half;
            let cmp = self.start(mid) < offset;
            base = if cmp { mid } else { base };
            size -= half;
        }
        if size == 1 && self.start(base) < offset {
            base += 1;
        }
        base
    }

    /// The token of `node`'s subtree that holds the character at `offset`,
    /// which `node` holds.
    fn token_holding(&self, node: At, offset: u32) -> At {
        self.first_starting_at(node, offset + 1) - 1
    }

    /// The non-empty tokens of `node`'s subtree that `offset` touches: the one
    /// before it and the one after it, or twice the one it is inside.
    pub(crate) fn tokens_at(&self, node: At, offset: TextSize) -> Option<(At, At)> {
        let range = self.range(node);
        assert!(range.contains_inclusive(offset), "Bad offset: range {range:?} offset {offset:?}");
        if range.is_empty() {
            return None;
        }
        let at = u32::from(offset);
        let right = (offset < range.end()).then(|| self.token_holding(node, at));
        let left = match right {
            Some(right) if offset == range.start() || self.start(right) < at => right,
            _ => self.token_holding(node, at - 1),
        };
        Some((left, right.unwrap_or(left)))
    }

    /// The child of `node` that contains `range`. An empty range between two
    /// children goes to the last child that ends there, or to the first child
    /// at the start of `node`.
    pub(crate) fn child_at_range(&self, node: At, range: TextRange) -> Option<At> {
        let own = self.range(node);
        let first = self.first_child(node)?;
        if !own.contains_range(range) {
            return None;
        }
        let start = u32::from(range.start());
        if !range.is_empty() {
            let child = self.child_holding(node, self.token_holding(node, start));
            return self.range(child).contains_range(range).then_some(child);
        }
        let mut child = if range.start() == own.start() {
            first
        } else {
            self.child_holding(node, self.token_holding(node, start - 1))
        };
        let end = self.after(node);
        loop {
            let next = self.after(child);
            if next == end || self.end(next) != start {
                return Some(child);
            }
            child = next;
        }
    }

    /// The outermost node of `node`'s subtree, `node` included, that covers
    /// exactly `range` and whose kind `matches` accepts.
    #[inline]
    pub(crate) fn matches_node_slot(
        &self,
        at: At,
        range: TextRange,
        matches: impl FnOnce(SyntaxKind) -> bool,
    ) -> bool {
        let Some(&slot) = self.slots.get(at as usize) else {
            return false;
        };
        if slot.meta & NODE_BIT == 0 {
            return false;
        }
        self.range(at) == range && matches(self.kind(at))
    }

    pub(crate) fn node_at_range(
        &self,
        node: At,
        range: TextRange,
        matches: impl Fn(SyntaxKind) -> bool,
    ) -> Option<At> {
        if range.is_empty() {
            let mut at = node;
            while self.is_node(at) {
                if self.range(at) == range && matches(self.kind(at)) {
                    return Some(at);
                }
                at = self.child_at_range(at, range)?;
            }
            return None;
        }
        let (start, end) = (u32::from(range.start()), u32::from(range.end()));
        let last = self.after(node);
        let mut at = self.first_starting_at(node, start);
        while at < last && self.start(at) == start {
            let at_end = self.end(at);
            if at_end == start {
                at = self.after(at);
                continue;
            }
            if at_end < end || !self.is_node(at) {
                return None;
            }
            if at_end == end && matches(self.kind(at)) {
                return Some(at);
            }
            at += 1;
        }
        None
    }

    /// The innermost element of `node`'s subtree that contains `range`.
    pub(crate) fn covering(&self, node: At, range: TextRange) -> At {
        assert!(
            self.range(node).contains_range(range),
            "Bad range: node range {:?}, range {range:?}",
            self.range(node),
        );
        let mut at = node;
        if !range.is_empty() {
            at = self.token_holding(node, range.start().into());
            while !self.range(at).contains_range(range) {
                at = self.parent(at).unwrap_or(node);
            }
            return at;
        }
        while self.is_node(at) {
            match self.child_at_range(at, range) {
                Some(child) => at = child,
                None => break,
            }
        }
        at
    }
}

/// An immutable syntax tree and the text it was built from.
#[derive(Clone)]
pub struct SyntaxTree(pub(crate) Arc<TreeData>);

impl SyntaxTree {
    /// The text the tree covers, which concatenates its tokens.
    pub fn text(&self) -> &Arc<String> {
        &self.0.text
    }
}

impl fmt::Debug for SyntaxTree {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SyntaxTree").field("slots", &self.0.slots.len()).finish_non_exhaustive()
    }
}

/// Builds a [`SyntaxTree`] from its nodes and tokens in preorder.
#[derive(Debug, Default)]
pub struct TreeBuilder {
    slots: Vec<Slot>,
    far_parents: Vec<(At, At)>,
    open: Vec<At>,
    text_len: u32,
}

impl TreeBuilder {
    /// A builder with room for `nodes` nodes and `tokens` tokens.
    pub fn with_capacity(nodes: usize, tokens: usize) -> Self {
        Self { slots: Vec::with_capacity(nodes + tokens + 1), ..Self::default() }
    }

    fn push(&mut self, kind: SyntaxKind, word: u32) -> At {
        let value = kind.0 & !SyntaxKind::NODE;
        assert!(value <= VALUE_MASK, "kind {kind:?} does not fit a slot");
        let node = if kind.0 & SyntaxKind::NODE != 0 { NODE_BIT } else { 0 };
        let at = u32::try_from(self.slots.len()).expect("a tree's slots are counted in 32 bits");
        let up = match self.open.last() {
            None => {
                assert!(at == ROOT, "a tree has one root");
                0
            }
            Some(&parent) if at - parent > MAX_UP => {
                self.far_parents.push((at, parent));
                0
            }
            Some(&parent) => at - parent,
        };
        let meta = up << KIND_BITS | node | u32::from(value);
        self.slots.push(Slot { word, meta });
        at
    }

    pub fn start_node(&mut self, kind: SyntaxKind) {
        assert!(kind.0 & SyntaxKind::NODE != 0, "{kind:?} is not the kind of a node");
        let at = self.push(kind, 0);
        self.open.push(at);
    }

    /// Adds a token over the next `len` bytes of the text.
    pub fn token(&mut self, kind: SyntaxKind, len: TextSize) {
        assert!(kind.0 & SyntaxKind::NODE == 0, "{kind:?} is not the kind of a token");
        self.push(kind, self.text_len);
        self.text_len += u32::from(len);
    }

    pub fn finish_node(&mut self) {
        let at = self.open.pop().expect("a node is open");
        self.slots[at as usize].word = self.slots.len() as u32 - at;
    }

    /// The finished tree over `text`, which concatenates its tokens.
    pub fn finish(mut self, text: Arc<String>) -> SyntaxTree {
        assert!(self.open.is_empty() && !self.slots.is_empty(), "the root is finished");
        assert_eq!(self.text_len as usize, text.len(), "the tokens cover the text");
        self.slots.push(Slot { word: self.text_len, meta: 0 });
        SyntaxTree(Arc::new(TreeData {
            slots: self.slots.into_boxed_slice(),
            far_parents: self.far_parents.into_boxed_slice(),
            text,
        }))
    }
}
