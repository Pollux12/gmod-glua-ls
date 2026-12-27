use std::{fmt, iter, marker::PhantomData};

use crate::{
    cursor::Cursor,
    tree::{At, SyntaxTree, TreeData, ROOT},
    Direction, NodeOrToken, SyntaxKind, TextRange, TextSize, TokenAtOffset, WalkEvent,
};

pub trait Language: Sized + Copy + fmt::Debug + Eq + Ord + std::hash::Hash {
    type Kind: Sized + Copy + fmt::Debug + Eq + Ord + std::hash::Hash;

    fn kind_from_raw(raw: SyntaxKind) -> Self::Kind;
    fn kind_to_raw(kind: Self::Kind) -> SyntaxKind;
}

/// A node of a [`SyntaxTree`]. Two handles are equal when they name the same
/// node of the same tree.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct SyntaxNode<L: Language> {
    cursor: Cursor,
    _p: PhantomData<L>,
}

/// A token of a [`SyntaxTree`], equal as [`SyntaxNode`]s are.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct SyntaxToken<L: Language> {
    cursor: Cursor,
    _p: PhantomData<L>,
}

pub type SyntaxElement<L> = NodeOrToken<SyntaxNode<L>, SyntaxToken<L>>;

/// The element of `cursor`'s tree at `at`.
#[inline]
fn element<L: Language>(cursor: &Cursor, at: At) -> SyntaxElement<L> {
    if cursor.tree().is_node(at) {
        NodeOrToken::Node(SyntaxNode::new(cursor.to(at)))
    } else {
        NodeOrToken::Token(SyntaxToken::new(cursor.to(at)))
    }
}

impl<L: Language> fmt::Debug for SyntaxNode<L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if f.alternate() {
            let mut level = 0;
            for event in self.preorder_with_tokens() {
                match event {
                    WalkEvent::Enter(element) => {
                        for _ in 0..level {
                            write!(f, "  ")?;
                        }
                        match element {
                            NodeOrToken::Node(node) => writeln!(f, "{:?}", node)?,
                            NodeOrToken::Token(token) => writeln!(f, "{:?}", token)?,
                        }
                        level += 1;
                    }
                    WalkEvent::Leave(_) => level -= 1,
                }
            }
            assert_eq!(level, 0);
            Ok(())
        } else {
            write!(f, "{:?}@{:?}", self.kind(), self.text_range())
        }
    }
}

impl<L: Language> fmt::Display for SyntaxNode<L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self.text(), f)
    }
}

impl<L: Language> fmt::Debug for SyntaxToken<L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}@{:?}", self.kind(), self.text_range())?;
        if self.text().len() < 25 {
            return write!(f, " {:?}", self.text());
        }
        let text = self.text();
        for idx in 21..25 {
            if text.is_char_boundary(idx) {
                let text = format!("{} ...", &text[..idx]);
                return write!(f, " {:?}", text);
            }
        }
        unreachable!()
    }
}

impl<L: Language> fmt::Display for SyntaxToken<L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self.text(), f)
    }
}

impl<L: Language> From<SyntaxNode<L>> for SyntaxElement<L> {
    fn from(node: SyntaxNode<L>) -> SyntaxElement<L> {
        NodeOrToken::Node(node)
    }
}

impl<L: Language> From<SyntaxToken<L>> for SyntaxElement<L> {
    fn from(token: SyntaxToken<L>) -> SyntaxElement<L> {
        NodeOrToken::Token(token)
    }
}

impl<L: Language> SyntaxNode<L> {
    #[inline]
    fn new(cursor: Cursor) -> Self {
        Self { cursor, _p: PhantomData }
    }

    /// The root of `tree`.
    pub fn new_root(tree: SyntaxTree) -> Self {
        Self::new(Cursor::root(tree))
    }

    #[inline]
    fn tree(&self) -> &TreeData {
        self.cursor.tree()
    }

    #[inline]
    fn at(&self) -> At {
        self.cursor.at()
    }

    #[inline]
    fn node(&self, at: At) -> Self {
        Self::new(self.cursor.to(at))
    }

    #[inline]
    fn element(&self, at: At) -> SyntaxElement<L> {
        element(&self.cursor, at)
    }

    fn token(&self, at: At) -> SyntaxToken<L> {
        SyntaxToken::new(self.cursor.to(at))
    }

    #[inline]
    pub fn raw_slot(&self) -> u32 {
        self.at()
    }

    #[inline]
    pub fn kind(&self) -> L::Kind {
        L::kind_from_raw(self.tree().kind(self.at()))
    }

    #[inline]
    pub fn text_range(&self) -> TextRange {
        self.tree().range(self.at())
    }

    #[inline]
    pub fn text(&self) -> &str {
        self.tree().text(self.at())
    }

    #[inline]
    pub fn parent(&self) -> Option<Self> {
        self.tree().parent(self.at()).map(|at| self.node(at))
    }

    #[inline]
    pub fn root(&self) -> Self {
        self.node(ROOT)
    }

    #[inline]
    pub fn find_child_matching(&self, mut matcher: impl FnMut(L::Kind) -> bool) -> Option<Self> {
        let tree = self.tree();
        let mut next = self.at() + 1;
        let end = tree.after(self.at());
        while next < end {
            let at = next;
            next = tree.after(at);
            if tree.is_node(at) && matcher(L::kind_from_raw(tree.kind(at))) {
                return Some(self.node(at));
            }
        }
        None
    }

    #[inline]
    pub fn find_token_matching(
        &self,
        mut matcher: impl FnMut(L::Kind) -> bool,
    ) -> Option<SyntaxToken<L>> {
        let tree = self.tree();
        let mut next = self.at() + 1;
        let end = tree.after(self.at());
        while next < end {
            let at = next;
            next = tree.after(at);
            if !tree.is_node(at) && matcher(L::kind_from_raw(tree.kind(at))) {
                return Some(self.token(at));
            }
        }
        None
    }

    #[inline]
    pub fn find_child_element_matching(
        &self,
        mut matcher: impl FnMut(bool, L::Kind) -> std::ops::ControlFlow<bool>,
    ) -> Option<NodeOrToken<Self, SyntaxToken<L>>> {
        let tree = self.tree();
        let mut next = self.at() + 1;
        let end = tree.after(self.at());
        while next < end {
            let at = next;
            next = tree.after(at);
            let is_node = tree.is_node(at);
            match matcher(is_node, L::kind_from_raw(tree.kind(at))) {
                std::ops::ControlFlow::Continue(()) => {}
                std::ops::ControlFlow::Break(true) => {
                    return Some(if is_node {
                        NodeOrToken::Node(self.node(at))
                    } else {
                        NodeOrToken::Token(self.token(at))
                    });
                }
                std::ops::ControlFlow::Break(false) => return None,
            }
        }
        None
    }

    #[inline]
    pub fn find_ancestor_matching(&self, mut matcher: impl FnMut(L::Kind) -> bool) -> Option<Self> {
        let tree = self.tree();
        let mut at = self.at();
        loop {
            if matcher(L::kind_from_raw(tree.kind(at))) {
                return Some(self.node(at));
            }
            at = tree.parent(at)?;
        }
    }

    /// This node, its parent, and so on up to the root.
    pub fn ancestors(&self) -> impl Iterator<Item = Self> {
        iter::successors(Some(self.clone()), Self::parent)
    }

    #[inline]
    pub fn children(&self) -> SyntaxNodeChildren<L> {
        SyntaxNodeChildren(self.children_with_tokens())
    }

    #[inline]
    pub fn children_with_tokens(&self) -> SyntaxElementChildren<L> {
        SyntaxElementChildren {
            next: self.at() + 1,
            end: self.tree().after(self.at()),
            cursor: self.cursor.clone(),
            _p: PhantomData,
        }
    }

    pub fn first_child(&self) -> Option<Self> {
        self.children().next()
    }

    pub fn last_child(&self) -> Option<Self> {
        let last = self.last_child_or_token()?;
        iter::successors(Some(last), SyntaxElement::prev_sibling_or_token)
            .find_map(NodeOrToken::into_node)
    }

    pub fn first_child_or_token(&self) -> Option<SyntaxElement<L>> {
        self.tree().first_child(self.at()).map(|at| self.element(at))
    }

    pub fn last_child_or_token(&self) -> Option<SyntaxElement<L>> {
        self.tree().last_child(self.at()).map(|at| self.element(at))
    }

    pub fn next_sibling(&self) -> Option<Self> {
        let tree = self.tree();
        iter::successors(tree.next_sibling(self.at()), |at| tree.next_sibling(*at))
            .find(|at| tree.is_node(*at))
            .map(|at| self.node(at))
    }

    pub fn prev_sibling(&self) -> Option<Self> {
        let tree = self.tree();
        iter::successors(tree.prev_sibling(self.at()), |at| tree.prev_sibling(*at))
            .find(|at| tree.is_node(*at))
            .map(|at| self.node(at))
    }

    pub fn next_sibling_or_token(&self) -> Option<SyntaxElement<L>> {
        self.tree().next_sibling(self.at()).map(|at| self.element(at))
    }

    pub fn prev_sibling_or_token(&self) -> Option<SyntaxElement<L>> {
        self.tree().prev_sibling(self.at()).map(|at| self.element(at))
    }

    /// Return the leftmost token in the subtree of this node.
    pub fn first_token(&self) -> Option<SyntaxToken<L>> {
        self.tree().first_token(self.at()).map(|at| self.token(at))
    }

    /// Return the rightmost token in the subtree of this node.
    pub fn last_token(&self) -> Option<SyntaxToken<L>> {
        self.tree().last_token(self.at()).map(|at| self.token(at))
    }

    /// This node and its siblings from it on, in `direction`.
    pub fn siblings(&self, direction: Direction) -> impl Iterator<Item = Self> {
        iter::successors(Some(self.clone()), move |node| match direction {
            Direction::Next => node.next_sibling(),
            Direction::Prev => node.prev_sibling(),
        })
    }

    /// This node and its siblings from it on, in `direction`.
    pub fn siblings_with_tokens(
        &self,
        direction: Direction,
    ) -> impl Iterator<Item = SyntaxElement<L>> {
        siblings_with_tokens(self.clone().into(), direction)
    }

    /// The nodes of this subtree, this node included, in preorder.
    pub fn descendants(&self) -> impl Iterator<Item = Self> {
        self.descendants_matching(|_| true)
    }

    /// The nodes of this subtree whose kind `matcher` accepts, this node
    /// included, in preorder.
    pub fn descendants_matching(
        &self,
        matcher: impl Fn(L::Kind) -> bool,
    ) -> impl Iterator<Item = Self> {
        Places::under(self).filter_map(move |cursor, at| {
            let tree = cursor.tree();
            (tree.is_node(at) && matcher(L::kind_from_raw(tree.kind(at))))
                .then(|| Self::new(cursor.to(at)))
        })
    }

    /// The nodes and tokens of this subtree, this node included, in preorder.
    pub fn descendants_with_tokens(&self) -> impl Iterator<Item = SyntaxElement<L>> {
        Places::under(self).filter_map(|cursor, at| Some(element(cursor, at)))
    }

    /// Traverse the subtree rooted at the current node (including the current
    /// node) in preorder, excluding tokens.
    pub fn preorder(&self) -> Preorder<L> {
        Preorder(Walk::new(self, false))
    }

    /// Traverse the subtree rooted at the current node (including the current
    /// node) in preorder, including tokens.
    pub fn preorder_with_tokens(&self) -> PreorderWithTokens<L> {
        PreorderWithTokens(Walk::new(self, true))
    }

    /// Find a token in the subtree corresponding to this node, which covers the offset.
    /// There is none at an offset outside the node's range.
    pub fn token_at_offset(&self, offset: TextSize) -> TokenAtOffset<SyntaxToken<L>> {
        match self.tree().tokens_at(self.at(), offset) {
            None => TokenAtOffset::None,
            Some((left, right)) if left == right => TokenAtOffset::Single(self.token(left)),
            Some((left, right)) => TokenAtOffset::Between(self.token(left), self.token(right)),
        }
    }

    /// Return the deepest node or token in the current subtree that fully
    /// contains the range. If the range is empty and is contained in two leaf
    /// nodes, either one can be returned. Precondition: range must be contained
    /// within the current node
    pub fn covering_element(&self, range: TextRange) -> SyntaxElement<L> {
        self.element(self.tree().covering(self.at(), range))
    }

    /// The child that contains `range`.
    pub fn child_or_token_at_range(&self, range: TextRange) -> Option<SyntaxElement<L>> {
        self.tree().child_at_range(self.at(), range).map(|at| self.element(at))
    }

    /// O(1) lookup when `slot` names the matching node in this tree, falling
    /// back to [`Self::node_at_range`] otherwise.
    #[inline]
    pub fn node_at_slot_hint(
        &self,
        slot: u32,
        range: TextRange,
        matcher: impl Fn(L::Kind) -> bool,
    ) -> Option<Self> {
        if self
            .tree()
            .matches_node_slot(slot, range, |kind| matcher(L::kind_from_raw(kind)))
        {
            return Some(self.node(slot));
        }
        self.node_at_range(range, matcher)
    }

    /// The outermost node of this subtree, this node included, that covers
    /// exactly `range` and whose kind `matcher` accepts.
    #[inline]
    pub fn node_at_range(
        &self,
        range: TextRange,
        matcher: impl Fn(L::Kind) -> bool,
    ) -> Option<Self> {
        self.tree()
            .node_at_range(self.at(), range, |kind| matcher(L::kind_from_raw(kind)))
            .map(|at| self.node(at))
    }
}

impl<L: Language> SyntaxToken<L> {
    #[inline]
    fn new(cursor: Cursor) -> Self {
        Self { cursor, _p: PhantomData }
    }

    #[inline]
    fn tree(&self) -> &TreeData {
        self.cursor.tree()
    }

    #[inline]
    fn at(&self) -> At {
        self.cursor.at()
    }

    #[inline]
    pub fn raw_slot(&self) -> u32 {
        self.at()
    }

    #[inline]
    pub fn kind(&self) -> L::Kind {
        L::kind_from_raw(self.tree().kind(self.at()))
    }

    #[inline]
    pub fn text_range(&self) -> TextRange {
        self.tree().range(self.at())
    }

    #[inline]
    pub fn text(&self) -> &str {
        self.tree().text(self.at())
    }

    #[inline]
    pub fn parent(&self) -> Option<SyntaxNode<L>> {
        self.tree().parent(self.at()).map(|at| SyntaxNode::new(self.cursor.to(at)))
    }

    /// Iterator over all the ancestors of this token excluding itself.
    pub fn parent_ancestors(&self) -> impl Iterator<Item = SyntaxNode<L>> {
        iter::successors(self.parent(), SyntaxNode::parent)
    }

    pub fn next_sibling_or_token(&self) -> Option<SyntaxElement<L>> {
        self.tree().next_sibling(self.at()).map(|at| element(&self.cursor, at))
    }

    pub fn prev_sibling_or_token(&self) -> Option<SyntaxElement<L>> {
        self.tree().prev_sibling(self.at()).map(|at| element(&self.cursor, at))
    }

    /// This token and its siblings from it on, in `direction`.
    pub fn siblings_with_tokens(
        &self,
        direction: Direction,
    ) -> impl Iterator<Item = SyntaxElement<L>> {
        siblings_with_tokens(self.clone().into(), direction)
    }

    /// Next token in the tree (i.e, not necessary a sibling).
    pub fn next_token(&self) -> Option<Self> {
        self.tree().next_token(self.at()).map(|at| Self::new(self.cursor.to(at)))
    }

    /// Previous token in the tree (i.e, not necessary a sibling).
    pub fn prev_token(&self) -> Option<Self> {
        self.tree().prev_token(self.at()).map(|at| Self::new(self.cursor.to(at)))
    }
}

impl<L: Language> SyntaxElement<L> {
    pub fn text_range(&self) -> TextRange {
        match self {
            NodeOrToken::Node(it) => it.text_range(),
            NodeOrToken::Token(it) => it.text_range(),
        }
    }

    pub fn kind(&self) -> L::Kind {
        match self {
            NodeOrToken::Node(it) => it.kind(),
            NodeOrToken::Token(it) => it.kind(),
        }
    }

    pub fn parent(&self) -> Option<SyntaxNode<L>> {
        match self {
            NodeOrToken::Node(it) => it.parent(),
            NodeOrToken::Token(it) => it.parent(),
        }
    }

    pub fn ancestors(&self) -> impl Iterator<Item = SyntaxNode<L>> {
        let first = match self {
            NodeOrToken::Node(it) => Some(it.clone()),
            NodeOrToken::Token(it) => it.parent(),
        };
        iter::successors(first, SyntaxNode::parent)
    }

    pub fn next_sibling_or_token(&self) -> Option<SyntaxElement<L>> {
        match self {
            NodeOrToken::Node(it) => it.next_sibling_or_token(),
            NodeOrToken::Token(it) => it.next_sibling_or_token(),
        }
    }

    pub fn prev_sibling_or_token(&self) -> Option<SyntaxElement<L>> {
        match self {
            NodeOrToken::Node(it) => it.prev_sibling_or_token(),
            NodeOrToken::Token(it) => it.prev_sibling_or_token(),
        }
    }
}

fn siblings_with_tokens<L: Language>(
    from: SyntaxElement<L>,
    direction: Direction,
) -> impl Iterator<Item = SyntaxElement<L>> {
    iter::successors(Some(from), move |element| match direction {
        Direction::Next => element.next_sibling_or_token(),
        Direction::Prev => element.prev_sibling_or_token(),
    })
}

/// The places of a subtree in preorder.
struct Places {
    cursor: Cursor,
    next: At,
    end: At,
}

impl Places {
    fn under<L: Language>(node: &SyntaxNode<L>) -> Self {
        Self {
            next: node.at(),
            end: node.tree().after(node.at()),
            cursor: node.cursor.clone(),
        }
    }

    /// Maps the places with `map`, which gets a cursor into their tree, and
    /// skips those it returns `None` for.
    fn filter_map<T>(
        mut self,
        map: impl Fn(&Cursor, At) -> Option<T>,
    ) -> impl Iterator<Item = T> {
        iter::from_fn(move || {
            while self.next < self.end {
                let at = self.next;
                self.next = at + 1;
                if let Some(mapped) = map(&self.cursor, at) {
                    return Some(mapped);
                }
            }
            None
        })
    }
}

#[derive(Clone)]
pub struct SyntaxElementChildren<L: Language> {
    cursor: Cursor,
    next: At,
    end: At,
    _p: PhantomData<L>,
}

impl<L: Language> fmt::Debug for SyntaxElementChildren<L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.clone()).finish()
    }
}

impl<L: Language> Iterator for SyntaxElementChildren<L> {
    type Item = SyntaxElement<L>;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        if self.next >= self.end {
            return None;
        }
        let at = self.next;
        self.next = self.cursor.tree().after(at);
        Some(element(&self.cursor, at))
    }
}

#[derive(Clone, Debug)]
pub struct SyntaxNodeChildren<L: Language>(SyntaxElementChildren<L>);

impl<L: Language> Iterator for SyntaxNodeChildren<L> {
    type Item = SyntaxNode<L>;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        let SyntaxElementChildren { cursor, next, end, .. } = &mut self.0;
        while *next < *end {
            let at = *next;
            *next = cursor.tree().after(at);
            if cursor.tree().is_node(at) {
                return Some(SyntaxNode::new(cursor.to(at)));
            }
        }
        None
    }
}

/// Enters and leaves the elements of a subtree.
struct Walk<L: Language> {
    cursor: Cursor,
    next: Option<WalkEvent<At>>,
    with_tokens: bool,
    skip_subtree: bool,
    _p: PhantomData<L>,
}

impl<L: Language> Walk<L> {
    fn new(start: &SyntaxNode<L>, with_tokens: bool) -> Self {
        Self {
            next: Some(WalkEvent::Enter(start.at())),
            cursor: start.cursor.clone(),
            with_tokens,
            skip_subtree: false,
            _p: PhantomData,
        }
    }

    /// `at` or the first of the siblings after it the walk visits.
    fn visited(&self, mut at: At, end: At) -> Option<At> {
        let tree = self.cursor.tree();
        while at < end && !self.with_tokens && !tree.is_node(at) {
            at = tree.after(at);
        }
        (at < end).then_some(at)
    }

    fn first_child(&self, at: At) -> Option<At> {
        let tree = self.cursor.tree();
        if !tree.is_node(at) {
            return None;
        }
        self.visited(at + 1, tree.after(at))
    }

    fn step(&mut self) -> Option<WalkEvent<At>> {
        if std::mem::take(&mut self.skip_subtree) {
            if let Some(WalkEvent::Enter(first_child)) = self.next {
                self.next = self.cursor.tree().parent(first_child).map(WalkEvent::Leave);
            }
        }
        let event = self.next.take()?;
        self.next = match event {
            WalkEvent::Enter(at) => Some(match self.first_child(at) {
                Some(child) => WalkEvent::Enter(child),
                None => WalkEvent::Leave(at),
            }),
            WalkEvent::Leave(at) if at == self.cursor.at() => None,
            WalkEvent::Leave(at) => {
                let tree = self.cursor.tree();
                tree.parent(at).map(|parent| {
                    match self.visited(tree.after(at), tree.after(parent)) {
                        Some(sibling) => WalkEvent::Enter(sibling),
                        None => WalkEvent::Leave(parent),
                    }
                })
            }
        };
        Some(event)
    }
}

pub struct Preorder<L: Language>(Walk<L>);

impl<L: Language> Preorder<L> {
    /// Leaves the node just entered without visiting what is under it.
    pub fn skip_subtree(&mut self) {
        self.0.skip_subtree = true;
    }
}

impl<L: Language> Iterator for Preorder<L> {
    type Item = WalkEvent<SyntaxNode<L>>;

    fn next(&mut self) -> Option<Self::Item> {
        let event = self.0.step()?;
        Some(event.map(|at| SyntaxNode::new(self.0.cursor.to(at))))
    }
}

pub struct PreorderWithTokens<L: Language>(Walk<L>);

impl<L: Language> PreorderWithTokens<L> {
    /// Leaves the node just entered without visiting what is under it.
    pub fn skip_subtree(&mut self) {
        self.0.skip_subtree = true;
    }
}

impl<L: Language> Iterator for PreorderWithTokens<L> {
    type Item = WalkEvent<SyntaxElement<L>>;

    fn next(&mut self) -> Option<Self::Item> {
        let event = self.0.step()?;
        Some(event.map(|at| element(&self.0.cursor, at)))
    }
}
