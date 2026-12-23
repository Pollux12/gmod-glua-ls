use std::sync::Arc;

use rowan::{SyntaxTree, TextSize, TreeBuilder};

use crate::{
    kind::{LuaSyntaxKind, LuaTokenKind},
    text::SourceRange,
};

#[derive(Debug, Clone, Copy)]
enum LuaNodeElement {
    Node {
        kind: LuaSyntaxKind,
        children_start: u32,
        children_len: u32,
    },
    Token {
        kind: LuaTokenKind,
        range: SourceRange,
    },
}
#[derive(Default, Debug)]
pub struct LuaNodeBuilder {
    parents: Vec<(LuaSyntaxKind, usize)>,
    children: Vec<usize>, /*index for elements*/
    child_pool: Vec<usize>,
    elements: Vec<LuaNodeElement>,
}

impl LuaNodeBuilder {
    pub fn with_capacity(event_count: usize) -> LuaNodeBuilder {
        LuaNodeBuilder {
            parents: Vec::with_capacity(32),
            children: Vec::with_capacity(64),
            child_pool: Vec::with_capacity(event_count),
            elements: Vec::with_capacity(event_count),
        }
    }

    #[inline]
    pub fn token(&mut self, kind: LuaTokenKind, range: SourceRange) {
        let len = self.elements.len();
        self.elements.push(LuaNodeElement::Token { kind, range });
        self.children.push(len);
    }

    #[inline]
    pub fn start_node(&mut self, kind: LuaSyntaxKind) {
        let len = self.children.len();
        self.parents.push((kind, len));
    }

    #[inline]
    pub fn finish_node(&mut self) {
        if self.parents.is_empty() || self.children.is_empty() {
            return;
        }

        let (parent_kind, mut first_start) = self.parents.pop().unwrap();
        let mut child_start = first_start;
        let mut child_end = self.children.len() - 1;
        let child_count = self.children.len();
        let node = match parent_kind {
            LuaSyntaxKind::Block | LuaSyntaxKind::Chunk => {
                while child_start > 0 {
                    if self.is_trivia(self.children[child_start - 1]) {
                        child_start -= 1;
                    } else {
                        break;
                    }
                }
                if child_start < first_start {
                    first_start = child_start;
                }

                let children_start = self.child_pool.len() as u32;
                self.child_pool.extend(self.children.drain(first_start..));
                let children_len = self.child_pool.len() as u32 - children_start;

                LuaNodeElement::Node {
                    kind: parent_kind,
                    children_start,
                    children_len,
                }
            }
            LuaSyntaxKind::Comment | LuaSyntaxKind::TypeMultiLineUnion => {
                while child_start < child_count {
                    if self.is_trivia_whitespace(self.children[child_start]) {
                        child_start += 1;
                    } else {
                        break;
                    }
                }
                while child_end > child_start {
                    if self.is_trivia_whitespace(self.children[child_end]) {
                        child_end -= 1;
                    } else {
                        break;
                    }
                }

                let children_start = self.child_pool.len() as u32;
                self.child_pool
                    .extend(self.children.drain(child_start..=child_end));
                let children_len = self.child_pool.len() as u32 - children_start;
                LuaNodeElement::Node {
                    kind: parent_kind,
                    children_start,
                    children_len,
                }
            }
            _ => {
                while child_start < child_count {
                    if self.is_trivia(self.children[child_start]) {
                        child_start += 1;
                    } else {
                        break;
                    }
                }
                while child_end > child_start {
                    if self.is_trivia(self.children[child_end]) {
                        child_end -= 1;
                    } else {
                        break;
                    }
                }

                let children_start = self.child_pool.len() as u32;
                self.child_pool
                    .extend(self.children.drain(child_start..=child_end));
                let children_len = self.child_pool.len() as u32 - children_start;
                LuaNodeElement::Node {
                    kind: parent_kind,
                    children_start,
                    children_len,
                }
            }
        };

        let pos = self.elements.len();
        self.elements.push(node);

        if child_end + 1 < child_count {
            self.children.insert(child_start, pos);
        } else {
            self.children.push(pos);
        }
    }

    fn is_trivia(&self, pos: usize) -> bool {
        self.elements.get(pos).is_some_and(|element| {
            matches!(
                element,
                LuaNodeElement::Token {
                    kind: LuaTokenKind::TkWhitespace
                        | LuaTokenKind::TkEndOfLine
                        | LuaTokenKind::TkDocContinue,
                    ..
                } | LuaNodeElement::Node {
                    kind: LuaSyntaxKind::Comment | LuaSyntaxKind::DocDescription,
                    ..
                }
            )
        })
    }

    pub fn is_trivia_whitespace(&self, pos: usize) -> bool {
        if let Some(element) = self.elements.get(pos) {
            matches!(
                element,
                LuaNodeElement::Token {
                    kind: LuaTokenKind::TkWhitespace | LuaTokenKind::TkEndOfLine,
                    ..
                }
            )
        } else {
            false
        }
    }

    /// Visits `root` and what is under it in preorder.
    fn walk(&self, root: usize, mut visit: impl FnMut(Visit)) {
        enum Step {
            Open(usize),
            Close,
        }

        let mut stack = vec![Step::Open(root)];
        while let Some(step) = stack.pop() {
            let Step::Open(index) = step else {
                visit(Visit::Close);
                continue;
            };
            match self.elements[index] {
                LuaNodeElement::Node {
                    kind,
                    children_start,
                    children_len,
                } => {
                    visit(Visit::Open(kind));
                    stack.push(Step::Close);
                    let start = children_start as usize;
                    let end = start + children_len as usize;
                    stack.extend(
                        self.child_pool[start..end]
                            .iter()
                            .rev()
                            .map(|&child| Step::Open(child)),
                    );
                }
                LuaNodeElement::Token { kind, range } => visit(Visit::Token(kind, range)),
            }
        }
    }

    /// The tree of what was built. It shares `text` when its tokens cover all
    /// of it in order, and holds their own text otherwise.
    pub fn finish(self, text: &Arc<String>) -> SyntaxTree {
        let node_count = self
            .elements
            .iter()
            .filter(|element| matches!(element, LuaNodeElement::Node { .. }))
            .count();
        let mut builder =
            TreeBuilder::with_capacity(node_count + 1, self.elements.len() - node_count);
        let Some(&root) = self.children.first() else {
            builder.start_node(LuaSyntaxKind::Chunk.into());
            builder.finish_node();
            return builder.finish(Arc::default());
        };

        let is_chunk_root = matches!(
            self.elements[root],
            LuaNodeElement::Node {
                kind: LuaSyntaxKind::Chunk,
                ..
            }
        );
        if !is_chunk_root {
            builder.start_node(LuaSyntaxKind::Chunk.into());
        }
        let mut covered = 0;
        let mut in_order = true;
        self.walk(root, |visit| match visit {
            Visit::Open(kind) => builder.start_node(kind.into()),
            Visit::Token(kind, range) => {
                in_order &= range.start_offset == covered;
                covered += range.length;
                builder.token(kind.into(), TextSize::from(range.length as u32));
            }
            Visit::Close => builder.finish_node(),
        });
        if !is_chunk_root {
            builder.finish_node();
        }

        if in_order && covered == text.len() {
            return builder.finish(Arc::clone(text));
        }
        let mut token_text = String::with_capacity(covered);
        self.walk(root, |visit| {
            if let Visit::Token(_, range) = visit {
                token_text.push_str(&text[range.start_offset..range.end_offset()]);
            }
        });
        builder.finish(Arc::new(token_text))
    }
}

/// One step of [`LuaNodeBuilder::walk`].
enum Visit {
    Open(LuaSyntaxKind),
    Token(LuaTokenKind, SourceRange),
    Close,
}
