//! Lossless syntax trees stored as one flat array.
//!
//! [`SyntaxTree`] holds a whole file's tree and is `Send + Sync`.
//! [`SyntaxNode`] and [`SyntaxToken`] are handles into it for one thread:
//! stepping from one to another reads the array and allocates nothing.
#![forbid(unsafe_code, unconditional_recursion, future_incompatible)]

mod api;
mod cursor;
mod tree;
mod utility_types;

pub use text_size::{TextLen, TextRange, TextSize};

pub use crate::{
    api::{
        Language, Preorder, PreorderWithTokens, SyntaxElement, SyntaxElementChildren, SyntaxNode,
        SyntaxNodeChildren, SyntaxToken,
    },
    tree::{SyntaxKind, SyntaxTree, TreeBuilder},
    utility_types::{Direction, NodeOrToken, TokenAtOffset, WalkEvent},
};
