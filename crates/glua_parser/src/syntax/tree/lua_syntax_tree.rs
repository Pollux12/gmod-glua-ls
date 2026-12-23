use std::sync::Arc;

use rowan::SyntaxTree;

use crate::{
    LuaSyntaxNode,
    parser_error::{LuaParseError, LuaParseErrorKind},
    syntax::{node::LuaChunk, traits::LuaAstNode},
};

#[derive(Debug, Clone)]
pub struct LuaSyntaxTree {
    tree: SyntaxTree,
    errors: Vec<LuaParseError>,
}

impl LuaSyntaxTree {
    pub fn new(tree: SyntaxTree, errors: Vec<LuaParseError>) -> Self {
        LuaSyntaxTree { tree, errors }
    }

    /// The text the tree was parsed from.
    pub fn text(&self) -> &Arc<String> {
        self.tree.text()
    }

    pub fn get_red_root(&self) -> LuaSyntaxNode {
        LuaSyntaxNode::new_root(self.tree.clone())
    }

    // get chunk node, only can cast to LuaChunk
    pub fn get_chunk_node(&self) -> LuaChunk {
        LuaChunk::cast(self.get_red_root()).unwrap()
    }

    pub fn get_errors(&self) -> &[LuaParseError] {
        &self.errors
    }

    pub fn has_syntax_errors(&self) -> bool {
        self.errors
            .iter()
            .any(|e| e.kind == LuaParseErrorKind::SyntaxError)
    }
}
