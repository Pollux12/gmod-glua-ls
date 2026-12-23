use std::sync::Arc;

use rowan::SyntaxTree;

use crate::{
    kind::{LuaSyntaxKind, LuaTokenKind},
    parser::MarkEvent,
    text::SourceRange,
};

use super::lua_node_builder::LuaNodeBuilder;

#[derive(Debug)]
pub struct LuaTreeBuilder {
    events: Vec<MarkEvent>,
    node_builder: LuaNodeBuilder,
}

impl LuaTreeBuilder {
    pub fn new(events: Vec<MarkEvent>) -> Self {
        let node_builder = LuaNodeBuilder::with_capacity(events.len());
        LuaTreeBuilder {
            events,
            node_builder,
        }
    }

    pub fn build(&mut self) {
        self.start_node(LuaSyntaxKind::Chunk);
        let mut parents: Vec<LuaSyntaxKind> = Vec::new();
        for i in 0..self.events.len() {
            match std::mem::replace(&mut self.events[i], MarkEvent::none()) {
                MarkEvent::NodeStart {
                    kind: LuaSyntaxKind::None,
                    ..
                }
                | MarkEvent::Trivia => {}
                MarkEvent::NodeStart { kind, parent } => {
                    parents.push(kind);
                    let mut parent_position = parent;
                    while parent_position > 0 {
                        match std::mem::replace(
                            &mut self.events[parent_position],
                            MarkEvent::none(),
                        ) {
                            MarkEvent::NodeStart { kind, parent } => {
                                parents.push(kind);
                                parent_position = parent;
                            }
                            _ => unreachable!(),
                        }
                    }

                    for kind in parents.drain(..).rev() {
                        self.start_node(kind);
                    }
                }
                MarkEvent::NodeEnd => {
                    self.finish_node();
                }
                MarkEvent::EatToken { kind, range } => {
                    self.token(kind, range);
                }
            }
        }

        self.finish_node();
    }

    fn token(&mut self, kind: LuaTokenKind, range: SourceRange) {
        self.node_builder.token(kind, range);
    }

    fn start_node(&mut self, kind: LuaSyntaxKind) {
        self.node_builder.start_node(kind);
    }

    fn finish_node(&mut self) {
        self.node_builder.finish_node();
    }

    pub fn finish(self, text: &Arc<String>) -> SyntaxTree {
        self.node_builder.finish(text)
    }
}
