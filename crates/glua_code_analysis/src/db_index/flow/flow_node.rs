use glua_parser::{
    LuaAssignStat, LuaAstNode, LuaAstPtr, LuaCallExpr, LuaChunk, LuaClosureExpr, LuaDocTagCast,
    LuaExpr, LuaForStat, LuaFuncStat, LuaSyntaxKind, LuaSyntaxNode,
};
use rowan::{TextRange, TextSize};
use std::hash::{Hash, Hasher};

use crate::db_index::derivation::hash_local;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct FlowId(pub u32);

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum FlowAntecedent {
    Single(FlowId),
    /// Multiple predecessor nodes (stored externally by index)
    Multiple(u32),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct FlowNode {
    pub kind: FlowNodeKind,
    pub antecedent: Option<FlowAntecedent>,
}

const _: () = assert!(std::mem::size_of::<FlowNode>() == 24);

/// Compact 16-byte representation of [`FlowNode`] stored in [`crate::FlowTree`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct PackedFlowNode {
    start: u32,
    end: u32,
    antecedent: u32,
    syntax_kind: u16,
    tag: u8,
    _pad: u8,
}

const _: () = assert!(std::mem::size_of::<PackedFlowNode>() == 16);

/// What a flow node with one antecedent may do to a variable.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum FlowLink {
    /// Nothing.
    Pass,
    Declaration(TextSize),
    Assignment(AssignVarHint),
    Condition,
    Call,
    Function,
    Other,
}

impl PackedFlowNode {
    /// What the node may do and its antecedent, when it has exactly one.
    pub(crate) fn single_link(self) -> Option<(FlowLink, FlowId)> {
        if self.antecedent & Self::MULTI_FLAG != 0 {
            return None;
        }
        let link = match self.tag {
            Self::TAG_LOOP_LABEL | Self::TAG_FOR_I_STAT | Self::TAG_BREAK | Self::TAG_RETURN => {
                FlowLink::Pass
            }
            Self::TAG_DECL_POSITION => FlowLink::Declaration(TextSize::from(self.start)),
            Self::TAG_ASSIGN_NAME_ONLY => FlowLink::Assignment(AssignVarHint::NameOnly),
            Self::TAG_ASSIGN_INDEX_ONLY => FlowLink::Assignment(AssignVarHint::IndexOnly),
            Self::TAG_ASSIGN_MIXED => FlowLink::Assignment(AssignVarHint::Mixed),
            Self::TAG_TRUE_CONDITION | Self::TAG_FALSE_CONDITION => FlowLink::Condition,
            Self::TAG_CALL => FlowLink::Call,
            Self::TAG_IMPL_FUNC => FlowLink::Function,
            _ => FlowLink::Other,
        };
        Some((link, FlowId(self.antecedent)))
    }

    const NO_ANTECEDENT: u32 = u32::MAX;
    const MULTI_FLAG: u32 = 1 << 31;

    const TAG_START: u8 = 0;
    const TAG_UNREACHABLE: u8 = 1;
    const TAG_BRANCH_LABEL: u8 = 2;
    const TAG_LOOP_LABEL: u8 = 3;
    const TAG_NAMED_LABEL: u8 = 4;
    const TAG_DECL_POSITION: u8 = 5;
    const TAG_CLOSURE_ENTRY: u8 = 6;
    const TAG_ASSIGN_NAME_ONLY: u8 = 7;
    const TAG_ASSIGN_INDEX_ONLY: u8 = 8;
    const TAG_ASSIGN_MIXED: u8 = 9;
    const TAG_CALL: u8 = 10;
    const TAG_TRUE_CONDITION: u8 = 11;
    const TAG_FALSE_CONDITION: u8 = 12;
    const TAG_IMPL_FUNC: u8 = 13;
    const TAG_FOR_I_STAT: u8 = 14;
    const TAG_TAG_CAST: u8 = 15;
    const TAG_BREAK: u8 = 16;
    const TAG_RETURN: u8 = 17;

    pub(crate) fn pack(node: FlowNode) -> Self {
        let antecedent = match node.antecedent {
            None => Self::NO_ANTECEDENT,
            Some(FlowAntecedent::Single(id)) => {
                debug_assert!(id.0 < Self::MULTI_FLAG);
                id.0
            }
            Some(FlowAntecedent::Multiple(id)) => {
                debug_assert!(id < Self::MULTI_FLAG - 1);
                id | Self::MULTI_FLAG
            }
        };
        let (tag, syntax_kind, start, end) = match node.kind {
            FlowNodeKind::Start => (Self::TAG_START, 0, 0, 0),
            FlowNodeKind::Unreachable => (Self::TAG_UNREACHABLE, 0, 0, 0),
            FlowNodeKind::BranchLabel => (Self::TAG_BRANCH_LABEL, 0, 0, 0),
            FlowNodeKind::LoopLabel => (Self::TAG_LOOP_LABEL, 0, 0, 0),
            FlowNodeKind::NamedLabel => (Self::TAG_NAMED_LABEL, 0, 0, 0),
            FlowNodeKind::DeclPosition(pos) => (Self::TAG_DECL_POSITION, 0, u32::from(pos), 0),
            FlowNodeKind::ClosureEntry(pos) => (Self::TAG_CLOSURE_ENTRY, 0, u32::from(pos), 0),
            FlowNodeKind::Assignment(ptr, hint) => {
                let tag = match hint {
                    AssignVarHint::NameOnly => Self::TAG_ASSIGN_NAME_ONLY,
                    AssignVarHint::IndexOnly => Self::TAG_ASSIGN_INDEX_ONLY,
                    AssignVarHint::Mixed => Self::TAG_ASSIGN_MIXED,
                };
                let r = ptr.syntax_id.get_range();
                (
                    tag,
                    glua_parser::LuaKind::from(ptr.syntax_id.get_kind()).get_raw(),
                    r.start().into(),
                    r.end().into(),
                )
            }
            FlowNodeKind::Call(ptr) => {
                let r = ptr.syntax_id.get_range();
                (
                    Self::TAG_CALL,
                    glua_parser::LuaKind::from(ptr.syntax_id.get_kind()).get_raw(),
                    r.start().into(),
                    r.end().into(),
                )
            }
            FlowNodeKind::TrueCondition(ptr) => {
                let r = ptr.syntax_id.get_range();
                (
                    Self::TAG_TRUE_CONDITION,
                    glua_parser::LuaKind::from(ptr.syntax_id.get_kind()).get_raw(),
                    r.start().into(),
                    r.end().into(),
                )
            }
            FlowNodeKind::FalseCondition(ptr) => {
                let r = ptr.syntax_id.get_range();
                (
                    Self::TAG_FALSE_CONDITION,
                    glua_parser::LuaKind::from(ptr.syntax_id.get_kind()).get_raw(),
                    r.start().into(),
                    r.end().into(),
                )
            }
            FlowNodeKind::ImplFunc(ptr) => {
                let r = ptr.syntax_id.get_range();
                (
                    Self::TAG_IMPL_FUNC,
                    glua_parser::LuaKind::from(ptr.syntax_id.get_kind()).get_raw(),
                    r.start().into(),
                    r.end().into(),
                )
            }
            FlowNodeKind::ForIStat(ptr) => {
                let r = ptr.syntax_id.get_range();
                (
                    Self::TAG_FOR_I_STAT,
                    glua_parser::LuaKind::from(ptr.syntax_id.get_kind()).get_raw(),
                    r.start().into(),
                    r.end().into(),
                )
            }
            FlowNodeKind::TagCast(ptr) => {
                let r = ptr.syntax_id.get_range();
                (
                    Self::TAG_TAG_CAST,
                    glua_parser::LuaKind::from(ptr.syntax_id.get_kind()).get_raw(),
                    r.start().into(),
                    r.end().into(),
                )
            }
            FlowNodeKind::Break => (Self::TAG_BREAK, 0, 0, 0),
            FlowNodeKind::Return => (Self::TAG_RETURN, 0, 0, 0),
        };
        Self {
            start,
            end,
            antecedent,
            syntax_kind,
            tag,
            _pad: 0,
        }
    }

    pub(crate) fn unpack(self) -> FlowNode {
        let antecedent = if self.antecedent == Self::NO_ANTECEDENT {
            None
        } else if (self.antecedent & Self::MULTI_FLAG) != 0 {
            Some(FlowAntecedent::Multiple(
                self.antecedent & !Self::MULTI_FLAG,
            ))
        } else {
            Some(FlowAntecedent::Single(FlowId(self.antecedent)))
        };
        let sid = || {
            glua_parser::LuaSyntaxId::new(
                glua_parser::LuaKind::from_raw(self.syntax_kind),
                TextRange::new(TextSize::from(self.start), TextSize::from(self.end)),
            )
        };
        let kind = match self.tag {
            Self::TAG_START => FlowNodeKind::Start,
            Self::TAG_UNREACHABLE => FlowNodeKind::Unreachable,
            Self::TAG_BRANCH_LABEL => FlowNodeKind::BranchLabel,
            Self::TAG_LOOP_LABEL => FlowNodeKind::LoopLabel,
            Self::TAG_NAMED_LABEL => FlowNodeKind::NamedLabel,
            Self::TAG_DECL_POSITION => FlowNodeKind::DeclPosition(TextSize::from(self.start)),
            Self::TAG_CLOSURE_ENTRY => FlowNodeKind::ClosureEntry(TextSize::from(self.start)),
            Self::TAG_ASSIGN_NAME_ONLY => {
                FlowNodeKind::Assignment(LuaAstPtr::from_syntax_id(sid()), AssignVarHint::NameOnly)
            }
            Self::TAG_ASSIGN_INDEX_ONLY => {
                FlowNodeKind::Assignment(LuaAstPtr::from_syntax_id(sid()), AssignVarHint::IndexOnly)
            }
            Self::TAG_ASSIGN_MIXED => {
                FlowNodeKind::Assignment(LuaAstPtr::from_syntax_id(sid()), AssignVarHint::Mixed)
            }
            Self::TAG_CALL => FlowNodeKind::Call(LuaAstPtr::from_syntax_id(sid())),
            Self::TAG_TRUE_CONDITION => {
                FlowNodeKind::TrueCondition(LuaAstPtr::from_syntax_id(sid()))
            }
            Self::TAG_FALSE_CONDITION => {
                FlowNodeKind::FalseCondition(LuaAstPtr::from_syntax_id(sid()))
            }
            Self::TAG_IMPL_FUNC => FlowNodeKind::ImplFunc(LuaAstPtr::from_syntax_id(sid())),
            Self::TAG_FOR_I_STAT => FlowNodeKind::ForIStat(LuaAstPtr::from_syntax_id(sid())),
            Self::TAG_TAG_CAST => FlowNodeKind::TagCast(LuaAstPtr::from_syntax_id(sid())),
            Self::TAG_BREAK => FlowNodeKind::Break,
            Self::TAG_RETURN => FlowNodeKind::Return,
            _ => unreachable!("invalid PackedFlowNode tag"),
        };
        FlowNode { kind, antecedent }
    }
}

/// Lightweight hint about which kinds of LHS variables appear in an assignment.
/// Used to skip non-matching assignments in flow analysis without AST reconstruction.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AssignVarHint {
    /// Only simple name expressions (local variables / globals)
    NameOnly,
    /// Only index expressions (e.g. `self.x`, `a.b`)
    IndexOnly,
    /// Both name and index expressions appear on the LHS
    Mixed,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FlowNodeKind {
    Start,
    Unreachable,
    /// Label for branching (if/else, switch cases)
    BranchLabel,
    /// Label for loops (while, for, repeat)
    LoopLabel,
    /// Named label (goto target)
    NamedLabel,
    DeclPosition(TextSize),
    /// Entry to a deferred closure body. Its antecedent preserves persistent
    /// creation-time flow, while semantic narrowing ignores outer conditions.
    ClosureEntry(TextSize),
    Assignment(LuaAstPtr<LuaAssignStat>, AssignVarHint),
    /// Function call expression that may introduce flow-scoped side effects
    Call(LuaAstPtr<LuaCallExpr>),
    /// Conditional flow (type guards, existence checks)
    TrueCondition(LuaAstPtr<LuaExpr>),
    /// Conditional flow (type guards, existence checks)
    FalseCondition(LuaAstPtr<LuaExpr>),
    ImplFunc(LuaAstPtr<LuaFuncStat>),
    /// For loop initialization
    ForIStat(LuaAstPtr<LuaForStat>),
    TagCast(LuaAstPtr<LuaDocTagCast>),
    Break,
    Return,
}

/// Positions hash as positions of the tree's file, so a tree fingerprinted
/// with an edit mapped back compares equal when it only moved.
impl Hash for FlowNodeKind {
    fn hash<H: Hasher>(&self, state: &mut H) {
        std::mem::discriminant(self).hash(state);
        match self {
            FlowNodeKind::Start
            | FlowNodeKind::Unreachable
            | FlowNodeKind::BranchLabel
            | FlowNodeKind::LoopLabel
            | FlowNodeKind::NamedLabel
            | FlowNodeKind::Break
            | FlowNodeKind::Return => {}
            FlowNodeKind::DeclPosition(position) | FlowNodeKind::ClosureEntry(position) => {
                hash_local(position, state)
            }
            FlowNodeKind::Assignment(ptr, hint) => {
                hash_local(&ptr.syntax_id, state);
                hint.hash(state);
            }
            FlowNodeKind::Call(ptr) => hash_local(&ptr.syntax_id, state),
            FlowNodeKind::TrueCondition(ptr) | FlowNodeKind::FalseCondition(ptr) => {
                hash_local(&ptr.syntax_id, state)
            }
            FlowNodeKind::ImplFunc(ptr) => hash_local(&ptr.syntax_id, state),
            FlowNodeKind::ForIStat(ptr) => hash_local(&ptr.syntax_id, state),
            FlowNodeKind::TagCast(ptr) => hash_local(&ptr.syntax_id, state),
        }
    }
}

#[allow(unused)]
impl FlowNodeKind {
    pub fn is_branch_label(&self) -> bool {
        matches!(self, FlowNodeKind::BranchLabel)
    }

    pub fn is_loop_label(&self) -> bool {
        matches!(self, FlowNodeKind::LoopLabel)
    }

    pub fn is_named_label(&self) -> bool {
        matches!(self, FlowNodeKind::NamedLabel)
    }

    pub fn is_change_flow(&self) -> bool {
        matches!(self, FlowNodeKind::Break | FlowNodeKind::Return)
    }

    pub fn is_assignment(&self) -> bool {
        matches!(self, FlowNodeKind::Assignment(_, _))
    }

    pub fn is_conditional(&self) -> bool {
        matches!(
            self,
            FlowNodeKind::TrueCondition(_) | FlowNodeKind::FalseCondition(_)
        )
    }

    pub fn is_unreachable(&self) -> bool {
        matches!(self, FlowNodeKind::Unreachable)
    }
}

#[derive(Debug, Copy, Clone, Eq, PartialEq, Hash)]
pub struct LuaClosureId(TextRange);

impl LuaClosureId {
    pub fn from_closure(closure_expr: LuaClosureExpr) -> Self {
        Self(closure_expr.get_range())
    }

    pub fn from_chunk(chunk: LuaChunk) -> Self {
        Self(chunk.get_range())
    }

    pub fn from_node(node: &LuaSyntaxNode) -> Self {
        let flow_id = node.ancestors().find_map(|node| match node.kind().into() {
            LuaSyntaxKind::ClosureExpr => {
                LuaClosureExpr::cast(node).map(LuaClosureId::from_closure)
            }
            LuaSyntaxKind::Chunk => LuaChunk::cast(node).map(LuaClosureId::from_chunk),
            _ => None,
        });

        flow_id.unwrap_or_else(|| LuaClosureId(TextRange::default()))
    }

    pub fn get_position(&self) -> TextSize {
        self.0.start()
    }

    pub fn get_range(&self) -> TextRange {
        self.0
    }
}
