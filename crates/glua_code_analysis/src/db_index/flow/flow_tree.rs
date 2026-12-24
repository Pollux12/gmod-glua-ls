use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use std::cell::Cell;
use std::hash::{Hash, Hasher};

use glua_parser::{LuaAstNode, LuaAstPtr, LuaExpr, LuaKind, LuaSyntaxId};
use internment::ArcIntern;
use rowan::TextRange;
use smol_str::SmolStr;

use super::flow_node::FlowLink;
use crate::db_index::derivation::{self, Fingerprint, Local};
use crate::{FlowId, FlowNode, FlowNodeKind, LuaDeclId, LuaDefinitionId, SiteList};

/// Order-independent hash of a set's elements.
fn unordered_fingerprint<T: Hash>(items: impl IntoIterator<Item = T>) -> Fingerprint {
    items
        .into_iter()
        .map(|item| derivation::fingerprint_of(&item))
        .fold(0, u64::wrapping_add)
}

/// Compact sorted slice of interned names. Empty sets hold zero heap memory
/// (16 bytes inline vs 48 bytes + table allocation for `FxHashSet`).
#[derive(Debug, Clone, Default)]
pub struct CompactNameSet(Box<[ArcIntern<SmolStr>]>);

impl CompactNameSet {
    pub fn from_vec(mut items: Vec<ArcIntern<SmolStr>>) -> Self {
        if items.is_empty() {
            return Self(Box::new([]));
        }
        items.sort_unstable_by(|a, b| a.as_str().cmp(b.as_str()));
        items.dedup();
        Self(items.into_boxed_slice())
    }

    pub fn contains(&self, name: &ArcIntern<SmolStr>) -> bool {
        if self.0.len() <= 8 {
            self.0.iter().any(|item| item == name)
        } else {
            self.0
                .binary_search_by(|item| item.as_str().cmp(name.as_str()))
                .is_ok()
        }
    }

    pub fn contains_str(&self, name: &str) -> bool {
        if self.0.len() <= 8 {
            self.0.iter().any(|item| item.as_str() == name)
        } else {
            self.0
                .binary_search_by(|item| item.as_str().cmp(name))
                .is_ok()
        }
    }

    pub fn iter(&self) -> std::slice::Iter<'_, ArcIntern<SmolStr>> {
        self.0.iter()
    }
}

/// Names hash by their text, in sorted order: an interned name hashes its
/// pointer, which a name freed and interned again does not keep.
impl Hash for CompactNameSet {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.len().hash(state);
        for name in &self.0 {
            name.as_str().hash(state);
        }
    }
}

impl FromIterator<ArcIntern<SmolStr>> for CompactNameSet {
    fn from_iter<T: IntoIterator<Item = ArcIntern<SmolStr>>>(items: T) -> Self {
        Self::from_vec(items.into_iter().collect())
    }
}

/// The variables and paths some flow nodes can narrow.
///
/// Soundness: every set here is a SUPERSET of what could actually narrow a
/// reference. `referenced_names` / `referenced_index_paths` collect every name
/// and access path appearing in an assignment target, `---@cast`, or condition
/// expression (and special-call effect sites).
#[derive(Debug, Clone, Default)]
pub struct NarrowedPlaces {
    /// Names (bare identifiers) appearing in any assignment target, cast, or
    /// condition expression. Covers `VarRef`/`SelfRef`/`GlobalName` references.
    pub referenced_names: CompactNameSet,
    /// Access paths (e.g. `self.foo`, `tbl.a.b`) appearing in any assignment
    /// target, cast, or condition expression. Covers `IndexRef` references.
    pub referenced_index_paths: CompactNameSet,
    /// When true, a narrowing site referenced a name/index we could not reduce
    /// to a stable key (e.g. computed index). Disables name/index skipping
    /// respectively to stay sound.
    pub has_opaque_name_target: bool,
    pub has_opaque_index_target: bool,
}

/// Summary of which variables/paths can possibly be narrowed by the backward
/// flow walk through a file or a branch. Used to skip the (expensive) walk
/// entirely for variable references that provably reach no narrowing site —
/// measured at ~95% of top-level narrow queries on real GMod codebases. If a
/// reference's name/path is in none of these sets — and there are no
/// "unknown"/opaque narrowing sources — the walk cannot change its type, so we
/// return the declared type directly.
#[derive(Debug, Clone, Default)]
pub struct FileNarrowingCapability {
    pub places: NarrowedPlaces,
    /// Names a call statement passes as an argument, which a callee that
    /// asserts it narrows once the call returns. Separate from
    /// `places` so a call passing a name never widens what a
    /// condition is taken to narrow.
    pub call_argument_names: CompactNameSet,
    /// Access paths a call statement passes as an argument.
    pub call_argument_paths: CompactNameSet,
}

/// Names hash by their text: an interned name hashes its pointer, which a name
/// freed and interned again does not keep.
impl Hash for NarrowedPlaces {
    fn hash<H: Hasher>(&self, state: &mut H) {
        unordered_fingerprint(self.referenced_names.iter().map(|name| name.as_str())).hash(state);
        unordered_fingerprint(self.referenced_index_paths.iter().map(|path| path.as_str()))
            .hash(state);
        self.has_opaque_name_target.hash(state);
        self.has_opaque_index_target.hash(state);
    }
}

/// Names hash by their text, as in [`NarrowedPlaces`].
impl Hash for FileNarrowingCapability {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.places.hash(state);
        unordered_fingerprint(self.call_argument_names.iter().map(|name| name.as_str()))
            .hash(state);
        unordered_fingerprint(self.call_argument_paths.iter().map(|path| path.as_str()))
            .hash(state);
    }
}

impl NarrowedPlaces {
    pub fn from_parts(
        referenced_names: CompactNameSet,
        referenced_index_paths: CompactNameSet,
        has_opaque_name_target: bool,
        has_opaque_index_target: bool,
    ) -> Self {
        Self {
            referenced_names,
            referenced_index_paths,
            has_opaque_name_target,
            has_opaque_index_target,
        }
    }

    /// Whether a bare-name reference (`VarRef`/`SelfRef`/`GlobalName`) named
    /// `name` could be narrowed somewhere in the file.
    pub fn name_can_be_narrowed(&self, name: &ArcIntern<SmolStr>) -> bool {
        self.has_opaque_name_target || self.referenced_names.contains(name)
    }

    /// Borrowed `&str` counterpart of [`Self::name_can_be_narrowed`].
    pub fn name_str_can_be_narrowed(&self, name: &str) -> bool {
        self.has_opaque_name_target || self.referenced_names.contains_str(name)
    }

    /// Whether an index reference with access `path` could be narrowed.
    pub fn index_path_can_be_narrowed(&self, path: &ArcIntern<SmolStr>) -> bool {
        self.has_opaque_index_target || self.referenced_index_paths.contains(path)
    }

    /// Whether an access path that `path` goes through is referenced.
    pub fn references_prefix_of(&self, path: &str) -> bool {
        self.referenced_index_paths.iter().any(|prefix| {
            path.strip_prefix(prefix.as_str())
                .is_some_and(|rest| rest.starts_with('.'))
        })
    }
}

impl FileNarrowingCapability {
    /// Whether a call statement passes the bare name `name`, so a callee that
    /// asserts it could narrow it.
    pub fn name_is_passed_to_call(&self, name: &str) -> bool {
        self.call_argument_names.contains_str(name)
    }

    /// Whether a call statement passes the access path `path`.
    pub fn path_is_passed_to_call(&self, path: &ArcIntern<SmolStr>) -> bool {
        self.call_argument_paths.contains(path)
    }
}

/// Metadata for BranchLabel nodes that enables the merge-skip optimisation.
///
/// When the backward flow walk hits a BranchLabel, it normally merges the types
/// from every antecedent branch.  For variables NOT modified in any branch (and
/// all branches are alive), the merge is guaranteed to produce the same type as
/// the node before the branch (`common_predecessor`).  The walk can skip
/// directly to that predecessor, turning an O(branches × depth) merge into O(1).
#[derive(Debug, Clone, Hash)]
pub struct BranchLabelInfo {
    /// FlowId of the node immediately before the if/elseif/else split.
    pub common_predecessor: FlowId,
    /// `true` when any `Assignment(_, NameOnly|Mixed)` node was created inside
    /// the branches — meaning a local/global name may have been reassigned.
    pub has_name_assigns: bool,
    /// `true` when any `Assignment(_, IndexOnly|Mixed)` node was created inside
    /// the branches — meaning a field/index may have been reassigned.
    pub has_index_assigns: bool,
    /// `true` when any `ImplFunc` or `TagCast` node was created inside
    /// the branches — these can modify the type of a named or indexed variable.
    pub has_casts_or_implfunc: bool,
    /// `true` when any `TrueCondition` or `FalseCondition` node was created
    /// inside the branch *blocks* (not the outer if's condition).  Assert-like
    /// patterns create inner conditions that can narrow variables beyond what
    /// the outer condition/merge would cancel out.
    pub has_inner_conditions: bool,
    /// Branch-local names and index paths that can change/narrow a variable.
    /// This lets the flow walk skip branch merges for variables unrelated to
    /// assignments and inner conditions in the branch.
    pub narrowing_capability: FileNarrowingCapability,
    /// The part of `narrowing_capability`'s places the branches write rather than only
    /// test: a variable outside it keeps the value it had at
    /// `common_predecessor` on every branch, narrowed at most.
    pub written_places: NarrowedPlaces,
    /// The names whose fields the branches can change: those written, or tested
    /// by a condition that tests an equality, the split's own included.
    pub field_root_names: CompactNameSet,
    /// The access paths the condition of the split itself tests, which the
    /// branches start out narrowed by.
    pub split_index_paths: CompactNameSet,
    /// Whether that condition tests an index with no stable path.
    pub split_has_opaque_index: bool,
}

#[derive(Debug, Clone, Default, Hash)]
pub struct ConditionNarrowingInfo {
    pub places: NarrowedPlaces,
    pub may_narrow_realm: bool,
    pub may_narrow_never: bool,
    /// Whether it tests an equality, which tells of the fields of what it
    /// names: `type(value) == "table"` narrows `value.field` too.
    pub tests_equality: bool,
}

#[derive(Debug, Clone, Default)]
pub struct AssignmentFlowInfo {
    pub name_targets: SiteList<AssignmentNameTarget>,
    pub index_paths: SiteList<ArcIntern<SmolStr>>,
    pub has_unknown_index_target: bool,
    /// Whether a name target is `self` or missing from `name_targets`.
    pub has_other_name_target: bool,
}

/// Paths hash by their text, as in [`NarrowedPlaces`].
impl Hash for AssignmentFlowInfo {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.name_targets[..].hash(state);
        self.index_paths.len().hash(state);
        for path in &self.index_paths {
            path.as_str().hash(state);
        }
        self.has_unknown_index_target.hash(state);
        self.has_other_name_target.hash(state);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{AssignVarHint, FileId, FlowAntecedent, FlowNodeKind};
    use glua_parser::{LuaAssignStat, LuaAstNode, LuaParser, ParserConfig};
    use rowan::TextSize;

    fn assignment_ptr(source: &str) -> LuaAstPtr<LuaAssignStat> {
        let tree = LuaParser::parse(source, ParserConfig::default());
        tree.get_chunk_node()
            .descendants::<LuaAssignStat>()
            .next()
            .expect("assignment")
            .to_ptr()
    }

    fn node(kind: FlowNodeKind, antecedent: Option<FlowAntecedent>) -> FlowNode {
        FlowNode { kind, antecedent }
    }

    #[test]
    fn fingerprint_tracks_condition_info_by_flow_node() {
        let syntax_tree = LuaParser::parse("if flag then end", ParserConfig::default());
        let condition = syntax_tree
            .get_chunk_node()
            .descendants::<LuaExpr>()
            .next()
            .expect("condition")
            .to_ptr();
        let start = Some(FlowAntecedent::Single(FlowId(0)));
        let base = tree(
            vec![
                node(FlowNodeKind::Start, None),
                node(
                    FlowNodeKind::TrueCondition(condition.clone()),
                    start.clone(),
                ),
                node(FlowNodeKind::FalseCondition(condition), start),
            ],
            vec![],
            vec![],
        );
        let fingerprint = |flow_id, may_narrow_realm| {
            base.clone()
                .with_condition_info(
                    vec![ConditionNarrowingInfo {
                        may_narrow_realm,
                        ..ConditionNarrowingInfo::default()
                    }],
                    vec![(flow_id, 0)],
                )
                .content_fingerprint()
        };

        assert_ne!(fingerprint(FlowId(1), false), fingerprint(FlowId(1), true));
        assert_ne!(fingerprint(FlowId(1), true), fingerprint(FlowId(2), true));
    }

    fn tree(
        nodes: Vec<FlowNode>,
        branches: Vec<Vec<FlowId>>,
        infos: Vec<AssignmentFlowInfo>,
    ) -> FlowTree {
        FlowTree::new(
            HashMap::default(),
            nodes,
            branches,
            HashMap::default(),
            HashMap::default(),
            HashMap::default(),
            infos,
            FileNarrowingCapability::default(),
        )
    }

    #[test]
    fn reaching_definitions_stops_at_nearest_assignment() {
        let file_id = FileId::new(1);
        let decl_id = LuaDeclId::new(file_id, TextSize::new(4));
        let first = assignment_ptr("value = 1");
        let second = assignment_ptr("value = 2");
        let nodes = vec![
            node(FlowNodeKind::Start, None),
            node(
                FlowNodeKind::DeclPosition(decl_id.position),
                Some(FlowAntecedent::Single(FlowId(0))),
            ),
            node(
                FlowNodeKind::Assignment(first, AssignVarHint::NameOnly),
                Some(FlowAntecedent::Single(FlowId(1))),
            ),
            node(
                FlowNodeKind::Assignment(second.clone(), AssignVarHint::NameOnly),
                Some(FlowAntecedent::Single(FlowId(2))),
            ),
        ];
        let target = |target_idx| AssignmentFlowInfo {
            name_targets: SiteList::One(AssignmentNameTarget {
                decl_id,
                target_idx,
            }),
            ..AssignmentFlowInfo::default()
        };
        let tree = tree(
            nodes,
            vec![],
            vec![
                AssignmentFlowInfo::default(),
                AssignmentFlowInfo::default(),
                target(0),
                target(0),
            ],
        );

        assert_eq!(
            tree.reaching_definitions(decl_id, FlowId(3)).as_ref(),
            &[LuaDefinitionId::Assignment {
                file_id,
                assignment: second.get_syntax_id(),
                target_idx: 0
            }]
        );
    }

    #[test]
    fn reaching_definitions_unions_and_sorts_branch_assignments() {
        let file_id = FileId::new(2);
        let decl_id = LuaDeclId::new(file_id, TextSize::new(4));
        let left = assignment_ptr("value = 1");
        let right = assignment_ptr("value = 22");
        let nodes = vec![
            node(FlowNodeKind::Start, None),
            node(
                FlowNodeKind::Assignment(right, AssignVarHint::NameOnly),
                Some(FlowAntecedent::Single(FlowId(0))),
            ),
            node(
                FlowNodeKind::Assignment(left, AssignVarHint::NameOnly),
                Some(FlowAntecedent::Single(FlowId(0))),
            ),
            node(FlowNodeKind::BranchLabel, Some(FlowAntecedent::Multiple(0))),
        ];
        let target = || AssignmentFlowInfo {
            name_targets: SiteList::One(AssignmentNameTarget {
                decl_id,
                target_idx: 0,
            }),
            ..AssignmentFlowInfo::default()
        };
        let tree = tree(
            nodes,
            vec![vec![FlowId(1), FlowId(2)]],
            vec![
                AssignmentFlowInfo::default(),
                target(),
                target(),
                AssignmentFlowInfo::default(),
            ],
        );
        let result = tree.reaching_definitions(decl_id, FlowId(3));

        assert_eq!(result.len(), 2);
        assert!(result[0].stable_cmp(&result[1]).is_lt());
    }

    #[test]
    fn reaching_definitions_falls_back_to_declaration() {
        let file_id = FileId::new(3);
        let decl_id = LuaDeclId::new(file_id, TextSize::new(4));
        let nodes = vec![
            node(FlowNodeKind::Start, None),
            node(
                FlowNodeKind::DeclPosition(decl_id.position),
                Some(FlowAntecedent::Single(FlowId(0))),
            ),
        ];
        let tree = tree(
            nodes,
            vec![],
            vec![AssignmentFlowInfo::default(), AssignmentFlowInfo::default()],
        );

        assert_eq!(
            tree.reaching_definitions(decl_id, FlowId(1)).as_ref(),
            &[LuaDefinitionId::Declaration(decl_id)]
        );
    }

    #[test]
    fn reaching_definitions_leaves_a_loop_that_defines_nothing() {
        let file_id = FileId::new(3);
        let decl_id = LuaDeclId::new(file_id, TextSize::new(4));
        let nodes = vec![
            node(
                FlowNodeKind::DeclPosition(decl_id.position),
                Some(FlowAntecedent::Single(FlowId(4))),
            ),
            node(FlowNodeKind::LoopLabel, Some(FlowAntecedent::Multiple(0))),
            node(
                FlowNodeKind::DeclPosition(TextSize::new(20)),
                Some(FlowAntecedent::Single(FlowId(1))),
            ),
            node(
                FlowNodeKind::DeclPosition(TextSize::new(30)),
                Some(FlowAntecedent::Single(FlowId(2))),
            ),
            node(FlowNodeKind::Start, None),
        ];
        let tree = tree(nodes, vec![vec![FlowId(0), FlowId(3)]], vec![]);

        assert_eq!(
            tree.reaching_definitions(decl_id, FlowId(3)).as_ref(),
            &[LuaDefinitionId::Declaration(decl_id)]
        );
    }

    #[test]
    fn reaching_definitions_walks_through_closure_entry_to_assignment() {
        let file_id = FileId::new(4);
        let decl_id = LuaDeclId::new(file_id, TextSize::new(4));
        let assignment = assignment_ptr("value = 1");
        let nodes = vec![
            node(FlowNodeKind::Start, None),
            node(
                FlowNodeKind::Assignment(assignment.clone(), AssignVarHint::NameOnly),
                Some(FlowAntecedent::Single(FlowId(0))),
            ),
            node(
                FlowNodeKind::ClosureEntry(TextSize::new(12)),
                Some(FlowAntecedent::Single(FlowId(1))),
            ),
        ];
        let tree = tree(
            nodes,
            vec![],
            vec![
                AssignmentFlowInfo::default(),
                AssignmentFlowInfo {
                    name_targets: SiteList::One(AssignmentNameTarget {
                        decl_id,
                        target_idx: 0,
                    }),
                    ..AssignmentFlowInfo::default()
                },
                AssignmentFlowInfo::default(),
            ],
        );

        assert_eq!(
            tree.reaching_definitions(decl_id, FlowId(2)).as_ref(),
            &[LuaDefinitionId::Assignment {
                file_id,
                assignment: assignment.get_syntax_id(),
                target_idx: 0,
            }]
        );
    }

    #[test]
    fn reaching_definitions_walks_through_nested_closure_entries_to_assignment() {
        let file_id = FileId::new(5);
        let decl_id = LuaDeclId::new(file_id, TextSize::new(4));
        let assignment = assignment_ptr("value = 1");
        let nodes = vec![
            node(FlowNodeKind::Start, None),
            node(
                FlowNodeKind::Assignment(assignment.clone(), AssignVarHint::NameOnly),
                Some(FlowAntecedent::Single(FlowId(0))),
            ),
            node(
                FlowNodeKind::ClosureEntry(TextSize::new(12)),
                Some(FlowAntecedent::Single(FlowId(1))),
            ),
            node(
                FlowNodeKind::ClosureEntry(TextSize::new(24)),
                Some(FlowAntecedent::Single(FlowId(2))),
            ),
        ];
        let tree = tree(
            nodes,
            vec![],
            vec![
                AssignmentFlowInfo::default(),
                AssignmentFlowInfo {
                    name_targets: SiteList::One(AssignmentNameTarget {
                        decl_id,
                        target_idx: 0,
                    }),
                    ..AssignmentFlowInfo::default()
                },
                AssignmentFlowInfo::default(),
                AssignmentFlowInfo::default(),
            ],
        );

        assert_eq!(
            tree.reaching_definitions(decl_id, FlowId(3)).as_ref(),
            &[LuaDefinitionId::Assignment {
                file_id,
                assignment: assignment.get_syntax_id(),
                target_idx: 0,
            }]
        );
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct AssignmentNameTarget {
    pub decl_id: LuaDeclId,
    pub target_idx: u16,
}

impl AssignmentFlowInfo {
    pub fn is_empty(&self) -> bool {
        self.name_targets.is_empty()
            && self.index_paths.is_empty()
            && !self.has_unknown_index_target
    }
}

/// The flow nodes the nodes of one syntax kind are bound to, sorted by range.
#[derive(Debug, Clone)]
struct KindBindings {
    kind: LuaKind,
    nodes: Box<[(TextRange, FlowId)]>,
}

impl KindBindings {
    /// `bindings` split by kind.
    fn split(bindings: HashMap<LuaSyntaxId, FlowId>) -> Box<[Self]> {
        let mut by_kind = Vec::<(LuaKind, Vec<(TextRange, FlowId)>)>::new();
        for (syntax_id, flow_id) in bindings {
            let kind = syntax_id.raw_kind();
            let bound = (syntax_id.get_range(), flow_id);
            match by_kind.iter_mut().find(|(held, _)| *held == kind) {
                Some((_, nodes)) => nodes.push(bound),
                None => by_kind.push((kind, vec![bound])),
            }
        }
        by_kind.sort_unstable_by_key(|(kind, _)| *kind);
        by_kind
            .into_iter()
            .map(|(kind, mut nodes)| {
                nodes.sort_unstable_by_key(|(range, _)| (range.start(), range.end()));
                Self {
                    kind,
                    nodes: nodes.into_boxed_slice(),
                }
            })
            .collect()
    }
}

#[derive(Debug, Clone, Default)]
enum SyntaxSlots {
    #[default]
    Empty,
    U16(Box<[u16]>),
    U32(Box<[u32]>),
}

impl SyntaxSlots {
    fn from_vec(mut slots: Vec<u32>) -> Self {
        while slots.last() == Some(&u32::MAX) {
            slots.pop();
        }
        if slots.is_empty() {
            return Self::Empty;
        }
        let fits_u16 = slots.iter().all(|&s| s == u32::MAX || s < u16::MAX as u32);
        if fits_u16 {
            let compact: Box<[u16]> = slots
                .into_iter()
                .map(|s| if s == u32::MAX { u16::MAX } else { s as u16 })
                .collect();
            Self::U16(compact)
        } else {
            Self::U32(slots.into_boxed_slice())
        }
    }

    #[inline]
    fn get(&self, id: FlowId) -> u32 {
        match self {
            Self::Empty => u32::MAX,
            Self::U16(slots) => match slots.get(id.0 as usize).copied() {
                Some(s) if s != u16::MAX => s as u32,
                _ => u32::MAX,
            },
            Self::U32(slots) => slots.get(id.0 as usize).copied().unwrap_or(u32::MAX),
        }
    }
}

#[derive(Debug, Clone)]
pub struct FlowTree {
    decl_bind_expr_ref: Box<[(LuaDeclId, LuaAstPtr<LuaExpr>)]>,
    flow_nodes: Box<[super::flow_node::PackedFlowNode]>,
    syntax_slots: SyntaxSlots,
    multiple_antecedents: Box<[Box<[FlowId]>]>,
    bindings: Box<[KindBindings]>,
    /// Per-BranchLabel metadata used to skip redundant merges.
    branch_label_info: Box<[(FlowId, BranchLabelInfo)]>,
    /// Branch labels reached only by one condition's outcomes, mapped to the
    /// node the condition is evaluated from.
    condition_label_entries: Box<[(FlowId, FlowId)]>,
    /// Sparse sorted `(FlowId, AssignmentFlowInfo)` entries (non-empty only).
    assignment_flow_info: Box<[(FlowId, AssignmentFlowInfo)]>,
    condition_infos: Box<[ConditionNarrowingInfo]>,
    condition_info_index: Box<[(FlowId, u32)]>,
    narrowing_capability: FileNarrowingCapability,
}

struct IndexedFlowNodes<'a>(&'a [super::flow_node::PackedFlowNode]);

impl Hash for IndexedFlowNodes<'_> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.len().hash(state);
        for (index, packed) in self.0.iter().enumerate() {
            FlowId(index as u32).hash(state);
            packed.unpack().hash(state);
        }
    }
}

/// The value of `flow_id` in the sorted `entries`, trying the entry before
/// `cursor` first and leaving `cursor` at the one found.
fn entry_near<'a, T>(
    entries: &'a [(FlowId, T)],
    flow_id: FlowId,
    cursor: &Cell<usize>,
) -> Option<&'a T> {
    let before = cursor.get().wrapping_sub(1);
    let index = match entries.get(before) {
        Some((id, _)) if *id == flow_id => before,
        _ => entries
            .binary_search_by_key(&flow_id.0, |(id, _)| id.0)
            .ok()?,
    };
    cursor.set(index);
    Some(&entries[index].1)
}

impl FlowTree {
    pub fn new(
        decl_bind_expr_ref: HashMap<LuaDeclId, LuaAstPtr<LuaExpr>>,
        flow_nodes: Vec<FlowNode>,
        multiple_antecedents: Vec<Vec<FlowId>>,
        bindings: HashMap<LuaSyntaxId, FlowId>,
        branch_label_info: HashMap<FlowId, BranchLabelInfo>,
        condition_label_entries: HashMap<FlowId, FlowId>,
        assignment_flow_info: Vec<AssignmentFlowInfo>,
        narrowing_capability: FileNarrowingCapability,
    ) -> Self {
        let mut decl_bind_expr_ref = decl_bind_expr_ref.into_iter().collect::<Vec<_>>();
        decl_bind_expr_ref.sort_unstable_by_key(|(id, _)| (id.file_id, id.position));
        let mut branch_label_info = branch_label_info.into_iter().collect::<Vec<_>>();
        branch_label_info.sort_unstable_by_key(|(id, _)| id.0);
        let mut condition_label_entries = condition_label_entries.into_iter().collect::<Vec<_>>();
        condition_label_entries.sort_unstable_by_key(|(id, _)| id.0);
        let multiple_antecedents = multiple_antecedents
            .into_iter()
            .map(Vec::into_boxed_slice)
            .collect::<Vec<_>>()
            .into_boxed_slice();
        let flow_nodes = flow_nodes
            .into_iter()
            .map(super::flow_node::PackedFlowNode::pack)
            .collect::<Vec<_>>()
            .into_boxed_slice();
        let assignment_flow_info = assignment_flow_info
            .into_iter()
            .enumerate()
            .filter_map(|(idx, info)| (!info.is_empty()).then_some((FlowId(idx as u32), info)))
            .collect::<Vec<_>>()
            .into_boxed_slice();
        Self {
            decl_bind_expr_ref: decl_bind_expr_ref.into_boxed_slice(),
            flow_nodes,
            syntax_slots: SyntaxSlots::Empty,
            multiple_antecedents,
            bindings: KindBindings::split(bindings),
            branch_label_info: branch_label_info.into_boxed_slice(),
            condition_label_entries: condition_label_entries.into_boxed_slice(),
            assignment_flow_info,
            condition_infos: Box::new([]),
            condition_info_index: Box::new([]),
            narrowing_capability,
        }
    }

    pub fn with_syntax_slots(mut self, syntax_slots: Vec<u32>) -> Self {
        self.syntax_slots = SyntaxSlots::from_vec(syntax_slots);
        self
    }

    /// Resolves a flow node's [`LuaAstPtr`] against `root` in O(1) using its
    /// cached syntax slot, falling back to `node_at_range` if absent.
    #[inline]
    pub fn node_for_ptr<N: glua_parser::LuaAstNode>(
        &self,
        flow_id: FlowId,
        ptr: &LuaAstPtr<N>,
        root: &glua_parser::LuaChunk,
    ) -> Option<N> {
        let slot = self.syntax_slots.get(flow_id);
        let syntax_id = ptr.get_syntax_id();
        let node = root
            .syntax()
            .node_at_slot_hint(slot, syntax_id.get_range(), |kind| {
                kind == syntax_id.raw_kind()
            })?;
        N::cast(node)
    }

    pub fn with_condition_info(
        mut self,
        condition_infos: Vec<ConditionNarrowingInfo>,
        mut condition_info_index: Vec<(FlowId, u32)>,
    ) -> Self {
        condition_info_index.sort_unstable_by_key(|(id, _)| id.0);
        self.condition_infos = condition_infos.into_boxed_slice();
        self.condition_info_index = condition_info_index.into_boxed_slice();
        self
    }

    /// Content hash of everything the tree's accessors can observe, with its
    /// positions hashed as positions of the file being fingerprinted.
    pub fn content_fingerprint(&self) -> Fingerprint {
        derivation::fingerprint_of(&(
            unordered_fingerprint(
                self.decl_bind_expr_ref
                    .iter()
                    .map(|(decl_id, ptr)| (decl_id, Local(&ptr.syntax_id))),
            ),
            IndexedFlowNodes(&self.flow_nodes),
            &self.multiple_antecedents,
            unordered_fingerprint(
                self.bindings
                    .iter()
                    .flat_map(|bound| bound.nodes.iter().map(move |node| (bound.kind, node)))
                    .map(|(kind, (range, flow_id))| {
                        derivation::fingerprint_of(&(
                            Local(&LuaSyntaxId::new(kind, *range)),
                            flow_id,
                        ))
                    }),
            ),
            unordered_fingerprint(self.branch_label_info.iter().map(|(k, v)| (k, v))),
            unordered_fingerprint(self.condition_label_entries.iter().map(|(k, v)| (k, v))),
            &self.assignment_flow_info,
            &self.condition_infos,
            &self.condition_info_index,
            &self.narrowing_capability,
        ))
    }

    /// How many name and index expressions the file's flow analysis bound.
    pub fn binding_count(&self) -> usize {
        self.bindings.iter().map(|bound| bound.nodes.len()).sum()
    }

    pub fn get_narrowing_capability(&self) -> &FileNarrowingCapability {
        &self.narrowing_capability
    }

    pub fn get_flow_id(&self, syntax_id: LuaSyntaxId) -> Option<FlowId> {
        let kind = syntax_id.raw_kind();
        let bound = self.bindings.iter().find(|bound| bound.kind == kind)?;
        let range = syntax_id.get_range();
        let idx = bound
            .nodes
            .binary_search_by_key(&(range.start(), range.end()), |(range, _)| {
                (range.start(), range.end())
            })
            .ok()?;
        Some(bound.nodes[idx].1)
    }

    pub fn get_flow_node(&self, flow_id: FlowId) -> Option<FlowNode> {
        self.flow_nodes
            .get(flow_id.0 as usize)
            .map(|packed| packed.unpack())
    }

    /// What the node may do to a variable and its antecedent, when it has
    /// exactly one.
    pub(crate) fn single_link(&self, flow_id: FlowId) -> Option<(FlowLink, FlowId)> {
        self.flow_nodes.get(flow_id.0 as usize)?.single_link()
    }

    pub fn get_multi_antecedents(&self, id: u32) -> Option<&[FlowId]> {
        self.multiple_antecedents
            .get(id as usize)
            .map(|antecedents| &**antecedents)
    }

    pub fn get_decl_ref_expr(&self, decl_id: &LuaDeclId) -> Option<LuaAstPtr<LuaExpr>> {
        let key = (decl_id.file_id, decl_id.position);
        let idx = self
            .decl_bind_expr_ref
            .binary_search_by_key(&key, |(id, _)| (id.file_id, id.position))
            .ok()?;
        Some(self.decl_bind_expr_ref[idx].1.clone())
    }

    pub fn get_branch_label_info(&self, flow_id: FlowId) -> Option<&BranchLabelInfo> {
        let idx = self
            .branch_label_info
            .binary_search_by_key(&flow_id.0, |(id, _)| id.0)
            .ok()?;
        Some(&self.branch_label_info[idx].1)
    }

    pub fn get_condition_label_entry(&self, flow_id: FlowId) -> Option<FlowId> {
        let idx = self
            .condition_label_entries
            .binary_search_by_key(&flow_id.0, |(id, _)| id.0)
            .ok()?;
        Some(self.condition_label_entries[idx].1)
    }

    pub fn get_assignment_flow_info(&self, flow_id: FlowId) -> Option<&AssignmentFlowInfo> {
        let idx = self
            .assignment_flow_info
            .binary_search_by_key(&flow_id.0, |(id, _)| id.0)
            .ok()?;
        Some(&self.assignment_flow_info[idx].1)
    }

    pub fn get_condition_info(&self, flow_id: FlowId) -> Option<&ConditionNarrowingInfo> {
        let idx = self
            .condition_info_index
            .binary_search_by_key(&flow_id.0, |(id, _)| id.0)
            .ok()?;
        self.condition_infos
            .get(self.condition_info_index[idx].1 as usize)
    }

    /// [`Self::get_assignment_flow_info`] for a walk going back through the
    /// tree, whose next entry is mostly the one before `cursor`'s.
    pub(crate) fn assignment_flow_info_near(
        &self,
        flow_id: FlowId,
        cursor: &Cell<usize>,
    ) -> Option<&AssignmentFlowInfo> {
        entry_near(&self.assignment_flow_info, flow_id, cursor)
    }

    /// [`Self::get_condition_info`], found as [`Self::assignment_flow_info_near`]
    /// finds its entry.
    pub(crate) fn condition_info_near(
        &self,
        flow_id: FlowId,
        cursor: &Cell<usize>,
    ) -> Option<&ConditionNarrowingInfo> {
        let info = entry_near(&self.condition_info_index, flow_id, cursor)?;
        self.condition_infos.get(*info as usize)
    }

    /// Whether every live path back from `flow_id` meets a node that `settle`
    /// answers `Some(true)` for before it meets one answering `Some(false)`, the
    /// start of the flow, or a deferred closure's entry. Only closure entries and
    /// the assignments `may_settle` accepts are put to `settle`.
    pub fn every_path_settles(
        &self,
        flow_id: FlowId,
        may_settle: impl Fn(&AssignmentFlowInfo) -> bool,
        mut settle: impl FnMut(&FlowNode) -> Option<bool>,
    ) -> bool {
        let mut pending = vec![flow_id];
        let mut visited = HashSet::default();
        let cursor = Cell::new(0);

        'paths: while let Some(mut current) = pending.pop() {
            while let Some((link, antecedent)) = self.single_link(current) {
                let settles_nothing = match link {
                    // Branches fork at conditions, so what precedes one is
                    // followed once.
                    FlowLink::Condition if !visited.insert(current) => continue 'paths,
                    FlowLink::Declaration(_)
                    | FlowLink::Condition
                    | FlowLink::Call
                    | FlowLink::Function => true,
                    FlowLink::Assignment(_) => self
                        .assignment_flow_info_near(current, &cursor)
                        .is_some_and(|info| !may_settle(info)),
                    FlowLink::Pass | FlowLink::Other => false,
                };
                if !settles_nothing {
                    break;
                }
                current = antecedent;
            }
            if !visited.insert(current) {
                continue;
            }
            let Some(node) = self.get_flow_node(current) else {
                return false;
            };
            if let Some(settled) = settle(&node) {
                if settled {
                    continue;
                }
                return false;
            }

            match node.kind {
                FlowNodeKind::Unreachable | FlowNodeKind::Return | FlowNodeKind::Break => continue,
                FlowNodeKind::Start | FlowNodeKind::ClosureEntry(_) => return false,
                _ => {}
            }
            match node.antecedent {
                Some(crate::FlowAntecedent::Single(antecedent)) => pending.push(antecedent),
                Some(crate::FlowAntecedent::Multiple(index)) => {
                    let Some(antecedents) = self.get_multi_antecedents(index) else {
                        return false;
                    };
                    pending.extend(antecedents.iter().copied());
                }
                None => return false,
            }
        }
        true
    }

    pub fn reaching_definitions(
        &self,
        decl_id: LuaDeclId,
        flow_id: FlowId,
    ) -> std::sync::Arc<[LuaDefinitionId]> {
        let mut definitions = Vec::new();
        let mut pending = vec![flow_id];
        let mut visited = HashSet::default();
        let cursor = Cell::new(0);
        let target_in = |flow_id| {
            self.assignment_flow_info_near(flow_id, &cursor)?
                .name_targets
                .iter()
                .find(|target| target.decl_id == decl_id)
        };

        'paths: while let Some(mut current) = pending.pop() {
            while let Some((link, antecedent)) = self.single_link(current) {
                let defines_nothing = match link {
                    // Branches fork at conditions, so what precedes one is
                    // followed once.
                    FlowLink::Condition if !visited.insert(current) => continue 'paths,
                    FlowLink::Condition | FlowLink::Call | FlowLink::Function => true,
                    FlowLink::Declaration(position) => position != decl_id.position,
                    FlowLink::Assignment(_) => target_in(current).is_none(),
                    FlowLink::Pass | FlowLink::Other => false,
                };
                if !defines_nothing {
                    break;
                }
                current = antecedent;
            }
            if !visited.insert(current) {
                continue;
            }
            let Some(node) = self.get_flow_node(current) else {
                continue;
            };

            if let FlowNodeKind::Assignment(assignment, _) = &node.kind
                && let Some(target) = target_in(current)
            {
                definitions.push(LuaDefinitionId::Assignment {
                    file_id: decl_id.file_id,
                    assignment: assignment.get_syntax_id(),
                    target_idx: target.target_idx,
                });
                continue;
            }

            if matches!(&node.kind, FlowNodeKind::DeclPosition(position) if *position == decl_id.position)
                || matches!(&node.kind, FlowNodeKind::Start)
            {
                definitions.push(LuaDefinitionId::Declaration(decl_id));
                continue;
            }

            match node.antecedent {
                Some(crate::FlowAntecedent::Single(antecedent)) => pending.push(antecedent),
                Some(crate::FlowAntecedent::Multiple(index)) => {
                    if let Some(antecedents) = self.get_multi_antecedents(index) {
                        pending.extend(antecedents.iter().copied());
                    }
                }
                None => definitions.push(LuaDefinitionId::Declaration(decl_id)),
            }
        }

        definitions.sort_by(LuaDefinitionId::stable_cmp);
        definitions.dedup();
        definitions.into()
    }
}
