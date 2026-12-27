use rustc_hash::{FxHashMap, FxHashSet};

use glua_parser::{LuaAstNode, LuaAstPtr, LuaExpr, LuaIndexExpr, LuaNameToken, LuaSyntaxId};
use internment::ArcIntern;
use rowan::TextSize;
use smol_str::SmolStr;

use crate::{
    AnalyzeError, AssignVarHint, AssignmentFlowInfo, BranchLabelInfo, CompactNameSet,
    ConditionNarrowingInfo, DbIndex, FileId, FileNarrowingCapability, FlowAntecedent, FlowId,
    FlowNode, FlowNodeKind, FlowTree, LuaDeclId, NarrowedPlaces,
};

/// Snapshot of the modification counters, used to detect what was created
/// between two points during flow-graph construction.
#[derive(Debug, Clone, Copy)]
pub struct ModificationSnapshot {
    pub name_assign_count: u32,
    pub index_assign_count: u32,
    pub cast_or_implfunc_count: u32,
    pub condition_count: u32,
    pub narrowing_event_count: usize,
}

#[derive(Debug, Clone)]
enum NarrowingTarget {
    Name(ArcIntern<SmolStr>),
    IndexPath(ArcIntern<SmolStr>),
    OpaqueName,
    OpaqueIndex,
    CallArgumentName(ArcIntern<SmolStr>),
    CallArgumentPath(ArcIntern<SmolStr>),
}

#[derive(Debug, Clone)]
struct NarrowingEvent {
    target: NarrowingTarget,
    /// Recorded from a condition, which narrows its references without
    /// writing them.
    from_condition: bool,
    /// Recorded from a condition that tests no equality, which tells nothing
    /// of the fields of the names it reads.
    spares_fields: bool,
}

#[derive(Debug)]
pub struct FlowBinder<'a> {
    pub db: &'a DbIndex,
    pub file_id: FileId,
    /// Errors accumulated during binding. Collected here (rather than written
    /// straight to the diagnostic index) so flow binding can run with only an
    /// immutable `&DbIndex`, enabling parallel per-file binding. The pipeline
    /// drains these into the diagnostic index sequentially afterward.
    pub errors: Vec<AnalyzeError>,
    pub decl_bind_expr_ref: FxHashMap<LuaDeclId, LuaAstPtr<LuaExpr>>,
    pub decl_bind_expr_nodes: FxHashMap<LuaDeclId, LuaExpr>,
    /// The call each never reassigned local was declared with: a condition reading
    /// the local narrows what the call does.
    pub call_initializers: FxHashMap<LuaDeclId, LuaExpr>,
    /// Name/index/paren initializers of locals so per-condition narrowing info
    /// captures alias targets in both directions.
    pub alias_initializers: FxHashMap<LuaDeclId, LuaExpr>,
    name_aliases: FxHashMap<ArcIntern<SmolStr>, Vec<ArcIntern<SmolStr>>>,
    index_aliases: FxHashMap<ArcIntern<SmolStr>, Vec<ArcIntern<SmolStr>>>,
    opaque_index_aliases: Vec<ArcIntern<SmolStr>>,
    pub start: FlowId,
    pub unreachable: FlowId,
    pub loop_label: FlowId,
    pub break_target_label: FlowId,
    /// Where a `continue` goes: the until condition entry of a repeat loop, unreachable in other loops.
    pub continue_target_label: FlowId,
    pub true_target: FlowId,
    pub false_target: FlowId,
    /// Whether the condition being bound already recorded its references,
    /// which cover every operand an `and`/`or` binds as a condition of its own.
    pub condition_refs_recorded: bool,
    flow_nodes: Vec<FlowNode>,
    syntax_slots: Vec<u32>,
    multiple_antecedents: Vec<Vec<FlowId>>,
    /// Each block's labels by name, with where each is written.
    labels: FxHashMap<LuaSyntaxId, FxHashMap<SmolStr, (FlowId, TextSize)>>,
    goto_stats: Vec<GotoCache>,
    bindings: FxHashMap<LuaSyntaxId, FlowId>,
    branch_label_info: FxHashMap<FlowId, BranchLabelInfo>,
    condition_label_entries: FxHashMap<FlowId, FlowId>,
    assignment_flow_info: Vec<AssignmentFlowInfo>,
    condition_infos: Vec<ConditionNarrowingInfo>,
    condition_info_index: Vec<(FlowId, u32)>,
    // Counters for tracking modifications inside branch blocks.
    name_assign_count: u32,
    index_assign_count: u32,
    cast_or_implfunc_count: u32,
    condition_count: u32,
    // File-wide narrowing capability (which names/paths can be narrowed).
    narrowing_names: rustc_hash::FxHashSet<ArcIntern<SmolStr>>,
    narrowing_index_paths: rustc_hash::FxHashSet<ArcIntern<SmolStr>>,
    has_opaque_name_target: bool,
    has_opaque_index_target: bool,
    narrowing_events: Vec<NarrowingEvent>,
    // The names and paths call statements pass, which an asserting callee
    // narrows once the call returns.
    call_argument_names: rustc_hash::FxHashSet<ArcIntern<SmolStr>>,
    call_argument_paths: rustc_hash::FxHashSet<ArcIntern<SmolStr>>,
}

impl<'a> FlowBinder<'a> {
    pub fn new(db: &'a DbIndex, file_id: FileId) -> Self {
        let mut binder = FlowBinder {
            db,
            file_id,
            errors: Vec::new(),
            flow_nodes: Vec::new(),
            syntax_slots: Vec::new(),
            multiple_antecedents: Vec::new(),
            decl_bind_expr_ref: FxHashMap::default(),
            decl_bind_expr_nodes: FxHashMap::default(),
            call_initializers: FxHashMap::default(),
            alias_initializers: FxHashMap::default(),
            name_aliases: FxHashMap::default(),
            index_aliases: FxHashMap::default(),
            opaque_index_aliases: Vec::new(),
            labels: FxHashMap::default(),
            start: FlowId::default(),
            unreachable: FlowId::default(),
            break_target_label: FlowId::default(),
            continue_target_label: FlowId::default(),
            bindings: FxHashMap::default(),
            goto_stats: Vec::new(),
            loop_label: FlowId::default(),
            true_target: FlowId::default(),
            false_target: FlowId::default(),
            condition_refs_recorded: false,
            branch_label_info: FxHashMap::default(),
            condition_label_entries: FxHashMap::default(),
            assignment_flow_info: Vec::new(),
            condition_infos: Vec::new(),
            condition_info_index: Vec::new(),
            name_assign_count: 0,
            index_assign_count: 0,
            cast_or_implfunc_count: 0,
            condition_count: 0,
            narrowing_names: rustc_hash::FxHashSet::default(),
            narrowing_index_paths: rustc_hash::FxHashSet::default(),
            has_opaque_name_target: false,
            has_opaque_index_target: false,
            narrowing_events: Vec::new(),
            call_argument_names: rustc_hash::FxHashSet::default(),
            call_argument_paths: rustc_hash::FxHashSet::default(),
        };

        binder.start = binder.create_start();
        binder.unreachable = binder.create_unreachable();
        binder.break_target_label = binder.unreachable;
        binder.continue_target_label = binder.unreachable;
        binder.loop_label = binder.unreachable;
        binder.true_target = binder.unreachable;
        binder.false_target = binder.unreachable;

        binder
    }

    pub fn create_node(&mut self, kind: FlowNodeKind) -> FlowId {
        self.create_node_with_slot(kind, u32::MAX)
    }

    pub fn create_node_with_slot(&mut self, kind: FlowNodeKind, syntax_slot: u32) -> FlowId {
        // Track modifications for the BranchLabel merge-skip optimisation.
        match &kind {
            FlowNodeKind::Assignment(_, hint) => match hint {
                AssignVarHint::NameOnly => self.name_assign_count += 1,
                AssignVarHint::IndexOnly => self.index_assign_count += 1,
                AssignVarHint::Mixed => {
                    self.name_assign_count += 1;
                    self.index_assign_count += 1;
                }
            },
            FlowNodeKind::ImplFunc(_) | FlowNodeKind::TagCast(_) => {
                self.cast_or_implfunc_count += 1;
            }
            FlowNodeKind::TrueCondition(_) | FlowNodeKind::FalseCondition(_) => {
                self.condition_count += 1;
            }
            _ => {}
        }

        let id = FlowId(self.flow_nodes.len() as u32);
        let flow_node = FlowNode {
            kind,
            antecedent: None,
        };
        self.flow_nodes.push(flow_node);
        self.syntax_slots.push(syntax_slot);
        self.assignment_flow_info
            .push(AssignmentFlowInfo::default());
        id
    }

    pub fn create_branch_label(&mut self) -> FlowId {
        self.create_node(FlowNodeKind::BranchLabel)
    }

    /// A branch label reached only by the outcomes of a condition evaluated
    /// from `entry`, so every arm it merges is a refinement of the values at
    /// `entry`.
    pub fn create_condition_label(&mut self, entry: FlowId) -> FlowId {
        let label = self.create_branch_label();
        self.condition_label_entries.insert(label, entry);
        label
    }

    pub fn create_loop_label(&mut self) -> FlowId {
        self.create_node(FlowNodeKind::LoopLabel)
    }

    /// A label named `name` written at `position` in `block`.
    pub fn create_name_label(
        &mut self,
        name: &str,
        block: LuaSyntaxId,
        position: TextSize,
    ) -> FlowId {
        let label_id = self.create_node(FlowNodeKind::NamedLabel);
        self.labels
            .entry(block)
            .or_default()
            .insert(SmolStr::new(name), (label_id, position));

        label_id
    }

    /// The label named `name` that `block` declares, with where it is written.
    pub fn get_label(&self, block: LuaSyntaxId, name: &str) -> Option<(FlowId, TextSize)> {
        self.labels
            .get(&block)
            .and_then(|labels| labels.get(name).copied())
    }

    pub fn create_start(&mut self) -> FlowId {
        self.create_node(FlowNodeKind::Start)
    }

    pub fn create_unreachable(&mut self) -> FlowId {
        self.create_node(FlowNodeKind::Unreachable)
    }

    pub fn create_break(&mut self) -> FlowId {
        self.create_node(FlowNodeKind::Break)
    }

    pub fn create_return(&mut self) -> FlowId {
        self.create_node(FlowNodeKind::Return)
    }

    pub fn create_decl(&mut self, position: TextSize) -> FlowId {
        self.create_node(FlowNodeKind::DeclPosition(position))
    }

    pub fn add_antecedent(&mut self, node_id: FlowId, antecedent: FlowId) {
        if antecedent == self.unreachable || node_id == self.unreachable {
            return;
        }

        if let Some(existing) = self.flow_nodes.get_mut(node_id.0 as usize) {
            match existing.antecedent {
                Some(FlowAntecedent::Single(existing_id)) => {
                    if existing_id == antecedent {
                        return;
                    }
                    existing.antecedent = Some(FlowAntecedent::Multiple(
                        self.multiple_antecedents.len() as u32,
                    ));
                    self.multiple_antecedents
                        .push(vec![existing_id, antecedent]);
                }
                Some(FlowAntecedent::Multiple(index)) => {
                    if let Some(multiple) = self.multiple_antecedents.get_mut(index as usize) {
                        multiple.push(antecedent);
                    } else {
                        self.multiple_antecedents.push(vec![antecedent]);
                    }
                }
                _ => {
                    existing.antecedent = Some(FlowAntecedent::Single(antecedent));
                }
            };
        }
    }

    pub fn bind_syntax_node(&mut self, syntax_id: LuaSyntaxId, flow_id: FlowId) {
        self.bindings.insert(syntax_id, flow_id);
    }

    pub fn get_bind_flow(&self, syntax_id: LuaSyntaxId) -> Option<FlowId> {
        self.bindings.get(&syntax_id).copied()
    }

    pub fn cache_goto_flow(&mut self, label_token: LuaNameToken, label: &str, flow_id: FlowId) {
        self.goto_stats.push(GotoCache {
            label_token,
            label: SmolStr::new(label),
            flow_id,
        });
    }

    pub fn get_goto_caches(&mut self) -> Vec<GotoCache> {
        std::mem::take(&mut self.goto_stats)
    }

    pub fn get_flow(&self, flow_id: FlowId) -> Option<&FlowNode> {
        self.flow_nodes.get(flow_id.0 as usize)
    }

    /// Snapshot the current modification counters so we can later detect what
    /// Assignment / ImplFunc / TagCast nodes were added during a block binding.
    pub fn save_modification_counts(&self) -> ModificationSnapshot {
        ModificationSnapshot {
            name_assign_count: self.name_assign_count,
            index_assign_count: self.index_assign_count,
            cast_or_implfunc_count: self.cast_or_implfunc_count,
            condition_count: self.condition_count,
            narrowing_event_count: self.narrowing_events.len(),
        }
    }

    /// Compare the current counters against a previous snapshot and return
    /// (has_name_assigns, has_index_assigns, has_casts_or_implfunc, has_conditions).
    pub fn check_new_modifications(&self, snap: ModificationSnapshot) -> (bool, bool, bool, bool) {
        (
            self.name_assign_count > snap.name_assign_count,
            self.index_assign_count > snap.index_assign_count,
            self.cast_or_implfunc_count > snap.cast_or_implfunc_count,
            self.condition_count > snap.condition_count,
        )
    }

    /// What can be narrowed since `snap`, with what call statements pass.
    pub fn narrowing_capability_since(
        &self,
        snap: ModificationSnapshot,
    ) -> FileNarrowingCapability {
        let mut call_argument_names = Vec::new();
        let mut call_argument_paths = Vec::new();
        for event in self
            .narrowing_events
            .iter()
            .skip(snap.narrowing_event_count)
        {
            match &event.target {
                NarrowingTarget::CallArgumentName(name) => call_argument_names.push(name.clone()),
                NarrowingTarget::CallArgumentPath(path) => call_argument_paths.push(path.clone()),
                _ => {}
            }
        }
        FileNarrowingCapability {
            places: self.narrowed_places_since(snap),
            call_argument_names: call_argument_names_with_aliases(
                &self.name_aliases,
                call_argument_names,
            ),
            call_argument_paths: CompactNameSet::from_vec(call_argument_paths),
        }
    }

    /// Names and index paths written or tested by a condition since `snap`.
    pub fn narrowed_places_since(&self, snap: ModificationSnapshot) -> NarrowedPlaces {
        self.places_since(snap, true)
    }

    /// Names and index paths written (assigned, cast, or defined as a
    /// function) since `snap`, leaving out the ones conditions only narrow.
    pub fn written_places_since(&self, snap: ModificationSnapshot) -> NarrowedPlaces {
        self.places_since(snap, false)
    }

    /// The names whose fields can change since `snap`.
    pub fn field_root_names_since(&self, snap: ModificationSnapshot) -> CompactNameSet {
        self.narrowing_events
            .iter()
            .skip(snap.narrowing_event_count)
            .filter(|event| !event.spares_fields)
            .filter_map(|event| match &event.target {
                NarrowingTarget::Name(name) => Some(name.clone()),
                _ => None,
            })
            .collect()
    }

    fn places_since(&self, snap: ModificationSnapshot, include_conditions: bool) -> NarrowedPlaces {
        let mut names = Vec::new();
        let mut index_paths = Vec::new();
        let mut has_opaque_name = false;
        let mut has_opaque_index = false;
        for event in self
            .narrowing_events
            .iter()
            .skip(snap.narrowing_event_count)
            .filter(|event| include_conditions || !event.from_condition)
        {
            match &event.target {
                NarrowingTarget::Name(name) => names.push(name.clone()),
                NarrowingTarget::IndexPath(path) => index_paths.push(path.clone()),
                NarrowingTarget::OpaqueName => has_opaque_name = true,
                NarrowingTarget::OpaqueIndex => has_opaque_index = true,
                NarrowingTarget::CallArgumentName(_) | NarrowingTarget::CallArgumentPath(_) => {}
            }
        }
        NarrowedPlaces::from_parts(
            CompactNameSet::from_vec(names),
            CompactNameSet::from_vec(index_paths),
            has_opaque_name,
            has_opaque_index,
        )
    }

    /// Record merge-skip metadata for a BranchLabel created by an if/elseif/else.
    pub fn set_branch_label_info(&mut self, label_id: FlowId, info: BranchLabelInfo) {
        self.branch_label_info.insert(label_id, info);
    }

    pub fn set_assignment_flow_info(&mut self, flow_id: FlowId, info: AssignmentFlowInfo) {
        if !info.is_empty()
            && let Some(slot) = self.assignment_flow_info.get_mut(flow_id.0 as usize)
        {
            *slot = info;
        }
    }

    pub fn report_error(&mut self, error: AnalyzeError) {
        self.errors.push(error);
    }

    /// Record a bare name that can be narrowed at some site (assignment target,
    /// cast, or condition expression).
    pub fn record_narrowable_name(&mut self, name: &str) {
        self.record_name(name, false);
    }

    /// Record the access path `index_expr` is written as, which can be narrowed.
    pub fn record_narrowable_index_path(&mut self, index_expr: &LuaIndexExpr, path: &str) {
        self.record_index_path_of(index_expr, path, false);
    }

    /// `path`, the access path of `index_expr`, spelled from the binding its
    /// root aliases, when it is read through an alias: narrowing references
    /// are keyed by that binding.
    pub fn aliased_index_path(&self, index_expr: &LuaIndexExpr, path: &str) -> Option<String> {
        let mut prefix = index_expr.get_prefix_expr()?;
        let root = loop {
            prefix = match prefix {
                LuaExpr::IndexExpr(index_expr) => index_expr.get_prefix_expr()?,
                LuaExpr::CallExpr(call_expr) => call_expr.get_prefix_expr()?,
                LuaExpr::NameExpr(name_expr) => break name_expr,
                _ => return None,
            };
        };
        let decl_id = self
            .db
            .get_reference_index()
            .get_var_reference_decl(&self.file_id, root.get_range())?;
        let source_id = crate::semantic::narrowing_root_decl(self.db, decl_id);
        if source_id == decl_id {
            return None;
        }
        let source = self.db.get_decl_index().get_decl(&source_id)?;
        crate::semantic::respell_path_root(path, source.get_name())
    }

    fn record_index_path_of(
        &mut self,
        index_expr: &LuaIndexExpr,
        path: &str,
        from_condition: bool,
    ) {
        if let Some(aliased) = self.aliased_index_path(index_expr, path) {
            self.record_index_path(&aliased, from_condition);
        }
        self.record_index_path(path, from_condition);
    }

    pub fn mark_opaque_name_target(&mut self) {
        self.record_opaque_name(false);
    }

    pub fn mark_opaque_index_target(&mut self) {
        self.record_opaque_index(false);
    }

    /// Walk an expression subtree and record every name / index access path it
    /// references as narrowable. Used for cast expressions.
    pub fn record_narrowable_refs_in_expr(&mut self, expr: &LuaExpr) {
        self.record_narrowable_refs(expr, false);
    }

    /// Record the names and paths a call statement passes, which a callee that
    /// asserts them narrows once the call returns.
    pub fn record_call_argument_refs(&mut self, call: &glua_parser::LuaCallExpr) {
        use glua_parser::PathTrait;
        let Some(args) = call.get_args_list() else {
            return;
        };
        for arg in args.get_args().map(crate::semantic::without_parens) {
            match arg {
                LuaExpr::NameExpr(name_expr) => {
                    if let Some(name) = name_expr.get_name_text() {
                        self.record_call_argument(NarrowingTarget::CallArgumentName(
                            crate::db_index::intern_smol_str(&name),
                        ));
                    }
                }
                LuaExpr::IndexExpr(index_expr) => {
                    let Some(path) = crate::semantic::getter_access_path(&LuaExpr::IndexExpr(
                        index_expr.clone(),
                    ))
                    .map(SmolStr::new)
                    .or_else(|| index_expr.get_access_path()) else {
                        continue;
                    };
                    self.record_call_argument_path(&index_expr, &path);
                }
                LuaExpr::CallExpr(call_expr) => {
                    if let Some(path) =
                        crate::semantic::getter_access_path(&LuaExpr::CallExpr(call_expr.clone()))
                        && let Some(LuaExpr::IndexExpr(method)) = call_expr.get_prefix_expr()
                    {
                        self.record_call_argument_path(&method, &path);
                    }
                }
                _ => {}
            }
        }
    }

    /// Records the path `index_expr` reads, and the same path spelled from the
    /// binding its root aliases.
    fn record_call_argument_path(&mut self, index_expr: &LuaIndexExpr, path: &str) {
        if let Some(aliased) = self.aliased_index_path(index_expr, path) {
            self.record_call_argument(NarrowingTarget::CallArgumentPath(
                crate::db_index::intern_smol_str(&aliased),
            ));
        }
        self.record_call_argument(NarrowingTarget::CallArgumentPath(
            crate::db_index::intern_smol_str(path),
        ));
    }

    fn record_call_argument(&mut self, target: NarrowingTarget) {
        match &target {
            NarrowingTarget::CallArgumentName(name) => {
                self.call_argument_names.insert(name.clone());
            }
            NarrowingTarget::CallArgumentPath(path) => {
                self.call_argument_paths.insert(path.clone());
            }
            _ => {}
        }
        self.push_narrowing_event(target, false);
    }

    /// Record condition references separately from assignment and cast targets,
    /// with what the call each local the condition reads was declared with can
    /// narrow: its arguments and the receiver of a method call.
    pub fn record_condition_refs_in_expr(&mut self, expr: &LuaExpr) {
        let first_event = self.narrowing_events.len();
        let mut tests_equality = false;
        let mut pending = vec![expr.clone()];
        let mut expanded = FxHashSet::default();
        while let Some(expr) = pending.pop() {
            tests_equality = tests_equality || expr_tests_equality(&expr);
            for decl_id in self.record_narrowable_refs(&expr, true) {
                if !expanded.insert(decl_id) {
                    continue;
                }
                let Some(LuaExpr::CallExpr(call)) = self.call_initializers.get(&decl_id) else {
                    continue;
                };
                pending.extend(
                    call.get_args_list()
                        .into_iter()
                        .flat_map(|args| args.get_args()),
                );
                if call.is_colon_call()
                    && let Some(LuaExpr::IndexExpr(method)) = call.get_prefix_expr()
                    && let Some(receiver) = method.get_prefix_expr()
                {
                    pending.push(receiver);
                }
            }
        }
        for event in &mut self.narrowing_events[first_event..] {
            event.spares_fields = !tests_equality;
        }
    }

    fn record_name(&mut self, name: &str, from_condition: bool) {
        let name = crate::db_index::intern_smol_str(name);
        self.narrowing_names.insert(name.clone());
        self.push_narrowing_event(NarrowingTarget::Name(name), from_condition);
    }

    fn record_index_path(&mut self, path: &str, from_condition: bool) {
        let path = crate::db_index::intern_smol_str(path);
        self.narrowing_index_paths.insert(path.clone());
        self.push_narrowing_event(NarrowingTarget::IndexPath(path), from_condition);
    }

    fn record_opaque_name(&mut self, from_condition: bool) {
        self.has_opaque_name_target = true;
        self.push_narrowing_event(NarrowingTarget::OpaqueName, from_condition);
    }

    fn record_opaque_index(&mut self, from_condition: bool) {
        self.has_opaque_index_target = true;
        self.push_narrowing_event(NarrowingTarget::OpaqueIndex, from_condition);
    }

    fn push_narrowing_event(&mut self, target: NarrowingTarget, from_condition: bool) {
        self.narrowing_events.push(NarrowingEvent {
            target,
            from_condition,
            spares_fields: false,
        });
    }

    /// Records the names and paths `expr` references, returning the locals it reads
    /// that were declared with a call.
    fn record_narrowable_refs(&mut self, expr: &LuaExpr, from_condition: bool) -> Vec<LuaDeclId> {
        use glua_parser::{LuaAstNode, LuaCallExpr, LuaIndexExpr, LuaNameExpr, PathTrait};
        // Record the expr itself if it is a name or index, then recurse into
        // descendants to cover nested references (e.g. `a.b and c(d.e)`).
        let mut call_locals = Vec::new();
        for node in expr.syntax().descendants() {
            if let Some(name_expr) = LuaNameExpr::cast(node.clone()) {
                if let Some(name) = name_expr.get_name_text() {
                    if !(from_condition && is_callee(&name_expr)) {
                        self.record_name(&name, from_condition);
                    }
                } else {
                    self.record_opaque_name(from_condition);
                }
                if from_condition
                    && let Some(decl_id) = self
                        .db
                        .get_reference_index()
                        .get_var_reference_decl(&self.file_id, name_expr.get_range())
                        .filter(|decl_id| self.call_initializers.contains_key(decl_id))
                {
                    call_locals.push(decl_id);
                }
            } else if let Some(call) = LuaCallExpr::cast(node.clone()) {
                if let Some(path) =
                    crate::semantic::getter_access_path(&LuaExpr::CallExpr(call.clone()))
                {
                    match call.get_prefix_expr() {
                        Some(LuaExpr::IndexExpr(method)) => {
                            self.record_index_path_of(&method, &path, from_condition)
                        }
                        _ => self.record_index_path(&path, from_condition),
                    }
                }
            } else if let Some(index_expr) = LuaIndexExpr::cast(node.clone()) {
                let dynamic = matches!(
                    index_expr.get_index_key(),
                    Some(glua_parser::LuaIndexKey::Expr(_))
                );
                match crate::semantic::getter_access_path(&LuaExpr::IndexExpr(index_expr.clone()))
                    .map(smol_str::SmolStr::new)
                    .or_else(|| index_expr.get_access_path())
                {
                    Some(path) if !dynamic => {
                        self.record_index_path_of(&index_expr, &path, from_condition);
                    }
                    _ => {
                        self.record_opaque_index(from_condition);
                    }
                }
            }
        }
        call_locals
    }

    pub fn record_local_alias(&mut self, alias_name: &str, value: &LuaExpr) {
        use glua_parser::{LuaIndexKey, PathTrait};

        let mut cur = value.clone();
        while let LuaExpr::ParenExpr(paren) = cur {
            let Some(inner) = paren.get_expr() else {
                return;
            };
            cur = inner;
        }
        let alias = crate::db_index::intern_smol_str(alias_name);
        match cur {
            LuaExpr::NameExpr(name_expr) => {
                if let Some(src_name) = name_expr.get_name_text() {
                    let key = crate::db_index::intern_smol_str(&src_name);
                    let list = self.name_aliases.entry(key).or_default();
                    if !list.contains(&alias) {
                        list.push(alias.clone());
                    }
                }
                if let Some(decl_id) = self
                    .db
                    .get_reference_index()
                    .get_var_reference_decl(&self.file_id, name_expr.get_range())
                {
                    let root_id = crate::semantic::narrowing_root_decl(self.db, decl_id);
                    if root_id != decl_id
                        && let Some(root_decl) = self.db.get_decl_index().get_decl(&root_id)
                    {
                        let key = crate::db_index::intern_smol_str(root_decl.get_name());
                        let list = self.name_aliases.entry(key).or_default();
                        if !list.contains(&alias) {
                            list.push(alias);
                        }
                    }
                }
            }
            LuaExpr::IndexExpr(index_expr) => {
                let dynamic = matches!(index_expr.get_index_key(), Some(LuaIndexKey::Expr(_)));
                match crate::semantic::getter_access_path(&LuaExpr::IndexExpr(index_expr.clone()))
                    .map(SmolStr::new)
                    .or_else(|| index_expr.get_access_path())
                {
                    Some(path) if !dynamic => {
                        if let Some(aliased) = self.aliased_index_path(&index_expr, &path) {
                            let key = crate::db_index::intern_smol_str(&aliased);
                            let list = self.index_aliases.entry(key).or_default();
                            if !list.contains(&alias) {
                                list.push(alias.clone());
                            }
                        }
                        let key = crate::db_index::intern_smol_str(&path);
                        let list = self.index_aliases.entry(key).or_default();
                        if !list.contains(&alias) {
                            list.push(alias);
                        }
                    }
                    _ => {
                        if !self.opaque_index_aliases.contains(&alias) {
                            self.opaque_index_aliases.push(alias);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    pub fn record_condition_info(
        &mut self,
        condition_expr: &LuaExpr,
        true_id: FlowId,
        false_id: FlowId,
    ) {
        use glua_parser::{LuaCallExpr, LuaIndexKey, LuaNameExpr, PathTrait};

        let mut names = Vec::new();
        let mut index_paths = Vec::new();
        let mut has_opaque_name = false;
        let mut has_opaque_index = false;
        let mut may_narrow_realm = false;
        let mut may_narrow_never = false;
        let mut tests_equality = false;
        let mut pending = vec![condition_expr.clone()];
        let mut expanded = FxHashSet::default();

        while let Some(expr) = pending.pop() {
            if !may_narrow_realm && expr_may_narrow_realm(&expr) {
                may_narrow_realm = true;
            }
            if !may_narrow_never && expr_may_narrow_never(&expr) {
                may_narrow_never = true;
            }
            tests_equality = tests_equality || expr_tests_equality(&expr);
            for node in expr.syntax().descendants() {
                if let Some(name_expr) = LuaNameExpr::cast(node.clone()) {
                    if let Some(name) = name_expr.get_name_text() {
                        names.push(crate::db_index::intern_smol_str(&name));
                    } else {
                        has_opaque_name = true;
                    }
                    if let Some(decl_id) = self
                        .db
                        .get_reference_index()
                        .get_var_reference_decl(&self.file_id, name_expr.get_range())
                    {
                        let root_id = crate::semantic::narrowing_root_decl(self.db, decl_id);
                        if root_id != decl_id
                            && let Some(root_decl) = self.db.get_decl_index().get_decl(&root_id)
                        {
                            names.push(crate::db_index::intern_smol_str(root_decl.get_name()));
                        }
                        if expanded.insert(decl_id) {
                            if let Some(bound) = self.decl_bind_expr_nodes.get(&decl_id) {
                                pending.push(bound.clone());
                            }
                            if let Some(alias) = self.alias_initializers.get(&decl_id) {
                                pending.push(alias.clone());
                            }
                            if let Some(LuaExpr::CallExpr(call)) =
                                self.call_initializers.get(&decl_id)
                            {
                                pending.extend(
                                    call.get_args_list()
                                        .into_iter()
                                        .flat_map(|args| args.get_args()),
                                );
                                if call.is_colon_call()
                                    && let Some(LuaExpr::IndexExpr(method)) = call.get_prefix_expr()
                                    && let Some(receiver) = method.get_prefix_expr()
                                {
                                    pending.push(receiver);
                                }
                            }
                        }
                    }
                } else if let Some(call) = LuaCallExpr::cast(node.clone()) {
                    if let Some(path) =
                        crate::semantic::getter_access_path(&LuaExpr::CallExpr(call.clone()))
                    {
                        if let Some(LuaExpr::IndexExpr(method)) = call.get_prefix_expr()
                            && let Some(aliased) = self.aliased_index_path(&method, &path)
                        {
                            index_paths.push(crate::db_index::intern_smol_str(&aliased));
                        }
                        index_paths.push(crate::db_index::intern_smol_str(&path));
                    } else if let Some(path) = crate::semantic::raw_get_access_path(&call) {
                        index_paths.push(crate::db_index::intern_smol_str(&path));
                    }
                } else if let Some(index_expr) = LuaIndexExpr::cast(node.clone()) {
                    let dynamic = matches!(index_expr.get_index_key(), Some(LuaIndexKey::Expr(_)));
                    let access_path = index_expr.get_access_path();
                    match crate::semantic::getter_access_path(&LuaExpr::IndexExpr(
                        index_expr.clone(),
                    ))
                    .map(SmolStr::new)
                    .or_else(|| access_path.clone())
                    {
                        Some(path) if !dynamic => {
                            if let Some(spelled) = access_path.filter(|spelled| *spelled != path) {
                                if let Some(aliased) =
                                    self.aliased_index_path(&index_expr, &spelled)
                                {
                                    index_paths.push(crate::db_index::intern_smol_str(&aliased));
                                }
                                index_paths.push(crate::db_index::intern_smol_str(&spelled));
                            }
                            if let Some(aliased) = self.aliased_index_path(&index_expr, &path) {
                                index_paths.push(crate::db_index::intern_smol_str(&aliased));
                            }
                            index_paths.push(crate::db_index::intern_smol_str(&path));
                        }
                        _ => {
                            has_opaque_index = true;
                        }
                    }
                }
            }
        }

        if !self.index_aliases.is_empty() {
            for path in &index_paths {
                if let Some(aliases) = self.index_aliases.get(path) {
                    for alias in aliases {
                        if !names.contains(alias) {
                            names.push(alias.clone());
                        }
                    }
                }
            }
        }
        if has_opaque_index && !self.opaque_index_aliases.is_empty() {
            for alias in &self.opaque_index_aliases {
                if !names.contains(alias) {
                    names.push(alias.clone());
                }
            }
        }
        if !self.name_aliases.is_empty() {
            let mut seen = None;
            let mut i = 0;
            while i < names.len() {
                if let Some(aliases) = self.name_aliases.get(&names[i]) {
                    let seen =
                        seen.get_or_insert_with(|| names.iter().cloned().collect::<FxHashSet<_>>());
                    for alias in aliases {
                        if seen.insert(alias.clone()) {
                            names.push(alias.clone());
                        }
                    }
                }
                i += 1;
            }
        }

        let info_idx = self.condition_infos.len() as u32;
        self.condition_infos.push(ConditionNarrowingInfo {
            places: NarrowedPlaces::from_parts(
                crate::db_index::CompactNameSet::from_vec(names),
                crate::db_index::CompactNameSet::from_vec(index_paths),
                has_opaque_name,
                has_opaque_index,
            ),
            may_narrow_realm,
            may_narrow_never,
            tests_equality,
        });
        self.condition_info_index.push((true_id, info_idx));
        self.condition_info_index.push((false_id, info_idx));
    }

    pub fn finish(self) -> (FlowTree, Vec<AnalyzeError>) {
        let narrowing_capability = FileNarrowingCapability {
            places: NarrowedPlaces::from_parts(
                CompactNameSet::from_iter(self.narrowing_names),
                CompactNameSet::from_iter(self.narrowing_index_paths),
                self.has_opaque_name_target,
                self.has_opaque_index_target,
            ),
            call_argument_names: call_argument_names_with_aliases(
                &self.name_aliases,
                self.call_argument_names,
            ),
            call_argument_paths: CompactNameSet::from_iter(self.call_argument_paths),
        };
        let flow_tree = FlowTree::new(
            self.decl_bind_expr_ref,
            self.flow_nodes,
            self.multiple_antecedents,
            self.bindings,
            self.branch_label_info,
            self.condition_label_entries,
            self.assignment_flow_info,
            narrowing_capability,
        )
        .with_syntax_slots(self.syntax_slots)
        .with_condition_info(self.condition_infos, self.condition_info_index);
        (flow_tree, self.errors)
    }
}

// These spellings only keep candidate calls visible to the flow walk. The
// call still has to prove that the aliases refer to the same unchanged value.
fn call_argument_names_with_aliases(
    name_aliases: &FxHashMap<ArcIntern<SmolStr>, Vec<ArcIntern<SmolStr>>>,
    names: impl IntoIterator<Item = ArcIntern<SmolStr>>,
) -> CompactNameSet {
    if name_aliases.is_empty() {
        return names.into_iter().collect();
    }

    names
        .into_iter()
        .flat_map(|name| {
            let aliases = name_aliases.get(&name).into_iter().flatten().cloned();
            std::iter::once(name).chain(aliases)
        })
        .collect()
}

/// Whether `name_expr` names the function a call reaches, which no outcome of
/// the call narrows.
fn is_callee(name_expr: &glua_parser::LuaNameExpr) -> bool {
    name_expr
        .get_parent::<glua_parser::LuaCallExpr>()
        .and_then(|call| call.get_prefix_expr())
        .is_some_and(|prefix| prefix.syntax() == name_expr.syntax())
}

fn expr_tests_equality(expr: &LuaExpr) -> bool {
    use glua_parser::{BinaryOperator, LuaBinaryExpr};

    expr.syntax()
        .descendants()
        .filter_map(LuaBinaryExpr::cast)
        .filter_map(|binary| binary.get_op_token())
        .any(|op| matches!(op.get_op(), BinaryOperator::OpEq | BinaryOperator::OpNe))
}

fn expr_may_narrow_realm(expr: &LuaExpr) -> bool {
    match expr {
        LuaExpr::NameExpr(_) => {
            crate::compilation::analyzer::gmod::realm_from_condition(expr).is_some()
        }
        LuaExpr::ParenExpr(p) => p
            .get_expr()
            .is_some_and(|inner| expr_may_narrow_realm(&inner)),
        LuaExpr::UnaryExpr(u) => u
            .get_expr()
            .is_some_and(|inner| expr_may_narrow_realm(&inner)),
        LuaExpr::BinaryExpr(b) => {
            b.get_op_token().is_some_and(|op| {
                matches!(
                    op.get_op(),
                    glua_parser::BinaryOperator::OpAnd | glua_parser::BinaryOperator::OpOr
                )
            }) && b
                .get_exprs()
                .is_some_and(|(l, r)| expr_may_narrow_realm(&l) || expr_may_narrow_realm(&r))
        }
        _ => false,
    }
}

fn expr_may_narrow_never(expr: &LuaExpr) -> bool {
    match expr {
        LuaExpr::LiteralExpr(_) => true,
        LuaExpr::ParenExpr(p) => p
            .get_expr()
            .is_some_and(|inner| expr_may_narrow_never(&inner)),
        LuaExpr::UnaryExpr(u) => u
            .get_expr()
            .is_some_and(|inner| expr_may_narrow_never(&inner)),
        LuaExpr::BinaryExpr(b) => {
            b.get_op_token().is_some_and(|op| {
                matches!(
                    op.get_op(),
                    glua_parser::BinaryOperator::OpAnd | glua_parser::BinaryOperator::OpOr
                )
            }) && b
                .get_exprs()
                .is_some_and(|(l, r)| expr_may_narrow_never(&l) || expr_may_narrow_never(&r))
        }
        _ => false,
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GotoCache {
    pub label_token: LuaNameToken,
    pub label: SmolStr,
    pub flow_id: FlowId,
}
