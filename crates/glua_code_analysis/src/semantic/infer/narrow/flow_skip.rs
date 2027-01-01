use std::cell::{Cell, OnceCell};

use glua_parser::{LuaAstNode, LuaCallExprStat, LuaChunk, LuaExpr, LuaIndexExpr, LuaIndexKey};
use rowan::TextSize;

use super::get_type_at_flow::{assignment_cannot_match, call_returns_never};
use super::{VarRefId, var_ref_passed_to_call};
use crate::{
    AssignVarHint, ConditionNarrowingInfo, DbIndex, FileId, FlowId, FlowNodeKind, FlowTree,
    LuaInferCache, db_index::FlowLink,
};

/// Walks stop at every node whose id is a multiple of this, whether or not it
/// concerns their variable, so a later walk meets a memo without going back to
/// the last node that does.
const STOP_EVERY: u32 = 16;

/// Finds the nodes a walk of one variable has to evaluate: every node between
/// two of them leaves the variable as it was.
///
/// The declarations it reads are recorded where they are first consulted, so a
/// skip belongs to the frame it was made in.
pub(super) struct FlowSkip<'a> {
    db: &'a DbIndex,
    file_id: FileId,
    tree: &'a FlowTree,
    root: &'a LuaChunk,
    var_ref_id: &'a VarRefId,
    position: Option<TextSize>,
    decl_name: OnceCell<Option<&'a str>>,
    names_computed_entry: OnceCell<bool>,
    calls_may_narrow: OnceCell<bool>,
    assignment_cursor: Cell<usize>,
    condition_cursor: Cell<usize>,
}

impl<'a> FlowSkip<'a> {
    pub(super) fn new(
        db: &'a DbIndex,
        file_id: FileId,
        tree: &'a FlowTree,
        root: &'a LuaChunk,
        var_ref_id: &'a VarRefId,
    ) -> Self {
        Self {
            db,
            file_id,
            tree,
            root,
            var_ref_id,
            position: var_ref_id.position_in(file_id),
            decl_name: OnceCell::new(),
            names_computed_entry: OnceCell::new(),
            calls_may_narrow: OnceCell::new(),
            assignment_cursor: Cell::new(0),
            condition_cursor: Cell::new(0),
        }
    }

    /// The first node back from `flow_id`, itself included, a walk stops at.
    /// Calls stop it too.
    pub(super) fn next_stop(&self, mut flow_id: FlowId) -> FlowId {
        while let Some(antecedent) = self.passed_by(flow_id) {
            flow_id = antecedent;
        }
        flow_id
    }

    /// As [`Self::next_stop`], passing the calls that leave the variable alone.
    pub(super) fn next_stop_past_calls(
        &self,
        cache: &mut LuaInferCache,
        mut flow_id: FlowId,
    ) -> FlowId {
        let mut calls_pass = false;
        loop {
            flow_id = self.next_stop(flow_id);
            if flow_id.0.is_multiple_of(STOP_EVERY) {
                return flow_id;
            }
            let Some((FlowLink::Call, antecedent)) = self.tree.single_link(flow_id) else {
                return flow_id;
            };
            calls_pass = calls_pass
                || (!self.calls_may_narrow()
                    && calls_back_from_pass(self.db, self.tree, cache, self.root, flow_id));
            if !calls_pass {
                return flow_id;
            }
            flow_id = antecedent;
        }
    }

    fn passed_by(&self, flow_id: FlowId) -> Option<FlowId> {
        if flow_id.0.is_multiple_of(STOP_EVERY) {
            return None;
        }
        let (link, antecedent) = self.tree.single_link(flow_id)?;
        let passes = match link {
            FlowLink::Pass => true,
            FlowLink::Declaration(position) => self.position.is_none_or(|own| position > own),
            FlowLink::Assignment(hint) => self.assignment_passes(flow_id, hint),
            FlowLink::Condition => self
                .tree
                .condition_info_near(flow_id, &self.condition_cursor)
                .is_some_and(|info| {
                    !info.may_narrow_never
                        && !info.may_narrow_realm
                        && !condition_reaches_var_ref(info, self.var_ref_id, || self.decl_name())
                }),
            FlowLink::Function => self.function_passes(flow_id),
            FlowLink::Call | FlowLink::Other => false,
        };
        passes.then_some(antecedent)
    }

    fn assignment_passes(&self, flow_id: FlowId, hint: AssignVarHint) -> bool {
        let leaves_var = match self.var_ref_id {
            VarRefId::IndexRef(..) => self
                .tree
                .assignment_flow_info_near(flow_id, &self.assignment_cursor)
                .is_some_and(|info| assignment_cannot_match(info, self.var_ref_id)),
            _ if hint == AssignVarHint::IndexOnly => true,
            _ => {
                let decl_id = self.var_ref_id.get_decl_id_ref();
                self.tree
                    .assignment_flow_info_near(flow_id, &self.assignment_cursor)
                    .is_some_and(|info| {
                        !info.has_other_name_target
                            && info
                                .name_targets
                                .iter()
                                .all(|target| Some(target.decl_id) != decl_id)
                    })
            }
        };
        leaves_var && !self.names_computed_entry()
    }

    /// Whether the function statement `flow_id` declares another variable. It
    /// lists no target when it declares a global under a bare name.
    fn function_passes(&self, flow_id: FlowId) -> bool {
        let info = self
            .tree
            .assignment_flow_info_near(flow_id, &self.assignment_cursor);
        match self.var_ref_id {
            VarRefId::IndexRef(_, path) => info.is_none_or(|info| {
                !info.has_unknown_index_target && !info.index_paths.contains(path)
            }),
            _ => {
                let decl_id = self.var_ref_id.get_decl_id_ref();
                info.is_some_and(|info| {
                    !info.has_other_name_target
                        && info
                            .name_targets
                            .iter()
                            .all(|target| Some(target.decl_id) != decl_id)
                })
            }
        }
    }

    fn decl_name(&self) -> Option<&'a str> {
        *self.decl_name.get_or_init(|| {
            let decl_id = match self.var_ref_id {
                VarRefId::VarRef(decl_id) => *decl_id,
                VarRefId::IndexRef(crate::VarRefRootId::Decl(decl_id), _) => *decl_id,
                _ => return None,
            };
            self.db
                .get_decl_index()
                .get_decl(&decl_id)
                .map(|decl| decl.get_name())
        })
    }

    /// Whether the variable is, or was declared in this file as, an entry read
    /// under a computed or numeric key: writes to the table and to the key
    /// change it.
    fn names_computed_entry(&self) -> bool {
        *self.names_computed_entry.get_or_init(|| {
            let decl_id = match self.var_ref_id {
                VarRefId::IndexRef(root, path) => {
                    if path
                        .rsplit('.')
                        .next()
                        .is_some_and(|key| key.starts_with('['))
                    {
                        return true;
                    }
                    root.as_decl_id()
                }
                var_ref_id => var_ref_id.get_decl_id_ref(),
            };
            let Some(initializer) = decl_id
                .filter(|decl_id| decl_id.file_id == self.file_id)
                .and_then(|decl_id| self.db.get_decl_index().get_decl(&decl_id))
                .and_then(|decl| decl.get_initializer())
            else {
                return false;
            };
            if let Some(computed) = initializer.is_computed_index_key() {
                return computed;
            }
            let expr_id = initializer.get_expr_syntax_id();
            if initializer.get_ret_idx() != 0 || !LuaIndexExpr::can_cast(expr_id.get_kind()) {
                return false;
            }
            !matches!(
                expr_id
                    .to_node_from_root(self.root.syntax())
                    .and_then(LuaIndexExpr::cast)
                    .and_then(|index_expr| index_expr.get_index_key()),
                Some(LuaIndexKey::Name(_) | LuaIndexKey::String(_))
            )
        })
    }

    fn calls_may_narrow(&self) -> bool {
        *self.calls_may_narrow.get_or_init(|| {
            self.names_computed_entry()
                || var_ref_passed_to_call(
                    self.db,
                    self.tree.get_narrowing_capability(),
                    self.var_ref_id,
                )
                || self
                    .db
                    .get_flow_index()
                    .has_special_call_effect_for(&self.file_id, self.var_ref_id)
        })
    }
}

/// Whether every call from `flow_id` back to the next node all walks stop at
/// returns and binds no metatable, so none ends a walk by itself. A call through
/// a computed key counts as one that may.
fn calls_back_from_pass(
    db: &DbIndex,
    tree: &FlowTree,
    cache: &mut LuaInferCache,
    root: &LuaChunk,
    flow_id: FlowId,
) -> bool {
    if let Some(pass) = cache.tracked_get(|cache| &mut cache.passable_calls_cache, &flow_id) {
        return pass;
    }
    let frame = crate::db_index::derivation::open_frame();
    let mut pass = true;
    let mut current = flow_id;
    while pass
        && !current.0.is_multiple_of(STOP_EVERY)
        && let Some((link, antecedent)) = tree.single_link(current)
    {
        match link {
            FlowLink::Call => pass = call_passes(db, tree, cache, root, current),
            FlowLink::Other => break,
            _ => {}
        }
        current = antecedent;
    }
    cache.tracked_insert(
        |cache| &mut cache.passable_calls_cache,
        flow_id,
        pass,
        frame,
    );
    pass
}

fn call_passes(
    db: &DbIndex,
    tree: &FlowTree,
    cache: &mut LuaInferCache,
    root: &LuaChunk,
    flow_id: FlowId,
) -> bool {
    let Some(FlowNodeKind::Call(call_ptr)) = tree.get_flow_node(flow_id).map(|node| node.kind)
    else {
        return false;
    };
    let Some(call_expr) = tree.node_for_ptr(flow_id, &call_ptr, root) else {
        return false;
    };
    if let Some(LuaExpr::IndexExpr(callee)) = call_expr.get_prefix_expr()
        && matches!(callee.get_index_key(), Some(LuaIndexKey::Expr(_)))
    {
        return false;
    }
    let binds_metatable = call_expr
        .syntax()
        .parent()
        .and_then(LuaCallExprStat::cast)
        .is_some()
        && crate::compilation::analyzer::is_bound_setmetatable_call(
            db,
            cache.get_file_id(),
            &call_expr,
        );
    !binds_metatable && !call_returns_never(db, tree, cache, root, flow_id, &call_ptr)
}

/// Whether the names and paths `info` lists reach `var_ref_id`, whose
/// declaration `decl_name` names. A test of a path's root reaches the path only
/// by testing an equality.
pub(super) fn condition_reaches_var_ref<'a>(
    info: &ConditionNarrowingInfo,
    var_ref_id: &VarRefId,
    decl_name: impl FnOnce() -> Option<&'a str>,
) -> bool {
    let places = &info.places;
    match var_ref_id {
        VarRefId::VarRef(_) => decl_name().is_none_or(|name| places.name_str_can_be_narrowed(name)),
        VarRefId::SelfRef(_) => places.name_str_can_be_narrowed("self"),
        VarRefId::GlobalName(name, _) => places.name_can_be_narrowed(name),
        VarRefId::IndexRef(root, path) => {
            if places.index_path_can_be_narrowed(path) {
                return true;
            }
            if !info.tests_equality {
                return false;
            }
            match root {
                crate::VarRefRootId::Decl(_) => {
                    decl_name().is_none_or(|name| places.name_str_can_be_narrowed(name))
                }
                crate::VarRefRootId::SelfRef(_) => places.name_str_can_be_narrowed("self"),
                crate::VarRefRootId::Global(name, _) => places.name_can_be_narrowed(name),
                crate::VarRefRootId::Member(_) => path
                    .split('.')
                    .next()
                    .is_none_or(|head| places.name_str_can_be_narrowed(head)),
            }
        }
    }
}
