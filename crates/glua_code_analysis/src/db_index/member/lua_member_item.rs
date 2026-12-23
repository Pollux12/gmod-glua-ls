use std::{
    cell::Cell,
    collections::BTreeMap,
    sync::Arc,
};

use crate::{
    DbIndex, FileId, InferFailReason, LuaFunctionType, LuaSemanticDeclId, LuaType, TypeOps,
    db_index::{WorkspaceKind, WorkspaceResolutionKey, gmod_infer::GmodRealm},
    is_informative_type, is_table_assignment_merge_type, widen_literal_type_for_assignment,
};
use glua_parser::{BinaryOperator, LuaAssignStat, LuaAstNode, LuaExpr, LuaSyntaxNode, PathTrait};
use rowan::TextSize;
use rustc_hash::FxHashSet;

use super::{LuaMemberFeature, LuaMemberId, LuaMemberOwner};

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum LuaMemberIndexItem {
    One(LuaMemberId),
    Many(Box<[LuaMemberId]>),
}

const _: () = assert!(std::mem::size_of::<LuaMemberIndexItem>() == 24);

impl LuaMemberIndexItem {
    /// Keeps the ids `keep` accepts, a single one left as `One`, the shape a
    /// build files it in. Returns whether any id is left.
    pub(crate) fn retain_ids(&mut self, mut keep: impl FnMut(LuaMemberId) -> bool) -> bool {
        match self {
            Self::One(id) => keep(*id),
            Self::Many(ids) => {
                let mut kept = std::mem::take(ids).into_vec();
                kept.retain(|id| keep(*id));
                match kept.as_slice() {
                    [] => false,
                    [only] => {
                        *self = Self::One(*only);
                        true
                    }
                    _ => {
                        *ids = kept.into_boxed_slice();
                        true
                    }
                }
            }
        }
    }
}

/// Where a member is read from. Visibility takes the offset only through
/// [`Self::position`], which notes it: an answer that never took it holds at
/// every offset of the file with the same realm.
#[derive(Debug)]
pub(crate) struct CallerSite {
    file_id: FileId,
    position: TextSize,
    position_read: Cell<bool>,
}

impl CallerSite {
    pub(crate) fn new(file_id: FileId, position: TextSize) -> Self {
        Self {
            file_id,
            position,
            position_read: Cell::new(false),
        }
    }

    fn position(&self) -> TextSize {
        self.position_read.set(true);
        self.position
    }

    /// The realm at the site, which does not count as taking the offset.
    pub(crate) fn realm(&self, db: &DbIndex) -> GmodRealm {
        db.get_gmod_infer_index()
            .get_realm_at_offset(&self.file_id, self.position)
    }

    /// Whether visibility took the offset itself.
    pub(crate) fn position_read(&self) -> bool {
        self.position_read.get()
    }
}

impl LuaMemberIndexItem {
    pub fn resolve_type(&self, db: &DbIndex) -> Result<LuaType, InferFailReason> {
        resolve_member_type(db, self)
    }

    pub fn resolve_type_with_realm(
        &self,
        db: &DbIndex,
        caller_file_id: &FileId,
    ) -> Result<LuaType, InferFailReason> {
        resolve_member_type_with_realm(db, self, caller_file_id)
    }

    pub fn resolve_type_with_realm_at_offset(
        &self,
        db: &DbIndex,
        caller_file_id: &FileId,
        caller_position: TextSize,
    ) -> Result<LuaType, InferFailReason> {
        self.resolve_type_at_site(db, &CallerSite::new(*caller_file_id, caller_position))
    }

    /// Resolves only this item's ids at the site, without expanding owner/key history.
    pub(crate) fn resolve_type_with_realm_at_offset_exact(
        &self,
        db: &DbIndex,
        caller_file_id: &FileId,
        caller_position: TextSize,
    ) -> Result<LuaType, InferFailReason> {
        resolve_member_type_at_site_exact(
            db,
            self,
            &CallerSite::new(*caller_file_id, caller_position),
        )
    }

    pub(crate) fn resolve_type_at_site(
        &self,
        db: &DbIndex,
        site: &CallerSite,
    ) -> Result<LuaType, InferFailReason> {
        resolve_member_type_at_site(db, self, site)
    }

    pub(crate) fn has_resolved_type_at_site(
        &self,
        db: &DbIndex,
        site: &CallerSite,
    ) -> Result<(), InferFailReason> {
        has_resolved_member_type_at_site(db, self, site)
    }

    pub fn resolve_semantic_decl(&self, db: &DbIndex) -> Option<LuaSemanticDeclId> {
        resolve_member_semantic_id(db, self)
    }

    pub fn resolve_semantic_decl_with_realm(
        &self,
        db: &DbIndex,
        caller_file_id: &FileId,
    ) -> Option<LuaSemanticDeclId> {
        resolve_member_semantic_id_with_realm(db, self, caller_file_id)
    }

    pub fn resolve_semantic_decl_with_realm_at_offset(
        &self,
        db: &DbIndex,
        caller_file_id: &FileId,
        caller_position: TextSize,
    ) -> Option<LuaSemanticDeclId> {
        resolve_member_semantic_id_at_site(
            db,
            self,
            &CallerSite::new(*caller_file_id, caller_position),
        )
    }

    pub fn resolve_type_owner_member_id(&self, db: &DbIndex) -> Option<LuaMemberId> {
        resolve_type_owner_member_id(db, self)
    }

    pub fn is_one(&self) -> bool {
        matches!(self, LuaMemberIndexItem::One(_))
    }

    pub fn visible_member_ids_with_realm(
        &self,
        db: &DbIndex,
        caller_file_id: &FileId,
    ) -> Vec<LuaMemberId> {
        let member_ids = self.get_member_ids();
        let priority_tiers = get_member_id_priority_tiers(db, caller_file_id, &member_ids);
        select_member_ids_by_workspace_and_realm(
            db,
            caller_file_id,
            priority_tiers,
            infer_caller_file_realm(db, caller_file_id),
        )
    }

    pub fn visible_member_ids_with_realm_at_offset(
        &self,
        db: &DbIndex,
        caller_file_id: &FileId,
        caller_position: TextSize,
    ) -> Vec<LuaMemberId> {
        self.visible_member_ids_at_site(db, &CallerSite::new(*caller_file_id, caller_position))
    }

    pub(crate) fn visible_member_ids_at_site(
        &self,
        db: &DbIndex,
        site: &CallerSite,
    ) -> Vec<LuaMemberId> {
        self.visible_member_ids_at_site_in_realm(db, site, site.realm(db), false)
    }

    fn visible_member_ids_at_site_exact(
        &self,
        db: &DbIndex,
        site: &CallerSite,
    ) -> Vec<LuaMemberId> {
        self.visible_member_ids_at_site_in_realm(db, site, site.realm(db), true)
    }

    /// [`Self::visible_member_ids_at_site`] for a caller in `caller_realm`.
    fn visible_member_ids_at_site_in_realm(
        &self,
        db: &DbIndex,
        site: &CallerSite,
        caller_realm: GmodRealm,
        exact: bool,
    ) -> Vec<LuaMemberId> {
        if let LuaMemberIndexItem::One(member_id) = self {
            if let Some(visible_member_id) =
                visible_single_member_id_at_site(db, *member_id, site, caller_realm)
            {
                return vec![visible_member_id];
            }
        }

        // One borrowed candidate set for the whole query: every stage below
        // selects indices into it, so the ids are materialised once, in the
        // output, instead of once per stage.
        let member_ids = self.member_ids_slice();
        let caller_file_id = &site.file_id;
        let mut query = OffsetVisibilityQuery::new(db, site);
        let mut visible = query.visible_indices(member_ids);
        // `expanded` owns the history-expanded set only when the branch below
        // takes it; `base` borrows whichever candidate set is current.
        let expanded: Vec<LuaMemberId>;
        let mut base = member_ids;
        if !exact && (visible.is_empty() || query.should_expand_history(base, &visible)) {
            let historical = expand_member_ids_with_owner_key_history(db, base);
            if historical.as_slice() != base {
                visible = query.visible_indices(&historical);
                expanded = historical;
                base = &expanded;
            }
        }
        let priority_tiers =
            get_member_id_priority_tier_indices(db, caller_file_id, base, &visible);
        select_member_ids_by_workspace_and_realm_from_indices(
            db,
            caller_file_id,
            priority_tiers,
            base,
            caller_realm,
        )
    }

    pub fn visible_member_ids_with_realm_at_offset_from_history(
        &self,
        db: &DbIndex,
        caller_file_id: &FileId,
        caller_position: TextSize,
    ) -> Vec<LuaMemberId> {
        let site = CallerSite::new(*caller_file_id, caller_position);
        let member_ids = self.get_member_ids();
        let visible_member_ids = visible_member_ids_at_offset(db, &member_ids, &site);
        let priority_tiers = get_member_id_priority_tiers(db, caller_file_id, &visible_member_ids);
        select_member_ids_by_workspace_and_realm(db, caller_file_id, priority_tiers, site.realm(db))
    }

    /// Position-only visibility: the read offset and overwrite rules apply,
    /// but realm and workspace tiers do not. `resolve_member_item_with_realm`
    /// uses this to tell "every surviving writer sits after the read" apart
    /// from "the writers are absent to this caller's realm or workspace".
    pub(crate) fn visible_member_ids_at_position(
        &self,
        db: &DbIndex,
        site: &CallerSite,
    ) -> Vec<LuaMemberId> {
        visible_member_ids_at_offset(db, self.member_ids_slice(), site)
    }

    pub fn get_member_ids(&self) -> Vec<LuaMemberId> {
        self.member_ids_slice().to_vec()
    }

    /// The same ids borrowed: query paths that only filter and select should
    /// work on indices into this slice instead of cloning the vector.
    pub fn member_ids_slice(&self) -> &[LuaMemberId] {
        match self {
            LuaMemberIndexItem::One(member_id) => std::slice::from_ref(member_id),
            LuaMemberIndexItem::Many(member_ids) => member_ids,
        }
    }
}

fn visible_single_member_id_at_site(
    db: &DbIndex,
    member_id: LuaMemberId,
    site: &CallerSite,
    caller_realm: GmodRealm,
) -> Option<LuaMemberId> {
    if !member_visible_at_offset(db, member_id, site)
        || should_expand_function_assignment_history(db, &[member_id], site)
    {
        return None;
    }

    let module_index = db.get_module_index();
    if let Some(caller_workspace_id) = module_index.get_workspace_id(site.file_id) {
        let candidate_workspace_id = module_index
            .get_workspace_id(member_id.file_id)
            .unwrap_or(crate::WorkspaceId::MAIN);
        module_index.workspace_resolution_priority(caller_workspace_id, candidate_workspace_id)?;
    }

    if !db.get_emmyrc().gmod.enabled {
        return Some(member_id);
    }

    let member_realm = member_effective_realm(db.get_gmod_infer_index(), &member_id);
    if is_realm_compatible(caller_realm, member_realm) {
        Some(member_id)
    } else {
        None
    }
}

fn should_expand_function_assignment_history(
    db: &DbIndex,
    member_ids: &[LuaMemberId],
    site: &CallerSite,
) -> bool {
    member_ids.iter().copied().any(|member_id| {
        is_function_scoped_assignment_file_define(db, member_id)
            && !member_assignment_shares_enclosing_function(db, member_id, site)
    })
}

fn is_function_scoped_assignment_file_define(db: &DbIndex, member_id: LuaMemberId) -> bool {
    let Some(member) = db.get_member_index().get_member(&member_id) else {
        return false;
    };
    member.get_feature().is_file_define()
        && member.get_syntax_id().get_kind() == glua_parser::LuaSyntaxKind::IndexExpr
        && db
            .get_member_index()
            .member_function_scope_range(member_id)
            .is_some()
}

fn member_assignment_shares_enclosing_function(
    db: &DbIndex,
    member_id: LuaMemberId,
    site: &CallerSite,
) -> bool {
    if member_id.file_id != site.file_id {
        return false;
    }

    let member_function = db.get_member_index().member_function_scope_range(member_id);
    let caller_function = db
        .get_member_index()
        .enclosing_function_scope_range(site.file_id, site.position());

    member_function.is_some() && member_function == caller_function
}

fn visible_member_ids_at_offset(
    db: &DbIndex,
    member_ids: &[LuaMemberId],
    site: &CallerSite,
) -> Vec<LuaMemberId> {
    let visible = member_ids
        .iter()
        .copied()
        .filter(|member_id| member_visible_at_offset(db, *member_id, site))
        .collect();
    drop_overwritten_writers(db, visible)
}

/// A plain top-level write, `x.y = v` outside any function and any branch,
/// replaces whatever the same file wrote to the slot before it, so a reader
/// who sees that write does not see those earlier writers.
fn drop_overwritten_writers(db: &DbIndex, visible: Vec<LuaMemberId>) -> Vec<LuaMemberId> {
    let overwriters = visible
        .iter()
        .copied()
        .filter(|member_id| is_top_level_overwriting_assignment(db, *member_id))
        .collect::<Vec<_>>();
    if overwriters.is_empty() {
        return visible;
    }
    visible
        .into_iter()
        .filter(|member_id| {
            !db.get_member_index()
                .get_member(member_id)
                .is_some_and(|member| member.get_feature().is_file_define())
                || !overwriters.iter().any(|overwriter| {
                    overwriter.file_id == member_id.file_id
                        && member_id.get_position() < overwriter.get_position()
                })
        })
        .collect()
}

fn is_top_level_overwriting_assignment(db: &DbIndex, member_id: LuaMemberId) -> bool {
    let member_index = db.get_member_index();
    let Some(member) = member_index.get_member(&member_id) else {
        return false;
    };
    member.get_feature().is_file_define()
        && member.get_syntax_id().get_kind() == glua_parser::LuaSyntaxKind::IndexExpr
        && !matches!(member.get_key(), super::LuaMemberKey::ExprType(_))
        && member_index
            .member_function_scope_range(member_id)
            .is_none()
        && !member_index.is_non_overwriting_assignment_member(member_id)
}

fn expand_member_ids_with_owner_key_history(
    db: &DbIndex,
    member_ids: &[LuaMemberId],
) -> Vec<LuaMemberId> {
    let mut expanded = Vec::new();
    let mut seen = FxHashSet::default();
    let mut expanded_slots = Vec::new();
    let member_index = db.get_member_index();

    for member_id in member_ids.iter().copied() {
        push_unique_member_id(&mut expanded, &mut seen, member_id);

        let Some(member) = member_index.get_member(&member_id) else {
            continue;
        };
        let Some(owner) = member_index.get_current_owner(&member_id) else {
            continue;
        };

        let slot = (owner, member.get_key());
        if expanded_slots.contains(&slot) {
            continue;
        }
        expanded_slots.push(slot);

        for historical_member in member_index.get_current_owner_members_for_key(slot.0, slot.1) {
            push_unique_member_id(&mut expanded, &mut seen, historical_member.get_id());
        }
    }

    expanded
}

fn push_unique_member_id(
    member_ids: &mut Vec<LuaMemberId>,
    seen: &mut FxHashSet<LuaMemberId>,
    member_id: LuaMemberId,
) {
    if seen.insert(member_id) {
        member_ids.push(member_id);
    }
}

/// Per-query state for the offset visibility filter: the caller site plus
/// the caller file's red root, fetched at most once and shared by every
/// member the filter probes instead of rebuilt per member.
struct OffsetVisibilityQuery<'a> {
    db: &'a DbIndex,
    site: &'a CallerSite,
    caller_root: Option<LuaSyntaxNode>,
    caller_root_fetched: bool,
}

impl<'a> OffsetVisibilityQuery<'a> {
    fn new(db: &'a DbIndex, site: &'a CallerSite) -> Self {
        Self {
            db,
            site,
            caller_root: None,
            caller_root_fetched: false,
        }
    }

    /// Indices into `member_ids` that are visible at the caller position: the
    /// offset filter plus the overwritten-writer drop, in a single pass that
    /// never materialises an id vector of its own.
    fn visible_indices(&mut self, member_ids: &[LuaMemberId]) -> Vec<usize> {
        let db = self.db;
        let site = self.site;
        let mut visible = Vec::new();
        for (index, member_id) in member_ids.iter().enumerate() {
            let caller_root = if member_id.file_id == site.file_id {
                self.caller_root()
            } else {
                None
            };
            if member_visible_at_offset_with_root(db, *member_id, site, caller_root) {
                visible.push(index);
            }
        }
        drop_overwritten_writer_indices(db, member_ids, &mut visible);
        self.drop_later_method_decl_indices(member_ids, &mut visible);
        visible
    }

    /// Drops the `function x.y()` definitions the caller's file makes after the
    /// caller in the same execution region, which have not run yet there,
    /// when another definition before or outside the caller remains to name
    /// what the access reads.
    fn drop_later_method_decl_indices(&self, member_ids: &[LuaMemberId], visible: &mut Vec<usize>) {
        let db = self.db;
        let site = self.site;
        let member_index = db.get_member_index();
        let not_yet_run = |member_id: &LuaMemberId| {
            member_id.file_id == site.file_id
                && member_index.get_member(member_id).is_some_and(|member| {
                    matches!(member.get_feature(), LuaMemberFeature::FileMethodDecl)
                        && member.get_range().start() > site.position()
                })
                && same_file_define_shares_execution_region(
                    db,
                    *member_id,
                    &site.file_id,
                    site.position(),
                )
        };
        let at_site = |member_id: &LuaMemberId| {
            member_id.file_id == site.file_id
                && member_index
                    .get_member(member_id)
                    .is_some_and(|member| member.get_range().contains(site.position()))
        };
        let has_prior_or_external = visible.iter().any(|&index| {
            let member_id = &member_ids[index];
            !not_yet_run(member_id) && !at_site(member_id)
        });
        if has_prior_or_external {
            visible.retain(|&index| !not_yet_run(&member_ids[index]));
        }
    }

    /// Whether any visible member is a function-scoped assignment the caller
    /// does not share its enclosing function with, in which case the owner-key
    /// history must be consulted too. Same predicate as
    /// `should_expand_function_assignment_history`, over selected indices.
    fn should_expand_history(&self, member_ids: &[LuaMemberId], visible: &[usize]) -> bool {
        let db = self.db;
        visible
            .iter()
            .map(|&index| member_ids[index])
            .any(|member_id| {
                is_function_scoped_assignment_file_define(db, member_id)
                    && !member_assignment_shares_enclosing_function(db, member_id, self.site)
            })
    }

    /// The caller file's red root, fetched at most once per query. Only
    /// same-file members reach the enclosing-assignment probe that needs it,
    /// and the probe reads the statement it inspects.
    fn caller_root(&mut self) -> Option<&LuaSyntaxNode> {
        if !self.caller_root_fetched {
            self.caller_root_fetched = true;
            self.caller_root = crate::db_index::derivation::untracked(|| {
                self.db
                    .get_vfs()
                    .get_syntax_tree(&self.site.file_id)
                    .map(|tree| tree.get_red_root())
            });
        }
        self.caller_root.as_ref()
    }
}

/// Index analogue of `drop_overwritten_writers`: drops the visible entries a
/// plain top-level write in the same file overwrote, without materialising an
/// id vector.
fn drop_overwritten_writer_indices(
    db: &DbIndex,
    member_ids: &[LuaMemberId],
    visible: &mut Vec<usize>,
) {
    let mut overwriters = Vec::new();
    for &index in visible.iter() {
        let member_id = member_ids[index];
        if is_top_level_overwriting_assignment(db, member_id) {
            overwriters.push((member_id.file_id, member_id.get_position()));
        }
    }
    if overwriters.is_empty() {
        return;
    }
    let member_index = db.get_member_index();
    visible.retain(|index| {
        let member_id = &member_ids[*index];
        !member_index
            .get_member(member_id)
            .is_some_and(|member| member.get_feature().is_file_define())
            || !overwriters.iter().any(|(file_id, position)| {
                *file_id == member_id.file_id && member_id.get_position() < *position
            })
    });
}

fn member_visible_at_offset(db: &DbIndex, member_id: LuaMemberId, site: &CallerSite) -> bool {
    member_visible_at_offset_with_root(db, member_id, site, None)
}

fn member_visible_at_offset_with_root(
    db: &DbIndex,
    member_id: LuaMemberId,
    site: &CallerSite,
    caller_root: Option<&LuaSyntaxNode>,
) -> bool {
    let Some(member) = db.get_member_index().get_member(&member_id) else {
        return false;
    };
    if member_id.file_id != site.file_id || !member.get_feature().is_file_define() {
        return true;
    }
    if !member.get_key().is_name() {
        return true;
    }

    let caller_position = site.position();
    let member_range = member.get_range();
    if member_range.contains(caller_position) {
        return true;
    }
    if member_range.start() > caller_position {
        return !same_file_define_shares_execution_region(
            db,
            member_id,
            &site.file_id,
            caller_position,
        );
    }

    !member_hidden_by_enclosing_assignment_with_root(db, member_id, caller_position, caller_root)
}

fn same_file_define_shares_execution_region(
    db: &DbIndex,
    member_id: LuaMemberId,
    caller_file_id: &FileId,
    caller_position: TextSize,
) -> bool {
    if member_id.file_id != *caller_file_id {
        return false;
    }

    let member_index = db.get_member_index();
    let member_function = member_index
        .member_function_scope_range(member_id)
        .or_else(|| {
            member_index.enclosing_function_scope_range(member_id.file_id, member_id.get_position())
        });
    let caller_function =
        member_index.enclosing_function_scope_range(*caller_file_id, caller_position);

    member_function == caller_function
}

fn member_hidden_by_enclosing_assignment_with_root(
    db: &DbIndex,
    member_id: LuaMemberId,
    caller_position: TextSize,
    caller_root: Option<&LuaSyntaxNode>,
) -> bool {
    let Some(member) = db.get_member_index().get_member(&member_id) else {
        return false;
    };
    let member_range = member.get_range();
    // The assignment enclosing the member lies in the member's top-level
    // statement, which is all the probe reads.
    let Some(tree) = db
        .get_vfs()
        .syntax_tree_around(&member_id.file_id, member_range)
    else {
        return false;
    };
    // The caller file's root, shared across every member one query probes:
    // the probe only runs for same-file members (see
    // `member_visible_at_offset_with_root`), so it covers this member.
    let fetched_root = caller_root.is_none().then(|| tree.get_red_root());
    let Some(root) = caller_root.or(fetched_root.as_ref()) else {
        return false;
    };
    // By syntax id, not by offset: `token_at_offset` rescans the siblings at
    // every level it descends, and this lookup is memoised.
    let Some(member_node) = member_id.get_syntax_id().to_node_from_root(root) else {
        return false;
    };

    member_node
        .ancestors()
        .find_map(LuaAssignStat::cast)
        .is_some_and(|assign_stat| {
            assign_stat.get_range().contains(caller_position)
                && !member_range.contains(caller_position)
                && !assignment_rhs_self_coalesces_member(
                    &assign_stat,
                    member_range,
                    caller_position,
                )
        })
}

fn assignment_rhs_self_coalesces_member(
    assign_stat: &LuaAssignStat,
    member_range: rowan::TextRange,
    caller_position: TextSize,
) -> bool {
    let (vars, exprs) = assign_stat.get_var_and_expr_list();
    for (idx, var) in vars.iter().enumerate() {
        if var.get_range() != member_range {
            continue;
        }

        let Some(expr) = exprs.get(idx) else {
            return false;
        };
        let LuaExpr::BinaryExpr(binary_expr) = expr else {
            return false;
        };
        if binary_expr
            .get_op_token()
            .is_none_or(|token| token.get_op() != BinaryOperator::OpOr)
        {
            return false;
        }

        let Some((left_expr, _)) = binary_expr.get_exprs() else {
            return false;
        };
        if !left_expr.get_range().contains(caller_position) {
            return false;
        }

        return expr_access_path(&var.to_expr()) == expr_access_path(&left_expr);
    }

    false
}

fn expr_access_path(expr: &LuaExpr) -> Option<smol_str::SmolStr> {
    match expr {
        LuaExpr::NameExpr(name_expr) => name_expr.get_access_path(),
        LuaExpr::IndexExpr(index_expr) => index_expr.get_access_path(),
        _ => None,
    }
}

/// A table literal that is the table a class-annotated path was declared with
/// reads as that class: `X.k = X.k or {}` in a second file hands back the very
/// table the first file annotated, so the two are one type, not `C|table`.
fn class_table_as_class(db: &DbIndex, typ: &LuaType) -> LuaType {
    let LuaType::TableConst(range) = typ else {
        return typ.clone();
    };
    match db
        .get_member_index()
        .canonical_owner(LuaMemberOwner::Element(range.clone()))
        .get_type_id()
    {
        Some(class) => LuaType::Ref(class.clone()),
        None => typ.clone(),
    }
}

/// Whether this writer spells the table it assigns, `x.y = {...}`, rather
/// than naming one that already exists. Spelled literals are one runtime table
/// however many files spell it, so they merge; a reference is a candidate of
/// its own, and two writers naming different tables are a conflict to keep.
fn writer_spells_table(db: &DbIndex, member_id: LuaMemberId, typ: &LuaType) -> bool {
    match typ {
        LuaType::TableConst(range) => {
            (range.file_id == member_id.file_id && range.value.start() >= member_id.get_position())
                || db
                    .get_member_index()
                    .is_non_overwriting_assignment_member(member_id)
        }
        LuaType::MergedTable(merged) => merged
            .get_types()
            .iter()
            .all(|typ| writer_spells_table(db, member_id, typ)),
        LuaType::Union(union) => union
            .types()
            .all(|typ| typ.is_nil() || writer_spells_table(db, member_id, typ)),
        LuaType::MultiLineUnion(multi) => multi
            .get_unions()
            .iter()
            .all(|(typ, _)| typ.is_nil() || writer_spells_table(db, member_id, typ)),
        _ => true,
    }
}

/// Whether `member` is a declaration in feature only: synthesized existence
/// markers such as an unforced `AccessorFunc` backing field record that the
/// field exists, but their uninformative inferred cache declares no type.
/// They must neither exercise declaration authority over writers nor
/// contribute `any` to a member union. Doc caches and informative inferred
/// ones (module path segments) are real decls; inferred writes on a
/// `FileDefine` are evidence too, so only file-level decls qualify.
fn member_is_placeholder_decl(db: &DbIndex, member: &crate::LuaMember) -> bool {
    member.get_feature().is_file_decl()
        && db
            .get_type_index()
            .get_type_cache(&member.get_id().into())
            .is_some_and(|cache| cache.is_infer() && !is_informative_type(cache.as_type()))
}

/// `members` with their type caches. A writer the analysis has not typed
/// yet holds the read until the run skips untyped writers; from then on it
/// is left out while another writer has a type.
fn typed_members<'a>(
    db: &'a DbIndex,
    members: impl IntoIterator<Item = &'a crate::LuaMember>,
) -> Result<Vec<(&'a crate::LuaMember, &'a crate::LuaTypeCache)>, InferFailReason> {
    let mut typed = Vec::new();
    let mut untyped = None;
    for member in members {
        match db.get_type_index().get_type_cache(&member.get_id().into()) {
            Some(cache) => typed.push((member, cache)),
            None => {
                untyped.get_or_insert(member.get_id());
            }
        }
    }
    match untyped {
        Some(member_id) if !untyped_writers_are_skipped(db, typed.is_empty()) => {
            Err(InferFailReason::UnResolveMemberType(member_id))
        }
        _ => Ok(typed),
    }
}

/// Whether a slot's untyped writers are left out. While others have a type
/// they are from the stage that skips them; when none has, they hold no value
/// yet only until the run closes, so writers on a cycle through the slot
/// settle from nothing and a writer that never lands still reads as a floor.
fn untyped_writers_are_skipped(db: &DbIndex, none_typed: bool) -> bool {
    use crate::db_index::derivation::StageRule;
    db.stage_rule_holds(StageRule::SkipUntypedWriters)
        && !(none_typed && db.stage_rule_holds(StageRule::FloorUnsettled))
}

fn resolve_member_type(
    db: &DbIndex,
    member_item: &LuaMemberIndexItem,
) -> Result<LuaType, InferFailReason> {
    match member_item {
        LuaMemberIndexItem::One(member_id) => {
            let member_type_cache = db.get_type_index().get_type_cache(&(*member_id).into());
            match member_type_cache {
                Some(cache) => Ok(cache.as_type().clone()),
                None if untyped_writers_are_skipped(db, true) => Ok(LuaType::Never),
                None => Err(InferFailReason::UnResolveMemberType(*member_id)),
            }
        }
        LuaMemberIndexItem::Many(member_ids) => {
            let mut resolve_state = MemberTypeResolveState::All;
            let mut members = vec![];
            for member_id in member_ids {
                if let Some(member) = db.get_member_index().get_member(member_id) {
                    members.push(member);
                } else {
                    return Err(InferFailReason::None);
                }
            }
            // No member contributes to the union below, so the accumulator seed
            // would escape as the result. Pin it to `Unknown` explicitly.
            if members.is_empty() {
                return Ok(LuaType::Unknown);
            }
            let all_file_defines = members
                .iter()
                .all(|member| member.get_feature().is_file_define());
            let should_prefer_doc_file_defines = all_file_defines
                && members.iter().any(|member| {
                    db.get_type_index()
                        .get_type_cache(&member.get_id().into())
                        .is_some_and(|cache| cache.is_doc())
                });
            let should_widen_file_defines =
                !should_prefer_doc_file_defines && members.len() > 1 && all_file_defines;
            let all_non_overwriting_assignment_file_defines = all_file_defines
                && members.iter().all(|member| {
                    db.get_member_index()
                        .is_non_overwriting_assignment_member(member.get_id())
                });
            for member in &members {
                if !db
                    .get_file_emmyrc(member.get_id().file_id)
                    .strict
                    .meta_override_file_define
                {
                    continue;
                }
                let feature = member.get_feature();
                if feature.is_meta_decl() {
                    resolve_state = MemberTypeResolveState::Meta;
                    break;
                } else if feature.is_file_decl() && !member_is_placeholder_decl(db, member) {
                    resolve_state = MemberTypeResolveState::FileDecl;
                }
            }

            match resolve_state {
                MemberTypeResolveState::All => {
                    let mut collected_types = Vec::new();
                    // Decl members whose cache is an uninformative inference
                    // are existence markers, not type evidence: an unforced
                    // `AccessorFunc` backing field declares that the field
                    // exists, not that it is `any`. Deferred so they neither
                    // absorb concrete writes in the union nor veto a table
                    // merge; they only answer when nothing else does.
                    let mut deferred_placeholder_types = Vec::new();
                    let mut all_are_table_merges = true;
                    for (member, member_type_cache) in typed_members(db, members.iter().copied())? {
                        if should_prefer_doc_file_defines && !member_type_cache.is_doc() {
                            continue;
                        }

                        let member_type = class_table_as_class(db, member_type_cache.as_type());
                        if member_is_placeholder_decl(db, member) {
                            deferred_placeholder_types.push(member_type);
                            continue;
                        }
                        if !is_table_assignment_merge_type(&member_type)
                            || !writer_spells_table(db, member.get_id(), &member_type)
                        {
                            all_are_table_merges = false;
                        }
                        let member_type = if should_widen_file_defines {
                            widen_literal_type_for_assignment(&member_type)
                        } else {
                            member_type
                        };
                        collected_types.push(member_type);
                    }
                    if collected_types.is_empty() {
                        collected_types = deferred_placeholder_types;
                        all_are_table_merges = false;
                    }

                    // Whether a writer is worth keeping is not decided here: a
                    // sibling still sitting at `unknown` is one the analysis has
                    // not reached yet, not one that carries nothing, and reading
                    // this slot before and after it lands would then answer
                    // differently for the same source.
                    let mut typ = if all_are_table_merges && !collected_types.is_empty() {
                        crate::merge_table_assignment_types(collected_types)
                    } else {
                        TypeOps::union_all(db, collected_types)
                    };

                    if let Some(adapters) =
                        build_generic_arity_adapters_for_overrides(db, &typ, &members)
                    {
                        let base_typ = prune_non_generic_callables_for_adapter_merge(db, &typ);
                        typ = TypeOps::Union.apply(db, &base_typ, &adapters);
                    }
                    if all_non_overwriting_assignment_file_defines
                        && !should_prefer_doc_file_defines
                    {
                        typ = crate::prune_redundant_guarded_table_bootstrap_type(db, typ);
                    }
                    Ok(typ)
                }
                MemberTypeResolveState::Meta => {
                    let meta_decls = members
                        .iter()
                        .copied()
                        .filter(|member| member.get_feature().is_meta_decl());
                    let collected_types = typed_members(db, meta_decls)?
                        .into_iter()
                        .map(|(_, member_type_cache)| member_type_cache.as_type().clone())
                        .collect();
                    let mut typ = TypeOps::union_all(db, collected_types);
                    if let Some(adapters) =
                        build_generic_arity_adapters_for_overrides(db, &typ, &members)
                    {
                        let base_typ = prune_non_generic_callables_for_adapter_merge(db, &typ);
                        typ = TypeOps::Union.apply(db, &base_typ, &adapters);
                    }

                    Ok(typ)
                }
                MemberTypeResolveState::FileDecl => {
                    let file_decls = members.iter().copied().filter(|member| {
                        member.get_feature().is_file_decl()
                            && !member_is_placeholder_decl(db, member)
                    });
                    let collected_types = typed_members(db, file_decls)?
                        .into_iter()
                        .map(|(_, member_type_cache)| member_type_cache.as_type().clone())
                        .collect();
                    let mut typ = TypeOps::union_all(db, collected_types);
                    if let Some(adapters) =
                        build_generic_arity_adapters_for_overrides(db, &typ, &members)
                    {
                        let base_typ = prune_non_generic_callables_for_adapter_merge(db, &typ);
                        typ = TypeOps::Union.apply(db, &base_typ, &adapters);
                    }
                    Ok(typ)
                }
            }
        }
    }
}

#[derive(Debug, Clone, Copy, Default)]
struct OverrideCallableShape {
    max_required_params: usize,
    has_variadic: bool,
    callable_member_count: usize,
    has_non_generic_callable: bool,
}

fn build_generic_arity_adapters_for_overrides(
    db: &DbIndex,
    typ: &LuaType,
    members: &[&crate::LuaMember],
) -> Option<LuaType> {
    let override_shape = collect_override_callable_shape(db, members);
    if override_shape.callable_member_count < 2 || !override_shape.has_non_generic_callable {
        return None;
    }
    if override_shape.max_required_params == 0 && !override_shape.has_variadic {
        return None;
    }

    let generic_callables = extract_generic_callables(db, typ);
    if generic_callables.is_empty() {
        return None;
    }

    let adapters = generic_callables
        .into_iter()
        .filter_map(|generic_callable| {
            if !override_shape.has_variadic
                && override_shape.max_required_params <= generic_callable.get_params().len()
            {
                return None;
            }

            let mut params = generic_callable.get_params().to_vec();
            while params.len() < override_shape.max_required_params {
                params.push(("__override_extra".to_string(), Some(LuaType::Any)));
            }

            Some(LuaType::DocFunction(Arc::new(LuaFunctionType::new(
                generic_callable.get_async_state(),
                generic_callable.is_colon_define(),
                generic_callable.is_variadic() || override_shape.has_variadic,
                params,
                generic_callable.get_ret().clone(),
            ))))
        })
        .collect::<Vec<_>>();

    if adapters.is_empty() {
        None
    } else {
        Some(LuaType::from_vec(adapters))
    }
}

fn collect_override_callable_shape(
    db: &DbIndex,
    members: &[&crate::LuaMember],
) -> OverrideCallableShape {
    fn type_has_callable(typ: &LuaType) -> bool {
        match typ {
            LuaType::DocFunction(_) | LuaType::Signature(_) => true,
            LuaType::Union(union_type) => union_type.types().any(type_has_callable),
            _ => false,
        }
    }

    fn type_has_non_generic_callable(db: &DbIndex, typ: &LuaType) -> bool {
        match typ {
            LuaType::DocFunction(function_type) => !function_type.contain_tpl(),
            LuaType::Signature(signature_id) => db
                .get_signature_index()
                .get(signature_id)
                .is_some_and(|signature| {
                    !signature.is_generic()
                        && !signature.has_special_call_params()
                        && !signature.to_doc_func_type().contain_tpl()
                }),
            LuaType::Union(union_type) => union_type
                .types()
                .any(|union_member| type_has_non_generic_callable(db, union_member)),
            _ => false,
        }
    }

    fn collect_from_type(db: &DbIndex, typ: &LuaType, shape: &mut OverrideCallableShape) {
        match typ {
            LuaType::DocFunction(function_type) => {
                if function_type.is_variadic() {
                    shape.has_variadic = true;
                } else {
                    shape.max_required_params = shape
                        .max_required_params
                        .max(function_type.get_params().len());
                }
            }
            LuaType::Signature(signature_id) => {
                if let Some(signature) = db.get_signature_index().get_declared(signature_id) {
                    if signature.is_vararg {
                        shape.has_variadic = true;
                    } else {
                        shape.max_required_params = shape
                            .max_required_params
                            .max(signature.get_type_params().len());
                    }
                }
            }
            LuaType::Union(union_type) => {
                for union_member in union_type.types() {
                    collect_from_type(db, union_member, shape);
                }
            }
            _ => {}
        }
    }

    let mut shape = OverrideCallableShape::default();
    for member in members {
        let feature = member.get_feature();
        if !feature.is_file_decl() && !feature.is_file_define() {
            continue;
        }
        let Some(cache) = db.get_type_index().get_type_cache(&member.get_id().into()) else {
            continue;
        };
        let member_type = cache.as_type();
        if type_has_callable(member_type) {
            shape.callable_member_count += 1;
        }
        if type_has_non_generic_callable(db, member_type) {
            shape.has_non_generic_callable = true;
        }
        collect_from_type(db, member_type, &mut shape);
    }
    shape
}

fn extract_generic_callables(db: &DbIndex, typ: &LuaType) -> Vec<Arc<LuaFunctionType>> {
    fn collect(db: &DbIndex, typ: &LuaType, out: &mut Vec<Arc<LuaFunctionType>>) {
        match typ {
            LuaType::DocFunction(function_type) => {
                if function_type.contain_tpl() {
                    out.push(function_type.clone());
                }
            }
            LuaType::Signature(signature_id) => {
                if let Some(signature) = db.get_signature_index().get(signature_id) {
                    let function_type = Arc::new(
                        LuaFunctionType::new(
                            signature.async_state,
                            signature.is_colon_define,
                            signature.is_vararg,
                            signature.get_type_params(),
                            signature.get_return_type(),
                        )
                        .with_optional_params(signature.get_param_optional_flags()),
                    );
                    if signature.is_generic()
                        || signature.has_special_call_params()
                        || function_type.contain_tpl()
                    {
                        out.push(function_type);
                    }
                }
            }
            LuaType::Union(union_type) => {
                for union_member in union_type.types() {
                    collect(db, union_member, out);
                }
            }
            _ => {}
        }
    }

    let mut callables = Vec::new();
    collect(db, typ, &mut callables);
    callables
}

fn prune_non_generic_callables_for_adapter_merge(db: &DbIndex, typ: &LuaType) -> LuaType {
    fn is_generic_callable(db: &DbIndex, typ: &LuaType) -> bool {
        match typ {
            LuaType::DocFunction(function_type) => function_type.contain_tpl(),
            LuaType::Signature(signature_id) => db
                .get_signature_index()
                .get(signature_id)
                .is_some_and(|signature| {
                    signature.is_generic()
                        || signature.has_special_call_params()
                        || signature.to_doc_func_type().contain_tpl()
                }),
            _ => false,
        }
    }

    match typ {
        LuaType::Union(union_type) => {
            let pruned_members = union_type
                .types()
                .filter(|union_member| {
                    if matches!(
                        union_member,
                        LuaType::DocFunction(_) | LuaType::Signature(_)
                    ) {
                        is_generic_callable(db, union_member)
                    } else {
                        true
                    }
                })
                .cloned()
                .collect::<Vec<_>>();
            if pruned_members.is_empty() {
                typ.clone()
            } else {
                LuaType::from_vec(pruned_members)
            }
        }
        _ => typ.clone(),
    }
}

fn resolve_member_type_with_realm(
    db: &DbIndex,
    member_item: &LuaMemberIndexItem,
    caller_file_id: &FileId,
) -> Result<LuaType, InferFailReason> {
    let visible_member_ids = member_item.visible_member_ids_with_realm(db, caller_file_id);
    if visible_member_ids.is_empty() {
        return resolve_member_type(db, &LuaMemberIndexItem::Many(Box::new([])));
    }

    resolve_member_type(db, &member_item_from_ids(visible_member_ids))
}

fn resolve_member_type_at_site(
    db: &DbIndex,
    member_item: &LuaMemberIndexItem,
    site: &CallerSite,
) -> Result<LuaType, InferFailReason> {
    resolve_member_type_at_site_impl(db, member_item, site, false)
}

fn resolve_member_type_at_site_exact(
    db: &DbIndex,
    member_item: &LuaMemberIndexItem,
    site: &CallerSite,
) -> Result<LuaType, InferFailReason> {
    resolve_member_type_at_site_impl(db, member_item, site, true)
}

fn resolve_member_type_at_site_impl(
    db: &DbIndex,
    member_item: &LuaMemberIndexItem,
    site: &CallerSite,
    exact: bool,
) -> Result<LuaType, InferFailReason> {
    if let LuaMemberIndexItem::One(member_id) = member_item {
        if let Some(visible_member_id) =
            visible_single_member_id_at_site(db, *member_id, site, site.realm(db))
        {
            return match db
                .get_type_index()
                .get_type_cache(&visible_member_id.into())
            {
                Some(cache) => Ok(cache.as_type().clone()),
                None => Err(InferFailReason::UnResolveMemberType(visible_member_id)),
            };
        }
    }
    let visible_member_ids = if exact {
        member_item.visible_member_ids_at_site_exact(db, site)
    } else {
        member_item.visible_member_ids_at_site(db, site)
    };
    if visible_member_ids.is_empty() {
        return resolve_member_type(db, &LuaMemberIndexItem::Many(Box::new([])));
    }

    resolve_member_type(db, &member_item_from_ids(visible_member_ids))
}

fn has_typed_members<'a>(
    db: &'a DbIndex,
    members: impl IntoIterator<Item = &'a crate::LuaMember>,
) -> Result<(), InferFailReason> {
    let mut any_typed = false;
    let mut untyped = None;
    for member in members {
        if db
            .get_type_index()
            .get_type_cache(&member.get_id().into())
            .is_some()
        {
            any_typed = true;
        } else {
            untyped.get_or_insert(member.get_id());
        }
    }
    match untyped {
        Some(member_id)
            if !any_typed
                || !db.stage_rule_holds(
                    crate::db_index::derivation::StageRule::SkipUntypedWriters,
                ) =>
        {
            Err(InferFailReason::UnResolveMemberType(member_id))
        }
        _ => Ok(()),
    }
}

fn has_resolved_member_type_at_site(
    db: &DbIndex,
    member_item: &LuaMemberIndexItem,
    site: &CallerSite,
) -> Result<(), InferFailReason> {
    if let LuaMemberIndexItem::One(member_id) = member_item {
        if let Some(visible_member_id) =
            visible_single_member_id_at_site(db, *member_id, site, site.realm(db))
        {
            return match db
                .get_type_index()
                .get_type_cache(&visible_member_id.into())
            {
                Some(_) => Ok(()),
                None => Err(InferFailReason::UnResolveMemberType(visible_member_id)),
            };
        }
    }
    let visible_member_ids = member_item.visible_member_ids_at_site(db, site);
    match visible_member_ids.as_slice() {
        [] => Ok(()),
        [member_id] => match db.get_type_index().get_type_cache(&(*member_id).into()) {
            Some(_) => Ok(()),
            None => Err(InferFailReason::UnResolveMemberType(*member_id)),
        },
        member_ids => {
            let mut members = Vec::with_capacity(member_ids.len());
            for member_id in member_ids {
                if let Some(member) = db.get_member_index().get_member(member_id) {
                    members.push(member);
                } else {
                    return Err(InferFailReason::None);
                }
            }
            let mut resolve_state = MemberTypeResolveState::All;
            for member in &members {
                if !db
                    .get_file_emmyrc(member.get_id().file_id)
                    .strict
                    .meta_override_file_define
                {
                    continue;
                }
                let feature = member.get_feature();
                if feature.is_meta_decl() {
                    resolve_state = MemberTypeResolveState::Meta;
                    break;
                } else if feature.is_file_decl() && !member_is_placeholder_decl(db, member) {
                    resolve_state = MemberTypeResolveState::FileDecl;
                }
            }
            match resolve_state {
                MemberTypeResolveState::All => has_typed_members(db, members),
                MemberTypeResolveState::Meta => has_typed_members(
                    db,
                    members
                        .into_iter()
                        .filter(|member| member.get_feature().is_meta_decl()),
                ),
                MemberTypeResolveState::FileDecl => has_typed_members(
                    db,
                    members.into_iter().filter(|member| {
                        member.get_feature().is_file_decl()
                            && !member_is_placeholder_decl(db, member)
                    }),
                ),
            }
        }
    }
}

fn resolve_member_semantic_id_with_realm(
    db: &DbIndex,
    member_item: &LuaMemberIndexItem,
    caller_file_id: &FileId,
) -> Option<LuaSemanticDeclId> {
    let visible_member_ids = member_item.visible_member_ids_with_realm(db, caller_file_id);

    resolve_member_semantic_id(db, &member_item_from_ids(visible_member_ids))
}

/// The declaration an access at `site` names. One defined only for another
/// realm is still what the access names: the realm misuse is a diagnostic's
/// to report, so it is the fallback when the caller's realm sees none.
fn resolve_member_semantic_id_at_site(
    db: &DbIndex,
    member_item: &LuaMemberIndexItem,
    site: &CallerSite,
) -> Option<LuaSemanticDeclId> {
    let mut visible_member_ids = member_item.visible_member_ids_at_site(db, site);
    if visible_member_ids.is_empty() {
        visible_member_ids =
            member_item.visible_member_ids_at_site_in_realm(db, site, GmodRealm::Unknown, false);
    }

    resolve_member_semantic_id(db, &member_item_from_ids(visible_member_ids))
}

fn infer_caller_file_realm(db: &DbIndex, caller_file_id: &FileId) -> GmodRealm {
    db.get_gmod_infer_index()
        .get_realm_file_metadata(caller_file_id)
        .map(|metadata| metadata.inferred_realm)
        .unwrap_or(GmodRealm::Unknown)
}

/// Index analogue of `get_member_id_priority_tiers`: groups the selected
/// indices by workspace resolution tier without cloning any id.
fn get_member_id_priority_tier_indices(
    db: &DbIndex,
    caller_file_id: &FileId,
    member_ids: &[LuaMemberId],
    visible: &[usize],
) -> Vec<(WorkspaceResolutionKey, Vec<usize>)> {
    let module_index = db.get_module_index();
    let Some(caller_workspace_id) = module_index.get_workspace_id(*caller_file_id) else {
        return vec![(
            WorkspaceResolutionKey::new(0, 0, crate::WorkspaceId { id: 0 }),
            visible.to_vec(),
        )];
    };

    let mut priority_tiers = BTreeMap::new();
    for &index in visible {
        let member_id = &member_ids[index];
        let candidate_workspace_id = module_index
            .get_workspace_id(member_id.file_id)
            .unwrap_or(crate::WorkspaceId::MAIN);
        let Some(priority) =
            module_index.workspace_resolution_key(caller_workspace_id, candidate_workspace_id)
        else {
            continue;
        };

        priority_tiers
            .entry(priority)
            .or_insert_with(Vec::new)
            .push(index);
    }

    priority_tiers.into_iter().collect()
}

/// Index analogue of `select_member_ids_by_workspace_and_realm`: the same
/// tier walk over indices into `member_ids`, materialising ids only into the
/// returned vector.
fn select_member_ids_by_workspace_and_realm_from_indices(
    db: &DbIndex,
    caller_file_id: &FileId,
    priority_tiers: Vec<(WorkspaceResolutionKey, Vec<usize>)>,
    member_ids: &[LuaMemberId],
    caller_realm: GmodRealm,
) -> Vec<LuaMemberId> {
    if !db.get_emmyrc().gmod.enabled {
        return priority_tiers
            .first()
            .map(|(_, indices)| {
                let mut selected: Vec<LuaMemberId> =
                    indices.iter().map(|&index| member_ids[index]).collect();
                sort_member_ids_for_caller(db, caller_realm, &mut selected);
                selected
            })
            .unwrap_or_default();
    }

    let fallback_member_ids = || {
        let mut fallback: Vec<LuaMemberId> = priority_tiers
            .first()
            .map(|(_, indices)| indices.iter().map(|&index| member_ids[index]).collect())
            .unwrap_or_default();
        sort_member_ids_for_caller(db, caller_realm, &mut fallback);
        fallback
    };

    let member_index = db.get_member_index();
    let infer_index = db.get_gmod_infer_index();
    let caller_is_main = db
        .get_module_index()
        .get_workspace_id(*caller_file_id)
        .is_some_and(|workspace_id| {
            db.get_module_index().get_workspace_kind(workspace_id) == WorkspaceKind::Main
        });

    let mut result = Vec::new();
    let mut found_first_compatible = false;
    let mut all_seen_are_non_meta = true;
    let mut can_supplement_from_library = false;

    for (priority, tier_indices) in &priority_tiers {
        let compatible_indices = tier_indices
            .iter()
            .copied()
            .filter(|&index| {
                let member_realm = member_effective_realm(infer_index, &member_ids[index]);
                is_realm_compatible(caller_realm, member_realm)
            })
            .collect::<Vec<_>>();

        if compatible_indices.is_empty() {
            continue;
        }

        if !found_first_compatible {
            // First compatible tier: include all its realm-compatible members.
            let has_meta = compatible_indices.iter().any(|&index| {
                member_index
                    .get_member(&member_ids[index])
                    .is_some_and(|m| m.get_feature().is_meta_decl())
            });
            result.extend(compatible_indices.iter().map(|&index| member_ids[index]));
            found_first_compatible = true;
            all_seen_are_non_meta = !has_meta;
            can_supplement_from_library =
                caller_is_main && priority.broad_tier() == 0 && all_seen_are_non_meta;
        } else if can_supplement_from_library && all_seen_are_non_meta {
            // We have only non-meta members so far. Supplement with any
            // annotated member from this lower-priority tier — meta decls
            // and doc-sourced file decls both state a contract that
            // resolve_member_type prefers via meta_override_file_define.
            let decl_members: Vec<_> = compatible_indices
                .iter()
                .map(|&index| member_ids[index])
                .filter(|member_id| {
                    member_index.get_member(member_id).is_some_and(|m| {
                        m.get_feature().is_meta_decl()
                            || db
                                .get_type_index()
                                .get_type_cache(&m.get_id().into())
                                .is_some_and(|cache| cache.is_doc())
                    })
                })
                .collect();
            if !decl_members.is_empty() {
                result.extend(decl_members);
            }
            // Each library root has its own tier. Once the first compatible
            // lower tier is examined, later libraries must not supply
            // metadata for the same member.
            break;
        }
    }

    if result.is_empty() && caller_realm.state_mask().is_empty() {
        return fallback_member_ids();
    }

    supplement_function_assignment_shape_members(db, fallback_member_ids, &mut result);

    sort_member_ids_for_caller(db, caller_realm, &mut result);
    result
}

fn get_member_id_priority_tiers(
    db: &DbIndex,
    caller_file_id: &FileId,
    member_ids: &[LuaMemberId],
) -> Vec<(WorkspaceResolutionKey, Vec<LuaMemberId>)> {
    let module_index = db.get_module_index();
    let Some(caller_workspace_id) = module_index.get_workspace_id(*caller_file_id) else {
        return vec![(
            WorkspaceResolutionKey::new(0, 0, crate::WorkspaceId { id: 0 }),
            member_ids.to_vec(),
        )];
    };

    let mut priority_tiers = BTreeMap::new();
    for member_id in member_ids {
        let candidate_workspace_id = module_index
            .get_workspace_id(member_id.file_id)
            .unwrap_or(crate::WorkspaceId::MAIN);
        let Some(priority) =
            module_index.workspace_resolution_key(caller_workspace_id, candidate_workspace_id)
        else {
            continue;
        };

        priority_tiers
            .entry(priority)
            .or_insert_with(Vec::new)
            .push(*member_id);
    }

    priority_tiers.into_iter().collect()
}

fn select_member_ids_by_workspace_and_realm(
    db: &DbIndex,
    caller_file_id: &FileId,
    priority_tiers: Vec<(WorkspaceResolutionKey, Vec<LuaMemberId>)>,
    caller_realm: GmodRealm,
) -> Vec<LuaMemberId> {
    if !db.get_emmyrc().gmod.enabled {
        return priority_tiers
            .first()
            .map(|(_, member_ids)| {
                let mut member_ids = member_ids.clone();
                sort_member_ids_for_caller(db, caller_realm, &mut member_ids);
                member_ids
            })
            .unwrap_or_default();
    }

    let fallback_member_ids = || {
        let mut fallback = priority_tiers
            .first()
            .map(|(_, member_ids)| member_ids.clone())
            .unwrap_or_default();
        sort_member_ids_for_caller(db, caller_realm, &mut fallback);
        fallback
    };

    let member_index = db.get_member_index();
    let infer_index = db.get_gmod_infer_index();
    let caller_is_main = db
        .get_module_index()
        .get_workspace_id(*caller_file_id)
        .is_some_and(|workspace_id| {
            db.get_module_index().get_workspace_kind(workspace_id) == WorkspaceKind::Main
        });

    let mut result = Vec::new();
    let mut found_first_compatible = false;
    let mut all_seen_are_non_meta = true;
    let mut can_supplement_from_library = false;

    for (priority, tier_member_ids) in &priority_tiers {
        let compatible_member_ids = tier_member_ids
            .iter()
            .copied()
            .filter(|member_id| {
                let member_realm = member_effective_realm(infer_index, member_id);
                is_realm_compatible(caller_realm, member_realm)
            })
            .collect::<Vec<_>>();

        if compatible_member_ids.is_empty() {
            continue;
        }

        if !found_first_compatible {
            // First compatible tier: include all its realm-compatible members.
            let has_meta = compatible_member_ids.iter().any(|mid| {
                member_index
                    .get_member(mid)
                    .is_some_and(|m| m.get_feature().is_meta_decl())
            });
            result.extend(compatible_member_ids);
            found_first_compatible = true;
            all_seen_are_non_meta = !has_meta;
            can_supplement_from_library =
                caller_is_main && priority.broad_tier() == 0 && all_seen_are_non_meta;
        } else if can_supplement_from_library && all_seen_are_non_meta {
            // We have only non-meta members so far. Supplement with any
            // annotated member from this lower-priority tier — meta decls
            // and doc-sourced file decls both state a contract that
            // resolve_member_type prefers via meta_override_file_define.
            let decl_members: Vec<_> = compatible_member_ids
                .into_iter()
                .filter(|mid| {
                    member_index.get_member(mid).is_some_and(|m| {
                        m.get_feature().is_meta_decl()
                            || db
                                .get_type_index()
                                .get_type_cache(&m.get_id().into())
                                .is_some_and(|cache| cache.is_doc())
                    })
                })
                .collect();
            if !decl_members.is_empty() {
                result.extend(decl_members);
            }
            // Each library root has its own tier. Once the first compatible
            // lower tier is examined, later libraries must not supply
            // metadata for the same member.
            break;
        }
    }

    if result.is_empty() && caller_realm.state_mask().is_empty() {
        return fallback_member_ids();
    }

    supplement_function_assignment_shape_members(db, fallback_member_ids, &mut result);

    sort_member_ids_for_caller(db, caller_realm, &mut result);
    result
}

fn supplement_function_assignment_shape_members(
    db: &DbIndex,
    fallback_member_ids: impl FnOnce() -> Vec<LuaMemberId>,
    result: &mut Vec<LuaMemberId>,
) {
    if result.is_empty()
        || !result
            .iter()
            .all(|member_id| member_type_is_uninformative(db, *member_id))
    {
        return;
    }

    let existing = result.iter().copied().collect::<FxHashSet<_>>();
    let supplements = fallback_member_ids()
        .into_iter()
        .filter(|member_id| !existing.contains(member_id))
        .filter(|member_id| is_function_scoped_assignment_file_define(db, *member_id))
        .filter(|member_id| !member_type_is_uninformative(db, *member_id))
        .collect::<Vec<_>>();
    result.extend(supplements);
}

fn member_type_is_uninformative(db: &DbIndex, member_id: LuaMemberId) -> bool {
    db.get_type_index()
        .get_type_cache(&member_id.into())
        .is_none_or(|cache| !crate::db_index::is_informative_type(cache.as_type()))
}

fn sort_member_ids_for_caller(
    db: &DbIndex,
    caller_realm: GmodRealm,
    member_ids: &mut [LuaMemberId],
) {
    let infer_index = db.get_gmod_infer_index();
    member_ids.sort_by_cached_key(|member_id| {
        let member_realm = member_effective_realm(infer_index, member_id);
        (
            realm_match_rank(caller_realm, member_realm),
            member_id.file_id.id,
            u32::from(member_id.get_position()),
            u32::from(member_id.get_syntax_id().get_range().end()),
            member_id.get_syntax_id().get_kind() as u16,
        )
    });
}

fn member_effective_realm(
    infer_index: &crate::GmodInferIndex,
    member_id: &LuaMemberId,
) -> GmodRealm {
    infer_index
        .get_member_annotation_realm_at_offset(&member_id.file_id, member_id.get_position())
        .unwrap_or_else(|| {
            infer_index.get_realm_at_offset(&member_id.file_id, member_id.get_position())
        })
}

fn realm_match_rank(caller_realm: GmodRealm, member_realm: GmodRealm) -> u8 {
    if caller_realm == member_realm {
        0
    } else if member_realm == GmodRealm::Unknown {
        2
    } else if caller_realm.is_compatible_with(member_realm) {
        1
    } else {
        3
    }
}

fn member_item_from_ids(member_ids: Vec<LuaMemberId>) -> LuaMemberIndexItem {
    match member_ids.len() {
        0 => LuaMemberIndexItem::Many(Box::new([])),
        1 => LuaMemberIndexItem::One(member_ids[0]),
        _ => LuaMemberIndexItem::Many(member_ids.into_boxed_slice()),
    }
}

fn is_realm_compatible(call_realm: GmodRealm, decl_realm: GmodRealm) -> bool {
    call_realm.is_compatible_with(decl_realm)
}

fn resolve_type_owner_member_id(
    db: &DbIndex,
    member_item: &LuaMemberIndexItem,
) -> Option<LuaMemberId> {
    match member_item {
        LuaMemberIndexItem::One(member_id) => Some(*member_id),
        LuaMemberIndexItem::Many(member_ids) => {
            let member_index = db.get_member_index();
            let mut resolve_state = MemberTypeResolveState::All;
            let mut members = member_ids
                .iter()
                .map(|id| member_index.get_member(id))
                .collect::<Option<Vec<_>>>()?;
            members.sort_by_key(|member| {
                let member_id = member.get_id();
                let syntax_id = member_id.get_syntax_id();
                (
                    member_id.file_id.id,
                    u32::from(member_id.get_position()),
                    u32::from(syntax_id.get_range().end()),
                    syntax_id.get_kind() as u16,
                )
            });
            for member in &members {
                let feature = member.get_feature();
                if feature.is_meta_decl() {
                    resolve_state = MemberTypeResolveState::Meta;
                    break;
                } else if feature.is_file_decl() {
                    resolve_state = MemberTypeResolveState::FileDecl;
                }
            }

            match resolve_state {
                MemberTypeResolveState::All => {
                    for member in members {
                        let member_type_cache = db
                            .get_type_index()
                            .get_type_cache(&member.get_id().into())?;
                        if member_type_cache.as_type().is_member_owner() {
                            return Some(member.get_id());
                        }
                    }

                    None
                }
                MemberTypeResolveState::Meta => {
                    for member in &members {
                        let feature = member.get_feature();
                        if feature.is_meta_decl() {
                            return Some(member.get_id());
                        }
                    }

                    None
                }
                MemberTypeResolveState::FileDecl => {
                    for member in &members {
                        let feature = member.get_feature();
                        if feature.is_file_decl() {
                            return Some(member.get_id());
                        }
                    }

                    None
                }
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum MemberTypeResolveState {
    All,
    Meta,
    FileDecl,
}

fn resolve_member_semantic_id(
    db: &DbIndex,
    member_item: &LuaMemberIndexItem,
) -> Option<LuaSemanticDeclId> {
    match member_item {
        LuaMemberIndexItem::One(member_id) => Some(LuaSemanticDeclId::Member(*member_id)),
        LuaMemberIndexItem::Many(member_ids) => {
            let mut resolve_state = MemberSemanticDeclResolveState::MetaOrNone;
            let mut members = member_ids
                .iter()
                .map(|id| db.get_member_index().get_member(id))
                .collect::<Option<Vec<_>>>()?;
            members.sort_by_key(|member| {
                let member_id = member.get_id();
                let syntax_id = member_id.get_syntax_id();
                (
                    member_id.file_id.id,
                    u32::from(member_id.get_position()),
                    u32::from(syntax_id.get_range().end()),
                    syntax_id.get_kind() as u16,
                )
            });
            for member in &members {
                let feature = member.get_feature();
                if feature.is_file_define() {
                    resolve_state = MemberSemanticDeclResolveState::FirstDefine;
                } else if feature.is_file_decl() {
                    resolve_state = MemberSemanticDeclResolveState::FileDecl;
                    break;
                }
            }

            match resolve_state {
                MemberSemanticDeclResolveState::MetaOrNone => {
                    let mut last_valid_member =
                        LuaSemanticDeclId::Member(members.first()?.get_id());
                    for member in &members {
                        let feature = member.get_feature();
                        if feature.is_meta_decl() {
                            let semantic_id = LuaSemanticDeclId::Member(member.get_id());
                            last_valid_member = semantic_id.clone();
                            if check_member_version(db, semantic_id.clone()) {
                                return Some(semantic_id);
                            }
                        }
                    }

                    Some(last_valid_member)
                }
                MemberSemanticDeclResolveState::FirstDefine => {
                    resolve_file_define_semantic_member(db, &members)
                }
                MemberSemanticDeclResolveState::FileDecl => {
                    for member in &members {
                        let feature = member.get_feature();
                        if feature.is_file_decl() {
                            return Some(LuaSemanticDeclId::Member(member.get_id()));
                        }
                    }

                    None
                }
            }
        }
    }
}

fn resolve_file_define_semantic_member(
    db: &DbIndex,
    members: &[&crate::LuaMember],
) -> Option<LuaSemanticDeclId> {
    let file_defines = members
        .iter()
        .copied()
        .filter(|member| member.get_feature().is_file_define())
        .collect::<Vec<_>>();

    let informative = file_defines
        .iter()
        .copied()
        .find(|member| !member_type_is_uninformative(db, member.get_id()));
    informative
        .or_else(|| file_defines.first().copied())
        .map(|member| LuaSemanticDeclId::Member(member.get_id()))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum MemberSemanticDeclResolveState {
    MetaOrNone,
    FirstDefine,
    FileDecl,
}

fn check_member_version(db: &DbIndex, semantic_id: LuaSemanticDeclId) -> bool {
    let Some(property) = db.get_property_index().get_property(&semantic_id) else {
        return true;
    };

    if let Some(version) = property.version_conds() {
        let version_number = db.get_emmyrc().runtime.version.to_lua_version_number();
        return version.iter().any(|cond| cond.check(&version_number));
    }

    true
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use glua_parser::{LuaSyntaxId, LuaSyntaxKind};
    use rowan::{TextRange, TextSize};

    use super::{
        LuaMemberIndexItem, get_member_id_priority_tiers, select_member_ids_by_workspace_and_realm,
    };
    use std::sync::Arc;

    use crate::{
        DbIndex, Emmyrc, FileId, GmodRealm, GmodRealmFileMetadata, GmodRealmRange, InFiled,
        LuaSemanticDeclId, LuaType, LuaTypeDeclId, WorkspaceId, WorkspaceResolutionKey,
        db_index::{
            LuaMember, LuaMemberFeature, LuaMemberId, LuaMemberKey, LuaMemberOwner, WorkspaceKind,
        },
    };

    fn make_db() -> DbIndex {
        let mut db = DbIndex::new();
        db.get_module_index_mut()
            .set_module_extract_patterns(["?.lua".to_string(), "?/init.lua".to_string()].to_vec());
        db
    }

    fn make_member_id(file_id: FileId, start: u32) -> LuaMemberId {
        make_member_id_with_kind(file_id, start, LuaSyntaxKind::NameExpr)
    }

    fn make_member_id_with_kind(file_id: FileId, start: u32, kind: LuaSyntaxKind) -> LuaMemberId {
        let range = TextRange::new(TextSize::new(start), TextSize::new(start + 1));
        LuaMemberId::new(LuaSyntaxId::new(kind.into(), range), file_id)
    }

    fn priority(tier: u8) -> WorkspaceResolutionKey {
        WorkspaceResolutionKey::new(tier, 0, WorkspaceId { id: 0 })
    }

    fn table_const(start: u32, end: u32) -> LuaType {
        LuaType::TableConst(InFiled::new(
            FileId::new(0),
            TextRange::new(TextSize::new(start), TextSize::new(end)),
        ))
    }

    #[test]
    fn table_assignment_merge_type_includes_open_table_shapes_only() {
        assert!(super::is_table_assignment_merge_type(&LuaType::Table));
        assert!(super::is_table_assignment_merge_type(&table_const(1, 2)));
        assert!(super::is_table_assignment_merge_type(&LuaType::TableOf(
            Box::new(LuaType::String)
        )));
        assert!(!super::is_table_assignment_merge_type(&LuaType::String));
    }

    fn set_file_realms(db: &mut DbIndex, file_realms: &[(FileId, GmodRealm)]) {
        db.get_gmod_infer_index_mut().set_all_realm_file_metadata(
            file_realms
                .iter()
                .map(|(file_id, realm)| {
                    (
                        *file_id,
                        GmodRealmFileMetadata {
                            inferred_realm: *realm,
                            ..Default::default()
                        },
                    )
                })
                .collect(),
        );
    }

    #[test]
    fn member_id_priority_tiers_keep_workspace_priority_order() {
        let mut db = make_db();
        let module_index = db.get_module_index_mut();

        let workspace_a = WorkspaceId::MAIN;
        let workspace_b = WorkspaceId { id: 3 };
        let library_workspace = WorkspaceId { id: 4 };

        module_index.add_workspace_root_with_kind(
            Path::new("C:/Users/username/ProjectA").into(),
            workspace_a,
            WorkspaceKind::Main,
        );
        module_index.add_workspace_root_with_kind(
            Path::new("C:/Users/username/ProjectB").into(),
            workspace_b,
            WorkspaceKind::Main,
        );
        module_index.add_workspace_root_with_kind(
            Path::new("C:/Users/username/ProjectA/lua/lib").into(),
            library_workspace,
            WorkspaceKind::Library,
        );
        module_index.add_workspace_root_with_kind(
            Path::new("C:/Users/username/.lua/std").into(),
            WorkspaceId::STD,
            WorkspaceKind::Std,
        );

        let caller_file = FileId::new(1);
        module_index.add_module_by_path(caller_file, "C:/Users/username/ProjectA/init.lua");

        let library_file = FileId::new(2);
        module_index.add_module_by_path(
            library_file,
            "C:/Users/username/ProjectA/lua/lib/shared.lua",
        );

        let std_file = FileId::new(3);
        module_index.add_module_by_path(std_file, "C:/Users/username/.lua/std/math.lua");

        let other_main_file = FileId::new(4);
        module_index.add_module_by_path(other_main_file, "C:/Users/username/ProjectB/init.lua");

        let library_member = make_member_id(library_file, 1);
        let std_member = make_member_id(std_file, 2);
        let other_main_member = make_member_id(other_main_file, 3);

        let tiers = get_member_id_priority_tiers(
            &db,
            &caller_file,
            &[other_main_member, std_member, library_member],
        );

        assert_eq!(tiers.len(), 2);
        assert_eq!(
            tiers[0],
            (
                WorkspaceResolutionKey::new(1, 2, library_workspace),
                vec![library_member]
            )
        );
        assert_eq!(tiers[1], (priority(2), vec![std_member]));
    }

    #[test]
    fn member_id_priority_tiers_include_other_main_when_isolation_disabled() {
        let mut db = make_db();
        let module_index = db.get_module_index_mut();

        let workspace_a = WorkspaceId::MAIN;
        let workspace_b = WorkspaceId { id: 3 };

        module_index.add_workspace_root_with_kind(
            Path::new("C:/Users/username/ProjectA").into(),
            workspace_a,
            WorkspaceKind::Main,
        );
        module_index.add_workspace_root_with_kind(
            Path::new("C:/Users/username/ProjectB").into(),
            workspace_b,
            WorkspaceKind::Main,
        );

        let mut emmyrc = Emmyrc::default();
        emmyrc.workspace.enable_isolation = false;
        module_index.update_config(Arc::new(emmyrc));

        let caller_file = FileId::new(10);
        module_index.add_module_by_path(caller_file, "C:/Users/username/ProjectA/init.lua");

        let other_main_file = FileId::new(11);
        module_index.add_module_by_path(other_main_file, "C:/Users/username/ProjectB/init.lua");

        let caller_member = make_member_id(caller_file, 1);
        let other_main_member = make_member_id(other_main_file, 2);

        let tiers =
            get_member_id_priority_tiers(&db, &caller_file, &[caller_member, other_main_member]);

        assert_eq!(tiers.len(), 1);
        assert_eq!(
            tiers[0],
            (priority(0), vec![caller_member, other_main_member])
        );
    }

    #[test]
    fn member_id_priority_tiers_split_library_roots_in_registration_order() {
        let mut db = make_db();
        let module_index = db.get_module_index_mut();
        let first_library = WorkspaceId { id: 3 };
        let second_library = WorkspaceId { id: 4 };

        module_index.add_workspace_root_with_kind(
            Path::new("C:/Project").into(),
            WorkspaceId::MAIN,
            WorkspaceKind::Main,
        );
        module_index.add_workspace_root_with_kind(
            Path::new("C:/Libraries/first").into(),
            first_library,
            WorkspaceKind::Library,
        );
        module_index.add_workspace_root_with_kind(
            Path::new("C:/Libraries/second").into(),
            second_library,
            WorkspaceKind::Library,
        );

        let caller_file = FileId::new(1);
        let first_file = FileId::new(2);
        let second_file = FileId::new(3);
        module_index.add_module_by_path(caller_file, "C:/Project/init.lua");
        module_index.add_module_by_path(first_file, "C:/Libraries/first/api.lua");
        module_index.add_module_by_path(second_file, "C:/Libraries/second/api.lua");
        let first_member = make_member_id(first_file, 1);
        let second_member = make_member_id(second_file, 1);

        let tiers = get_member_id_priority_tiers(&db, &caller_file, &[second_member, first_member]);

        assert_eq!(
            tiers,
            vec![
                (
                    WorkspaceResolutionKey::new(1, 1, first_library),
                    vec![first_member]
                ),
                (
                    WorkspaceResolutionKey::new(1, 2, second_library),
                    vec![second_member]
                ),
            ]
        );
    }

    #[test]
    fn member_id_priority_tiers_keep_same_library_declarations_together() {
        let mut db = make_db();
        let module_index = db.get_module_index_mut();
        let library = WorkspaceId { id: 3 };

        module_index.add_workspace_root_with_kind(
            Path::new("C:/Project").into(),
            WorkspaceId::MAIN,
            WorkspaceKind::Main,
        );
        module_index.add_workspace_root_with_kind(
            Path::new("C:/Libraries/annotations").into(),
            library,
            WorkspaceKind::Library,
        );

        let caller_file = FileId::new(1);
        let first_file = FileId::new(2);
        let second_file = FileId::new(3);
        module_index.add_module_by_path(caller_file, "C:/Project/init.lua");
        module_index.add_module_by_path(first_file, "C:/Libraries/annotations/first.lua");
        module_index.add_module_by_path(second_file, "C:/Libraries/annotations/second.lua");
        let first_member = make_member_id(first_file, 1);
        let second_member = make_member_id(second_file, 1);

        let tiers = get_member_id_priority_tiers(&db, &caller_file, &[second_member, first_member]);

        assert_eq!(
            tiers,
            vec![(
                WorkspaceResolutionKey::new(1, 1, library),
                vec![second_member, first_member]
            )]
        );
    }

    #[test]
    fn select_member_ids_by_workspace_and_realm_uses_first_compatible_tier() {
        let mut db = make_db();
        let tier_one_member = make_member_id(FileId::new(10), 1);
        let tier_two_member = make_member_id(FileId::new(11), 2);

        set_file_realms(
            &mut db,
            &[
                (tier_one_member.file_id, GmodRealm::Shared),
                (tier_two_member.file_id, GmodRealm::Unknown),
            ],
        );

        let selected = select_member_ids_by_workspace_and_realm(
            &db,
            &FileId::new(100),
            vec![
                (priority(0), vec![tier_one_member]),
                (priority(1), vec![tier_two_member]),
            ],
            GmodRealm::Client,
        );

        assert_eq!(selected, vec![tier_one_member]);
    }

    #[test]
    fn select_member_ids_by_workspace_and_realm_does_not_fallback_to_opposite_strict_realm() {
        let mut db = make_db();
        let server_member = make_member_id(FileId::new(20), 1);
        let unknown_member = make_member_id(FileId::new(21), 2);

        set_file_realms(
            &mut db,
            &[
                (server_member.file_id, GmodRealm::Server),
                (unknown_member.file_id, GmodRealm::Server),
            ],
        );

        let selected = select_member_ids_by_workspace_and_realm(
            &db,
            &FileId::new(101),
            vec![
                (priority(0), vec![server_member]),
                (priority(1), vec![unknown_member]),
            ],
            GmodRealm::Client,
        );

        assert!(selected.is_empty());
    }

    #[test]
    fn select_member_ids_by_workspace_and_realm_uses_next_realm_compatible_library() {
        let mut db = make_db();
        let first_library_member = make_member_id(FileId::new(20), 1);
        let second_library_member = make_member_id(FileId::new(21), 2);

        set_file_realms(
            &mut db,
            &[
                (first_library_member.file_id, GmodRealm::Server),
                (second_library_member.file_id, GmodRealm::Client),
            ],
        );

        let selected = select_member_ids_by_workspace_and_realm(
            &db,
            &FileId::new(101),
            vec![
                (
                    WorkspaceResolutionKey::new(1, 1, WorkspaceId { id: 3 }),
                    vec![first_library_member],
                ),
                (
                    WorkspaceResolutionKey::new(1, 2, WorkspaceId { id: 4 }),
                    vec![second_library_member],
                ),
            ],
            GmodRealm::Client,
        );

        assert_eq!(selected, vec![second_library_member]);
    }

    #[test]
    fn select_member_ids_by_workspace_and_realm_applies_stable_tiebreaker_for_equivalent_matches() {
        let mut db = make_db();
        let caller_file = FileId::new(30);
        let other_file = FileId::new(31);
        let same_file_member = make_member_id(caller_file, 20);
        let other_file_member = make_member_id(other_file, 1);

        set_file_realms(
            &mut db,
            &[
                (caller_file, GmodRealm::Server),
                (other_file, GmodRealm::Server),
            ],
        );

        let selected = select_member_ids_by_workspace_and_realm(
            &db,
            &caller_file,
            vec![(priority(0), vec![other_file_member, same_file_member])],
            GmodRealm::Server,
        );

        assert_eq!(selected, vec![same_file_member, other_file_member]);
    }

    #[test]
    fn select_member_ids_by_workspace_and_realm_is_stable_when_sort_fields_tie() {
        let mut db = make_db();
        let caller_file = FileId::new(32);
        let first_member = make_member_id_with_kind(caller_file, 40, LuaSyntaxKind::NameExpr);
        let second_member = make_member_id_with_kind(caller_file, 40, LuaSyntaxKind::IndexExpr);

        set_file_realms(&mut db, &[(caller_file, GmodRealm::Server)]);

        let selected_forward = select_member_ids_by_workspace_and_realm(
            &db,
            &caller_file,
            vec![(priority(0), vec![first_member, second_member])],
            GmodRealm::Server,
        );
        let selected_reversed = select_member_ids_by_workspace_and_realm(
            &db,
            &caller_file,
            vec![(priority(0), vec![second_member, first_member])],
            GmodRealm::Server,
        );

        assert_eq!(selected_forward, selected_reversed);
    }

    #[test]
    fn resolve_semantic_decl_with_realm_prefers_first_compatible_tier() {
        let mut db = make_db();
        let module_index = db.get_module_index_mut();

        let workspace_a = WorkspaceId::MAIN;
        let workspace_b = WorkspaceId { id: 3 };
        let library_workspace = WorkspaceId { id: 4 };

        module_index.add_workspace_root_with_kind(
            Path::new("C:/Users/username/ProjectA").into(),
            workspace_a,
            WorkspaceKind::Main,
        );
        module_index.add_workspace_root_with_kind(
            Path::new("C:/Users/username/ProjectB").into(),
            workspace_b,
            WorkspaceKind::Main,
        );
        module_index.add_workspace_root_with_kind(
            Path::new("C:/Users/username/ProjectA/lua/lib").into(),
            library_workspace,
            WorkspaceKind::Library,
        );

        let caller_file = FileId::new(1);
        module_index.add_module_by_path(caller_file, "C:/Users/username/ProjectA/init.lua");

        let library_file = FileId::new(2);
        module_index.add_module_by_path(
            library_file,
            "C:/Users/username/ProjectA/lua/lib/shared.lua",
        );

        let other_main_file = FileId::new(3);
        module_index.add_module_by_path(other_main_file, "C:/Users/username/ProjectB/init.lua");

        let library_member = make_member_id(library_file, 1);
        let other_main_member = make_member_id(other_main_file, 2);
        let owner = LuaMemberOwner::Type(LuaTypeDeclId::global("Owner"));

        db.get_member_index_mut().add_member(
            owner.clone(),
            LuaMember::new(
                library_member,
                LuaMemberKey::name("value"),
                LuaMemberFeature::FileFieldDecl,
                None,
            ),
        );
        db.get_member_index_mut().add_member(
            owner,
            LuaMember::new(
                other_main_member,
                LuaMemberKey::name("value"),
                LuaMemberFeature::FileFieldDecl,
                None,
            ),
        );

        set_file_realms(
            &mut db,
            &[
                (caller_file, GmodRealm::Client),
                (library_file, GmodRealm::Shared),
                (other_main_file, GmodRealm::Server),
            ],
        );

        let item = LuaMemberIndexItem::Many(Box::new([other_main_member, library_member]));
        let semantic_decl = item.resolve_semantic_decl_with_realm(&db, &caller_file);

        assert_eq!(
            semantic_decl,
            Some(LuaSemanticDeclId::Member(library_member))
        );
    }

    #[test]
    fn resolve_semantic_decl_with_realm_at_offset_prefers_branch_compatible_member() {
        let mut db = make_db();
        let caller_file = FileId::new(10);
        let branch_file = FileId::new(11);
        let client_member = make_member_id(branch_file, 1);
        let server_member = make_member_id(branch_file, 20);
        let owner = LuaMemberOwner::Type(LuaTypeDeclId::global("BranchOwner"));

        db.get_member_index_mut().add_member(
            owner.clone(),
            LuaMember::new(
                client_member,
                LuaMemberKey::name("branchValue"),
                LuaMemberFeature::FileFieldDecl,
                None,
            ),
        );
        db.get_member_index_mut().add_member(
            owner,
            LuaMember::new(
                server_member,
                LuaMemberKey::name("branchValue"),
                LuaMemberFeature::FileFieldDecl,
                None,
            ),
        );

        db.get_gmod_infer_index_mut().set_all_realm_file_metadata(
            [
                (
                    caller_file,
                    GmodRealmFileMetadata {
                        inferred_realm: GmodRealm::Shared,
                        branch_realm_ranges: vec![
                            GmodRealmRange {
                                range: TextRange::new(TextSize::new(0), TextSize::new(10)),
                                realm: GmodRealm::Client,
                            },
                            GmodRealmRange {
                                range: TextRange::new(TextSize::new(10), TextSize::new(30)),
                                realm: GmodRealm::Server,
                            },
                        ],
                        ..Default::default()
                    },
                ),
                (
                    branch_file,
                    GmodRealmFileMetadata {
                        inferred_realm: GmodRealm::Shared,
                        branch_realm_ranges: vec![
                            GmodRealmRange {
                                range: TextRange::new(TextSize::new(0), TextSize::new(10)),
                                realm: GmodRealm::Client,
                            },
                            GmodRealmRange {
                                range: TextRange::new(TextSize::new(10), TextSize::new(30)),
                                realm: GmodRealm::Server,
                            },
                        ],
                        ..Default::default()
                    },
                ),
            ]
            .into_iter()
            .collect(),
        );

        let item = LuaMemberIndexItem::Many(Box::new([client_member, server_member]));

        let client_decl =
            item.resolve_semantic_decl_with_realm_at_offset(&db, &caller_file, TextSize::new(1));
        let server_decl =
            item.resolve_semantic_decl_with_realm_at_offset(&db, &caller_file, TextSize::new(20));

        assert_eq!(client_decl, Some(LuaSemanticDeclId::Member(client_member)));
        assert_eq!(server_decl, Some(LuaSemanticDeclId::Member(server_member)));
    }

    #[test]
    fn single_member_visibility_matches_many_member_realm_filtering() {
        let mut db = make_db();
        let caller_file = FileId::new(10);
        let server_file = FileId::new(11);
        let server_member = make_member_id(server_file, 1);

        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        db.get_module_index_mut().update_config(Arc::new(emmyrc));
        set_file_realms(
            &mut db,
            &[
                (caller_file, GmodRealm::Client),
                (server_file, GmodRealm::Server),
            ],
        );

        let single = LuaMemberIndexItem::One(server_member)
            .visible_member_ids_with_realm_at_offset(&db, &caller_file, TextSize::new(1));
        let many = LuaMemberIndexItem::Many(Box::new([server_member]))
            .visible_member_ids_with_realm_at_offset(&db, &caller_file, TextSize::new(1));

        assert_eq!(single, many);
        assert!(single.is_empty());
    }

    #[test]
    fn single_member_visibility_matches_many_member_compatible_realm() {
        let mut db = make_db();
        let caller_file = FileId::new(10);
        let shared_file = FileId::new(11);
        let shared_member = make_member_id(shared_file, 1);

        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        db.get_module_index_mut().update_config(Arc::new(emmyrc));
        set_file_realms(
            &mut db,
            &[
                (caller_file, GmodRealm::Client),
                (shared_file, GmodRealm::Shared),
            ],
        );

        let single = LuaMemberIndexItem::One(shared_member)
            .visible_member_ids_with_realm_at_offset(&db, &caller_file, TextSize::new(1));
        let many = LuaMemberIndexItem::Many(Box::new([shared_member]))
            .visible_member_ids_with_realm_at_offset(&db, &caller_file, TextSize::new(1));

        assert_eq!(single, many);
    }

    #[test]
    fn single_member_visibility_matches_many_member_workspace_isolation() {
        let mut db = make_db();
        let module_index = db.get_module_index_mut();

        let workspace_a = WorkspaceId::MAIN;
        let workspace_b = WorkspaceId { id: 3 };
        module_index.add_workspace_root_with_kind(
            Path::new("C:/Users/username/ProjectA").into(),
            workspace_a,
            WorkspaceKind::Main,
        );
        module_index.add_workspace_root_with_kind(
            Path::new("C:/Users/username/ProjectB").into(),
            workspace_b,
            WorkspaceKind::Main,
        );

        let caller_file = FileId::new(10);
        module_index.add_module_by_path(caller_file, "C:/Users/username/ProjectA/init.lua");
        let isolated_file = FileId::new(11);
        module_index.add_module_by_path(isolated_file, "C:/Users/username/ProjectB/init.lua");
        let isolated_member = make_member_id(isolated_file, 1);

        let single = LuaMemberIndexItem::One(isolated_member)
            .visible_member_ids_with_realm_at_offset(&db, &caller_file, TextSize::new(1));
        let many = LuaMemberIndexItem::Many(Box::new([isolated_member]))
            .visible_member_ids_with_realm_at_offset(&db, &caller_file, TextSize::new(1));

        assert_eq!(single, many);
        assert!(single.is_empty());
    }

    #[test]
    fn visible_member_ids_at_offset_excludes_later_same_file_file_defines() {
        let mut db = make_db();
        let caller_file = FileId::new(10);
        let earlier_member = make_member_id_with_kind(caller_file, 10, LuaSyntaxKind::IndexExpr);
        let later_member = make_member_id_with_kind(caller_file, 30, LuaSyntaxKind::IndexExpr);
        let owner = LuaMemberOwner::Type(LuaTypeDeclId::global("OrderSensitiveOwner"));
        let key = LuaMemberKey::name("field");
        let shared_scope = TextRange::new(TextSize::new(0), TextSize::new(100));

        db.get_member_index_mut().add_member(
            owner.clone(),
            LuaMember::new(
                earlier_member,
                key.clone(),
                LuaMemberFeature::FileDefine,
                None,
            ),
        );
        db.get_member_index_mut().add_member(
            owner,
            LuaMember::new(later_member, key, LuaMemberFeature::FileDefine, None),
        );
        db.get_member_index_mut()
            .set_member_function_scope_range(earlier_member, Some(shared_scope));
        db.get_member_index_mut()
            .set_member_function_scope_range(later_member, Some(shared_scope));
        db.get_member_index_mut()
            .add_function_scope_range(caller_file, shared_scope);

        let item = LuaMemberIndexItem::Many(Box::new([earlier_member, later_member]));
        let visible =
            item.visible_member_ids_with_realm_at_offset(&db, &caller_file, TextSize::new(20));

        assert_eq!(visible, vec![earlier_member]);

        let future_only_member =
            make_member_id_with_kind(caller_file, 50, LuaSyntaxKind::IndexExpr);
        db.get_member_index_mut().add_member(
            LuaMemberOwner::Type(LuaTypeDeclId::global("FutureOnlyOwner")),
            LuaMember::new(
                future_only_member,
                LuaMemberKey::name("field"),
                LuaMemberFeature::FileDefine,
                None,
            ),
        );
        db.get_member_index_mut()
            .set_member_function_scope_range(future_only_member, Some(shared_scope));
        assert!(
            LuaMemberIndexItem::One(future_only_member)
                .visible_member_ids_with_realm_at_offset(&db, &caller_file, TextSize::new(20))
                .is_empty()
        );
    }

    #[test]
    fn exact_site_resolution_does_not_expand_filtered_history() {
        let mut db = make_db();
        let caller_file = FileId::new(10);
        let earlier_member = make_member_id_with_kind(caller_file, 10, LuaSyntaxKind::IndexExpr);
        let later_member = make_member_id_with_kind(caller_file, 30, LuaSyntaxKind::IndexExpr);
        let owner = LuaMemberOwner::Type(LuaTypeDeclId::global("ExactSiteOwner"));
        let key = LuaMemberKey::name("field");
        let shared_scope = TextRange::new(TextSize::new(0), TextSize::new(100));

        db.get_member_index_mut().add_member(
            owner.clone(),
            LuaMember::new(
                earlier_member,
                key.clone(),
                LuaMemberFeature::FileDefine,
                None,
            ),
        );
        db.get_member_index_mut().add_member(
            owner,
            LuaMember::new(later_member, key, LuaMemberFeature::FileDefine, None),
        );
        db.get_member_index_mut()
            .set_member_function_scope_range(earlier_member, Some(shared_scope));
        db.get_member_index_mut()
            .set_member_function_scope_range(later_member, Some(shared_scope));
        db.get_member_index_mut()
            .add_function_scope_range(caller_file, shared_scope);
        db.get_type_index_mut().force_bind_type(
            earlier_member.into(),
            crate::LuaTypeCache::InferType(LuaType::String),
        );

        let item = LuaMemberIndexItem::One(later_member);
        let position = TextSize::new(20);
        let expanded = item
            .resolve_type_with_realm_at_offset(&db, &caller_file, position)
            .expect("ordinary resolution expands history");
        let exact = item
            .resolve_type_with_realm_at_offset_exact(&db, &caller_file, position)
            .expect("exact resolution keeps the filtered set");

        assert_eq!(expanded, LuaType::String);
        assert_eq!(exact, LuaType::Unknown);
    }

    #[test]
    fn visible_member_ids_at_offset_includes_later_file_define_in_other_function_scope() {
        let mut db = make_db();
        let caller_file = FileId::new(10);
        let earlier_member = make_member_id_with_kind(caller_file, 10, LuaSyntaxKind::IndexExpr);
        let later_member = make_member_id_with_kind(caller_file, 80, LuaSyntaxKind::IndexExpr);
        let owner = LuaMemberOwner::Type(LuaTypeDeclId::global("CrossFunctionOwner"));
        let key = LuaMemberKey::name("field");
        let use_scope = TextRange::new(TextSize::new(0), TextSize::new(40));
        let init_scope = TextRange::new(TextSize::new(50), TextSize::new(100));

        db.get_member_index_mut().add_member(
            owner.clone(),
            LuaMember::new(
                earlier_member,
                key.clone(),
                LuaMemberFeature::FileDefine,
                None,
            ),
        );
        db.get_member_index_mut().add_member(
            owner.clone(),
            LuaMember::new(
                later_member,
                key.clone(),
                LuaMemberFeature::FileDefine,
                None,
            ),
        );
        db.get_member_index_mut()
            .set_member_function_scope_range(earlier_member, Some(use_scope));
        db.get_member_index_mut()
            .set_member_function_scope_range(later_member, Some(init_scope));
        db.get_member_index_mut()
            .add_function_scope_range(caller_file, use_scope);
        db.get_member_index_mut()
            .add_function_scope_range(caller_file, init_scope);

        let item = LuaMemberIndexItem::Many(Box::new([earlier_member, later_member]));
        let visible =
            item.visible_member_ids_with_realm_at_offset(&db, &caller_file, TextSize::new(20));

        assert_eq!(visible, vec![earlier_member, later_member]);

        let collapsed = db
            .get_member_index()
            .get_member_item(&owner, &key)
            .expect("both runtime assignments stay in the slot");
        assert_eq!(
            collapsed,
            &LuaMemberIndexItem::Many(Box::new([earlier_member, later_member]))
        );
        let collapsed_visible =
            collapsed.visible_member_ids_with_realm_at_offset(&db, &caller_file, TextSize::new(20));
        assert_eq!(collapsed_visible, vec![earlier_member, later_member]);

        let future_only_member =
            make_member_id_with_kind(caller_file, 90, LuaSyntaxKind::IndexExpr);
        let future_owner = LuaMemberOwner::Type(LuaTypeDeclId::global("FutureCrossFunctionOwner"));
        db.get_member_index_mut().add_member(
            future_owner,
            LuaMember::new(
                future_only_member,
                LuaMemberKey::name("field"),
                LuaMemberFeature::FileDefine,
                None,
            ),
        );
        db.get_member_index_mut()
            .set_member_function_scope_range(future_only_member, Some(init_scope));
        let future_only = LuaMemberIndexItem::One(future_only_member)
            .visible_member_ids_with_realm_at_offset(&db, &caller_file, TextSize::new(20));
        assert_eq!(future_only, vec![future_only_member]);
    }

    #[test]
    fn visible_member_ids_at_offset_excludes_later_top_level_file_defines() {
        let mut db = make_db();
        let caller_file = FileId::new(10);
        let earlier_member = make_member_id_with_kind(caller_file, 10, LuaSyntaxKind::IndexExpr);
        let later_member = make_member_id_with_kind(caller_file, 30, LuaSyntaxKind::IndexExpr);
        let owner = LuaMemberOwner::Type(LuaTypeDeclId::global("TopLevelOrderOwner"));
        let key = LuaMemberKey::name("field");

        db.get_member_index_mut().add_member(
            owner.clone(),
            LuaMember::new(
                earlier_member,
                key.clone(),
                LuaMemberFeature::FileDefine,
                None,
            ),
        );
        db.get_member_index_mut().add_member(
            owner,
            LuaMember::new(later_member, key, LuaMemberFeature::FileDefine, None),
        );
        db.get_member_index_mut()
            .set_member_function_scope_range(earlier_member, None);
        db.get_member_index_mut()
            .set_member_function_scope_range(later_member, None);

        let item = LuaMemberIndexItem::Many(Box::new([earlier_member, later_member]));
        let visible =
            item.visible_member_ids_with_realm_at_offset(&db, &caller_file, TextSize::new(20));

        assert_eq!(visible, vec![earlier_member]);
    }

    #[test]
    fn visible_member_ids_at_offset_keeps_later_same_file_declarations() {
        let mut db = make_db();
        let caller_file = FileId::new(10);
        let declared_member = make_member_id_with_kind(caller_file, 30, LuaSyntaxKind::DocTagField);
        let owner = LuaMemberOwner::Type(LuaTypeDeclId::global("OrderInsensitiveOwner"));

        db.get_member_index_mut().add_member(
            owner,
            LuaMember::new(
                declared_member,
                LuaMemberKey::name("field"),
                LuaMemberFeature::FileFieldDecl,
                None,
            ),
        );

        let visible = LuaMemberIndexItem::One(declared_member)
            .visible_member_ids_with_realm_at_offset(&db, &caller_file, TextSize::new(20));

        assert_eq!(visible, vec![declared_member]);
    }

    #[test]
    fn visible_member_ids_at_offset_falls_back_to_assignment_history_when_latest_is_future() {
        let mut db = make_db();
        let caller_file = FileId::new(10);
        let earlier_member = make_member_id_with_kind(caller_file, 10, LuaSyntaxKind::IndexExpr);
        let later_member = make_member_id_with_kind(caller_file, 30, LuaSyntaxKind::IndexExpr);
        let owner = LuaMemberOwner::Type(LuaTypeDeclId::global("AssignmentHistoryOwner"));
        let key = LuaMemberKey::name("field");

        db.get_member_index_mut().add_member(
            owner.clone(),
            LuaMember::new(
                earlier_member,
                key.clone(),
                LuaMemberFeature::FileDefine,
                None,
            ),
        );
        db.get_member_index_mut().add_member(
            owner.clone(),
            LuaMember::new(
                later_member,
                key.clone(),
                LuaMemberFeature::FileDefine,
                None,
            ),
        );

        let item = db
            .get_member_index()
            .get_member_item(&owner, &key)
            .expect("both runtime assignments stay in the slot");
        assert_eq!(
            item,
            &LuaMemberIndexItem::Many(Box::new([earlier_member, later_member]))
        );

        let visible =
            item.visible_member_ids_with_realm_at_offset(&db, &caller_file, TextSize::new(20));

        assert_eq!(visible, vec![earlier_member]);
    }

    #[test]
    fn visible_member_ids_from_history_matches_expanded_assignment_history() {
        let mut db = make_db();
        let caller_file = FileId::new(10);
        let earlier_member = make_member_id_with_kind(caller_file, 10, LuaSyntaxKind::IndexExpr);
        let later_member = make_member_id_with_kind(caller_file, 30, LuaSyntaxKind::IndexExpr);
        let owner = LuaMemberOwner::Type(LuaTypeDeclId::global("PreExpandedHistoryOwner"));
        let key = LuaMemberKey::name("field");

        db.get_member_index_mut().add_member(
            owner.clone(),
            LuaMember::new(
                earlier_member,
                key.clone(),
                LuaMemberFeature::FileDefine,
                None,
            ),
        );
        db.get_member_index_mut().add_member(
            owner.clone(),
            LuaMember::new(
                later_member,
                key.clone(),
                LuaMemberFeature::FileDefine,
                None,
            ),
        );

        let latest_item = db
            .get_member_index()
            .get_member_item(&owner, &key)
            .expect("both runtime assignments stay in the slot");
        let pre_expanded_history =
            LuaMemberIndexItem::Many(Box::new([earlier_member, later_member]));

        let expanded_visible = latest_item.visible_member_ids_with_realm_at_offset(
            &db,
            &caller_file,
            TextSize::new(20),
        );
        let history_visible = pre_expanded_history
            .visible_member_ids_with_realm_at_offset_from_history(
                &db,
                &caller_file,
                TextSize::new(20),
            );

        assert_eq!(expanded_visible, vec![earlier_member]);
        assert_eq!(history_visible, expanded_visible);
    }

    #[test]
    fn visible_member_ids_at_offset_keeps_latest_assignment_when_it_is_visible() {
        let mut db = make_db();
        let caller_file = FileId::new(10);
        let earlier_member = make_member_id_with_kind(caller_file, 10, LuaSyntaxKind::IndexExpr);
        let later_member = make_member_id_with_kind(caller_file, 30, LuaSyntaxKind::IndexExpr);
        let owner = LuaMemberOwner::Type(LuaTypeDeclId::global("LatestAssignmentOwner"));
        let key = LuaMemberKey::name("field");

        db.get_member_index_mut().add_member(
            owner.clone(),
            LuaMember::new(
                earlier_member,
                key.clone(),
                LuaMemberFeature::FileDefine,
                None,
            ),
        );
        db.get_member_index_mut().add_member(
            owner.clone(),
            LuaMember::new(
                later_member,
                key.clone(),
                LuaMemberFeature::FileDefine,
                None,
            ),
        );

        let item = db
            .get_member_index()
            .get_member_item(&owner, &key)
            .expect("both runtime assignments stay in the slot");
        let visible =
            item.visible_member_ids_with_realm_at_offset(&db, &caller_file, TextSize::new(40));

        assert_eq!(visible, vec![later_member]);
    }

    #[test]
    fn select_member_ids_includes_annotated_from_lower_tier_when_highest_is_non_meta() {
        let mut db = make_db();
        let module_index = db.get_module_index_mut();

        let workspace_a = WorkspaceId::MAIN;
        let library_workspace = WorkspaceId { id: 4 };

        module_index.add_workspace_root_with_kind(
            Path::new("C:/Users/username/ProjectA").into(),
            workspace_a,
            WorkspaceKind::Main,
        );
        module_index.add_workspace_root_with_kind(
            Path::new("C:/Users/username/ProjectA/lua/lib").into(),
            library_workspace,
            WorkspaceKind::Library,
        );

        let caller_file = FileId::new(1);
        module_index.add_module_by_path(
            caller_file,
            "C:/Users/username/ProjectA/entities/letter/init.lua",
        );

        // Library file with annotated MetaMethodDecl (same as glua-api-snippets ents.lua)
        let library_file = FileId::new(2);
        module_index
            .add_module_by_path(library_file, "C:/Users/username/ProjectA/lua/lib/ents.lua");

        // Main workspace file with unannotated override (simulating DarkRP sh_workarounds.lua)
        let override_file = FileId::new(3);
        module_index.add_module_by_path(
            override_file,
            "C:/Users/username/ProjectA/gamemode/modules/workarounds/sh_workarounds.lua",
        );

        let library_member = make_member_id(library_file, 1);
        let override_member = make_member_id(override_file, 2);
        let owner = LuaMemberOwner::Type(LuaTypeDeclId::global("ents"));

        // Annotated MetaMethodDecl in library
        db.get_member_index_mut().add_member(
            owner.clone(),
            LuaMember::new(
                library_member,
                LuaMemberKey::name("Create"),
                LuaMemberFeature::MetaMethodDecl,
                None,
            ),
        );
        // Unannotated FileMethodDecl in main (DarkRP override)
        db.get_member_index_mut().add_member(
            owner,
            LuaMember::new(
                override_member,
                LuaMemberKey::name("Create"),
                LuaMemberFeature::FileMethodDecl,
                None,
            ),
        );

        // Caller file is shared realm (entities/letter/ pattern)
        // Library file is shared realm (top-level ents.lua)
        // Override file is server realm (inside `if SERVER then`)
        set_file_realms(
            &mut db,
            &[
                (caller_file, GmodRealm::Shared),
                (library_file, GmodRealm::Shared),
                (override_file, GmodRealm::Server),
            ],
        );

        // GMod must be enabled for realm filtering to work
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        db.get_module_index_mut().update_config(Arc::new(emmyrc));

        let selected = select_member_ids_by_workspace_and_realm(
            &db,
            &caller_file,
            vec![
                (priority(0), vec![override_member]),
                (priority(1), vec![library_member]),
            ],
            GmodRealm::Shared,
        );

        // Verify BOTH members are returned — the annotated library member
        // must be included even though it's in a lower-priority tier, because
        // the higher-priority tier has only unannotated members.
        assert!(
            selected.contains(&library_member),
            "annotated MetaMethodDecl from library workspace should be included \
             even when an unannotated FileMethodDecl exists in the main workspace"
        );
        assert!(
            selected.contains(&override_member),
            "main-workspace FileMethodDecl override should still be included"
        );
    }

    #[test]
    fn select_member_ids_does_not_skip_first_compatible_library_for_metadata() {
        let mut db = make_db();
        let module_index = db.get_module_index_mut();
        let first_library = WorkspaceId { id: 3 };
        let second_library = WorkspaceId { id: 4 };

        module_index.add_workspace_root_with_kind(
            Path::new("C:/Project").into(),
            WorkspaceId::MAIN,
            WorkspaceKind::Main,
        );
        module_index.add_workspace_root_with_kind(
            Path::new("C:/Libraries/first").into(),
            first_library,
            WorkspaceKind::Library,
        );
        module_index.add_workspace_root_with_kind(
            Path::new("C:/Libraries/second").into(),
            second_library,
            WorkspaceKind::Library,
        );

        let caller_file = FileId::new(1);
        let main_file = FileId::new(2);
        let first_library_file = FileId::new(3);
        let second_library_file = FileId::new(4);
        module_index.add_module_by_path(caller_file, "C:/Project/init.lua");
        module_index.add_module_by_path(main_file, "C:/Project/override.lua");
        module_index.add_module_by_path(first_library_file, "C:/Libraries/first/api.lua");
        module_index.add_module_by_path(second_library_file, "C:/Libraries/second/api.lua");

        let main_member = make_member_id(main_file, 1);
        let first_library_member = make_member_id(first_library_file, 2);
        let second_library_member = make_member_id(second_library_file, 3);
        let owner = LuaMemberOwner::Type(LuaTypeDeclId::global("Example"));
        let key = LuaMemberKey::name("Read");

        for (member_id, feature) in [
            (main_member, LuaMemberFeature::FileMethodDecl),
            (first_library_member, LuaMemberFeature::FileMethodDecl),
            (second_library_member, LuaMemberFeature::MetaMethodDecl),
        ] {
            db.get_member_index_mut().add_member(
                owner.clone(),
                LuaMember::new(member_id, key.clone(), feature, None),
            );
        }
        set_file_realms(
            &mut db,
            &[
                (caller_file, GmodRealm::Shared),
                (main_file, GmodRealm::Shared),
                (first_library_file, GmodRealm::Shared),
                (second_library_file, GmodRealm::Shared),
            ],
        );

        let selected = select_member_ids_by_workspace_and_realm(
            &db,
            &caller_file,
            vec![
                (priority(0), vec![main_member]),
                (
                    WorkspaceResolutionKey::new(1, 1, first_library),
                    vec![first_library_member],
                ),
                (
                    WorkspaceResolutionKey::new(1, 2, second_library),
                    vec![second_library_member],
                ),
            ],
            GmodRealm::Shared,
        );

        assert_eq!(selected, vec![main_member]);
    }
}
