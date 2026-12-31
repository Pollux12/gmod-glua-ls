mod cache;
mod decl;
mod generic;
pub(crate) mod gmod_call_effect;
mod gmod_hook_owner;
mod gmod_vgui_context;
mod guard;
mod infer;
mod member;
mod nullable;
mod overload_resolve;
mod reference;
mod semantic_info;
mod type_check;
mod visibility;

use rustc_hash::FxHashMap;
use std::sync::{Arc, Mutex, MutexGuard};

/// Test-only work counters, re-exported so scaling guards can assert on the
/// amount of work rather than on how long it took.
#[cfg(test)]
pub(crate) use infer::CONSTANT_EXPR_CLASSIFICATIONS;
#[cfg(test)]
pub(crate) use infer::narrow::get_type_at_flow::BASELINE_FLOW_WALKS;
#[cfg(test)]
pub(crate) use member::INSTALLED_DEFINITION_RHS_INFERENCES;

pub(crate) use cache::MemoFootprint;
pub(crate) use cache::detach_transaction;
pub use cache::{
    CacheEntry, CacheOptions, LuaAnalysisPhase, LuaInferCache, ScriptedSingletons, VarRefCacheKey,
    VarRefCacheRootKey,
};
pub(crate) use decl::value::{
    decl_value_expr, known_signature_id, local_initializer_expr, local_name_closure_signature_id,
    local_name_value, metatable_member_owner, semantic_decl_closure_signature_id,
    semantic_decl_signature_id, semantic_decl_value, semantic_decl_value_expr,
};
pub use decl::{enum_variable_is_param, parse_require_module_info};
use glua_parser::{
    LuaAssignStat, LuaAstNode, LuaAstToken, LuaCallExpr, LuaChunk, LuaClosureExpr, LuaDocType,
    LuaExpr, LuaIndexExpr, LuaIndexKey, LuaIndexMemberExpr, LuaNameExpr, LuaParseError,
    LuaSyntaxKind, LuaSyntaxNode, LuaSyntaxToken, LuaTableExpr, LuaTokenKind, LuaVarExpr,
};
pub(crate) use gmod_vgui_context::{
    find_latest_decl_write_before_position, is_broad_panel_type, literal_name_prefix,
    prefixed_panel_name_type, registered_vgui_method_param_is_own_class,
    resolve_registered_vgui_method_context, resolve_registered_vgui_method_context_for_func,
};
pub(crate) use infer::check_iter_var_range;
pub(crate) use infer::get_prefix_expr_signature_id;
pub(crate) use infer::infer_binary_expr_and;
pub(crate) use infer::infer_bind_value_type;
use infer::infer_call_arg_expr_list_types;
pub(crate) use infer::infer_expr_list_types;
pub(crate) use infer::infer_expr_list_value_type_at;
pub use infer::infer_index_expr;
pub(crate) use infer::infer_local_context_value_type;
pub(crate) use infer::infer_member_by_member_key;
pub(crate) use infer::local_call_reference_expectations;
pub(crate) use infer::narrow::{InferConditionFlow, apply_cast};
pub use infer::narrow::{
    explicit_param_string_default_reaches_flow, inferred_string_default_reaches_flow,
};
pub(crate) use infer::narrow::{
    get_var_ref_type, infer_true_condition_narrowing, infer_var_type_at_closure_end,
    infer_var_type_at_node, type_name_test,
};
pub(crate) use infer::pairs_iter_value_registry_path;
pub(crate) use infer::presence_guard_target;
pub(crate) use infer::resolve_decl_backed_global_path_member_type;
pub(crate) use infer::resolve_type_text;
pub(crate) use infer::setmetatable_target_of_literal;
pub(crate) use infer::stands_in_bind_context;
pub(crate) use infer::table_backing_range_from_expr;
pub(crate) use infer::{
    AccessPaths, keep_access_paths, restore_access_path_snapshot, stop_keeping_access_paths,
    take_access_path_snapshot, with_access_paths,
};
pub(crate) use infer::{code_index_function, index_function_is_open};
pub(crate) use infer::{declaring_for_range, try_infer_enclosing_for_range_iter_type};
pub use infer::{infer_table_field_value_should_be, infer_table_should_be};
pub(crate) use infer::{type_guard_target_expr, type_returns_never};
use lsp_types::Uri;
pub use member::LuaMemberInfo;
pub use member::find_index_operations;
use member::find_member_origin_owner;
pub(crate) use member::find_members;
pub(crate) use member::get_buildin_type_map_type_id;
pub use member::get_member_map;
pub use member::get_member_value_expr;
pub(crate) use member::infer_raw_member_type_with_cache;
pub(crate) use member::merge_open_table_types;
pub(crate) use member::{AccessKeyMatcher, member_key_matches_type};
pub(crate) use member::{MetatableIndexField, find_metatable_index_field};
pub(crate) use member::{
    cached_visible_super_types, visible_super_types_in_workspace_for_file_at_offset,
};
pub(crate) use member::{
    dynamic_field_type_without, holds_base_class_table, is_base_class_local,
    resolve_dynamic_field_member,
};
pub(crate) use member::{has_owner_raw_member_with_realm, infer_owner_raw_member_type_with_realm};
pub(crate) use nullable::is_nullable;
use reference::is_reference_to;
use rowan::{NodeOrToken, TextRange};
pub(crate) use semantic_info::{
    SemanticDeclGuard, infer_expr_semantic_decl, infer_node_semantic_decl, resolve_global_decl_id,
    try_infer_expr_semantic_decl,
};
pub use semantic_info::{SemanticInfo, SemanticInfoOrigin};
use semantic_info::{
    infer_expr_semantic_info, infer_node_semantic_info, infer_token_semantic_decl,
    infer_token_semantic_info,
};
pub(crate) use type_check::is_sub_type_of;
pub(crate) use type_check::{check_type_compact, get_base_type_id};
pub use visibility::check_export_visibility;
use visibility::check_visibility;

pub use crate::semantic::member::{
    find_member_origin_owner_at_offset, find_members_with_key,
    find_members_with_key_in_workspace_for_file,
    find_members_with_key_in_workspace_for_file_at_offset,
};
use crate::semantic::type_check::{
    check_type_compact_detail, check_type_compact_detail_with_member_facts,
    check_type_compact_for_file,
};
use crate::{
    Emmyrc, LuaDocument, LuaInferenceConfidence, LuaInferenceProvenanceKind, LuaMemberOwner,
    LuaSemanticDeclId, LuaTypeFact, ModuleInfo, db_index::LuaTypeDeclId,
};
use crate::{
    FileId,
    db_index::{DbIndex, LuaType},
};
use crate::{
    LuaDeclId, LuaFunctionType, LuaMemberId, LuaMemberKey, LuaSignatureId, LuaTypeCache,
    LuaTypeOwner,
};
pub use generic::*;
pub use gmod_hook_owner::{BUILTIN_HOOK_OWNERS, gmod_hook_owner_group, gmod_hook_owner_group_of};
pub use guard::{InferGuard, InferGuardRef};
pub use infer::InferFailReason;
pub(crate) use infer::floors_unsettled;
pub(crate) use infer::infer_authoritative_method_self_type;
pub use infer::infer_call_expr_func;
pub(crate) use infer::infer_enclosing_self_type;
pub(crate) use infer::is_authoritative_self_receiver_type;
pub(crate) use infer::is_concrete_self_receiver_type;
pub(crate) use infer::remove_false_or_nil;
pub(crate) use infer::type_decl_is_vgui_panel;
pub(crate) use infer::{CalledFunction, infer_called_function};
pub(crate) use infer::{ParamInferenceSource, infer_param_is_weak, infer_param_source};
pub use infer::{SelfRefId, VarRefId, VarRefRootId};
pub(crate) use infer::{
    condition_has_concrete_type_evidence, condition_nominal_type, contains_gmod_null_type,
    get_var_expr_var_ref_id, getter_access_path, gmod_null_type, is_gmod_null_entity_candidate,
    narrowing_root_decl, raw_get_access_path, respell_path_root,
};
pub(crate) use infer::{infer_expr, infer_literal_expr};
pub use infer::{infer_param, infer_param_with_cache};
use overload_resolve::resolve_signature;
pub use semantic_info::SemanticDeclLevel;
pub use type_check::{TypeCheckFailReason, TypeCheckResult};

pub use generic::get_keyof_members;
pub use infer::{DocTypeInferContext, infer_doc_type};

/// Recursively unwrap parenthesised expressions to extract the underlying
/// `LuaNameExpr`, if any. Returns `None` if the expression (after fully
/// unwrapping parens) is not a name expression.
pub(crate) fn unwrap_paren_to_name_expr(expr: &LuaExpr) -> Option<LuaNameExpr> {
    match expr {
        LuaExpr::NameExpr(name_expr) => Some(name_expr.clone()),
        LuaExpr::ParenExpr(paren_expr) => unwrap_paren_to_name_expr(&paren_expr.get_expr()?),
        _ => None,
    }
}

/// `expr` without the parentheses around it.
pub(crate) fn without_parens(mut expr: LuaExpr) -> LuaExpr {
    loop {
        let LuaExpr::ParenExpr(paren) = &expr else {
            return expr;
        };
        let Some(inner) = paren.get_expr() else {
            return expr;
        };
        expr = inner;
    }
}

pub(crate) fn infer_expr_fact_with_cache(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    expr: LuaExpr,
) -> LuaTypeFact {
    let call_contract_authority = declared_call_contract_authority(db, cache, &expr);
    let semantic_decl = infer_expr_semantic_decl(
        db,
        cache,
        expr.clone(),
        SemanticDeclGuard::default(),
        SemanticDeclLevel::NoTrace,
    );
    let fact = infer_expr_semantic_info(db, cache, expr, semantic_decl)
        .inference_fact()
        .clone();
    match call_contract_authority {
        DeclaredCallContractAuthority::Independent => LuaTypeFact::from_normalized_parts(
            fact.typ().clone(),
            LuaInferenceConfidence::Certain,
            Some(LuaInferenceProvenanceKind::ExplicitAnnotation),
            Arc::from([]),
        ),
        DeclaredCallContractAuthority::ReceiverDependent(receiver_fact) => {
            LuaTypeFact::from_normalized_parts(
                fact.typ().clone(),
                LuaInferenceConfidence::Anchored,
                None,
                receiver_fact.provenance().into(),
            )
        }
        DeclaredCallContractAuthority::NotDeclared => fact,
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum DeclaredCallContractAuthority {
    Independent,
    ReceiverDependent(LuaTypeFact),
    NotDeclared,
}

fn declared_call_contract_authority(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    expr: &LuaExpr,
) -> DeclaredCallContractAuthority {
    let LuaExpr::CallExpr(call) = expr else {
        return DeclaredCallContractAuthority::NotDeclared;
    };
    let Some(prefix) = call.get_prefix_expr() else {
        return DeclaredCallContractAuthority::NotDeclared;
    };
    let Ok(prefix_type) = infer::infer_expr(db, cache, prefix.clone()) else {
        return DeclaredCallContractAuthority::NotDeclared;
    };
    let is_declared = match &prefix_type {
        LuaType::DocFunction(_) => true,
        LuaType::Signature(signature_id) => {
            db.get_signature_index()
                .get_called(signature_id)
                .is_some_and(|signature| {
                    signature.has_documented_return() && !signature.return_docs().is_empty()
                })
                || infer::signature_call_selects_declared_overload(
                    db,
                    cache,
                    *signature_id,
                    call.clone(),
                )
        }
        _ => false,
    };
    if !is_declared {
        return DeclaredCallContractAuthority::NotDeclared;
    }

    let LuaExpr::IndexExpr(index) = prefix else {
        return DeclaredCallContractAuthority::Independent;
    };
    let Some(LuaSemanticDeclId::Member(member_id)) = infer_expr_semantic_decl(
        db,
        cache,
        LuaExpr::IndexExpr(index.clone()),
        SemanticDeclGuard::default(),
        SemanticDeclLevel::NoTrace,
    ) else {
        return DeclaredCallContractAuthority::Independent;
    };
    let Some(member_owner) = db.get_member_index().get_member_owner(&member_id) else {
        return DeclaredCallContractAuthority::Independent;
    };
    let member_owner = member_owner.clone();
    let expected_receiver_type = match &member_owner {
        LuaMemberOwner::Type(owner_id) => Some(LuaType::Ref(owner_id.clone())),
        LuaMemberOwner::Element(range) => Some(LuaType::TableConst(range.clone())),
        // A global path's table has no type of its own; the receiver is
        // compared to it as an owner below.
        LuaMemberOwner::GlobalPath(_) => None,
        LuaMemberOwner::LocalUnresolve => return DeclaredCallContractAuthority::Independent,
    };
    let Some(receiver) = index.get_prefix_expr() else {
        return DeclaredCallContractAuthority::Independent;
    };
    let receiver_fact = infer_expr_fact_with_cache(db, cache, receiver);
    let receiver_owner = match receiver_fact.typ() {
        LuaType::TableConst(range) => Some(range.clone()),
        LuaType::Instance(instance) => Some(instance.get_range().clone()),
        _ => None,
    }
    .map(|range| {
        db.get_member_index()
            .canonical_owner(LuaMemberOwner::Element(range))
    });
    if receiver_fact.confidence() >= LuaInferenceConfidence::Certain
        && (expected_receiver_type.is_some_and(|expected_receiver_type| {
            check_type_compact(db, receiver_fact.typ(), &expected_receiver_type).is_ok()
        }) || receiver_owner == Some(member_owner))
    {
        DeclaredCallContractAuthority::Independent
    } else {
        DeclaredCallContractAuthority::ReceiverDependent(receiver_fact)
    }
}

pub(crate) fn is_doc_tag_table_const(root: &LuaSyntaxNode, range: TextRange) -> bool {
    let mut node = match root.covering_element(range) {
        NodeOrToken::Node(node) => Some(node),
        NodeOrToken::Token(token) => token.parent(),
    };

    while let Some(current) = node {
        if !current.text_range().contains_range(range) {
            return false;
        }
        if current.text_range() == range && LuaDocType::can_cast(current.kind().into()) {
            return current.parent().is_some_and(|parent| {
                matches!(
                    parent.kind().into(),
                    LuaSyntaxKind::DocTagAs | LuaSyntaxKind::DocTagType
                )
            });
        }
        node = current.parent();
    }

    false
}

#[derive(Debug)]
pub struct LuaInferCacheCell {
    inner: Mutex<LuaInferCache>,
}

impl LuaInferCacheCell {
    fn new(cache: LuaInferCache) -> Self {
        Self {
            inner: Mutex::new(cache),
        }
    }

    pub fn borrow_mut(&self) -> MutexGuard<'_, LuaInferCache> {
        // Keep analysis available even if a previous holder panicked while mutating the cache.
        self.inner
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
    }
}

#[derive(Debug)]
pub struct SemanticModel<'a> {
    file_id: FileId,
    db: &'a DbIndex,
    infer_cache: LuaInferCacheCell,
    emmyrc: Arc<Emmyrc>,
    root: LuaChunk,
}

impl<'a> SemanticModel<'a> {
    pub fn new(
        file_id: FileId,
        db: &'a DbIndex,
        mut infer_config: LuaInferCache,
        emmyrc: Arc<Emmyrc>,
        root: LuaChunk,
    ) -> Self {
        infer_config.mark_model_root();
        Self {
            file_id,
            db,
            infer_cache: LuaInferCacheCell::new(infer_config),
            emmyrc,
            root,
        }
    }

    /// Forgets every inferred value whose reads do not vouch for it: it may
    /// depend on what was asked before it.
    pub(crate) fn forget_local_memos(&self) {
        self.infer_cache.borrow_mut().clear();
    }

    pub fn set_analysis_phase(&self, phase: LuaAnalysisPhase) {
        self.infer_cache.borrow_mut().set_phase(phase);
    }

    pub fn get_document(&'_ self) -> LuaDocument<'_> {
        self.db
            .get_vfs()
            .get_document(&self.file_id)
            .expect("always exists")
    }

    pub fn get_module(&self) -> Option<&ModuleInfo> {
        self.db.get_module_index().get_module(self.file_id)
    }

    pub fn get_document_by_file_id(&'_ self, file_id: FileId) -> Option<LuaDocument<'_>> {
        self.db.get_vfs().get_document(&file_id)
    }

    pub fn get_document_by_uri(&'_ self, uri: &Uri) -> Option<LuaDocument<'_>> {
        let file_id = self.db.get_vfs().get_file_id(uri)?;
        self.db.get_vfs().get_document(&file_id)
    }

    pub fn get_root_by_file_id(&self, file_id: FileId) -> Option<LuaChunk> {
        Some(
            self.db
                .get_vfs()
                .get_syntax_tree(&file_id)?
                .get_chunk_node(),
        )
    }

    /// The closure `signature_id` is the signature of, if it is one.
    pub fn get_signature_closure(&self, signature_id: LuaSignatureId) -> Option<LuaClosureExpr> {
        let file_id = signature_id.get_file_id();
        self.db
            .get_vfs()
            .syntax_tree_around(&file_id, TextRange::empty(signature_id.get_position()))?
            .get_red_root()
            .token_at_offset(signature_id.get_position())
            .right_biased()?
            .parent_ancestors()
            .find_map(LuaClosureExpr::cast)
            .filter(|closure| LuaSignatureId::from_closure(file_id, closure) == signature_id)
    }

    pub fn get_file_parse_error(&self) -> Option<Vec<LuaParseError>> {
        self.db.get_vfs().get_file_parse_error(&self.file_id)
    }

    pub fn infer_expr(&self, expr: LuaExpr) -> Result<LuaType, InferFailReason> {
        infer_expr(self.db, &mut self.infer_cache.borrow_mut(), expr)
    }

    pub fn infer_expr_fact(&self, expr: LuaExpr) -> LuaTypeFact {
        let mut cache = self.infer_cache.borrow_mut();
        let semantic_decl = infer_expr_semantic_decl(
            self.db,
            &mut cache,
            expr.clone(),
            SemanticDeclGuard::default(),
            SemanticDeclLevel::NoTrace,
        );
        infer_expr_semantic_info(self.db, &mut cache, expr, semantic_decl)
            .inference_fact()
            .clone()
    }

    pub fn infer_table_should_be(&self, table: LuaTableExpr) -> Option<LuaType> {
        infer_table_should_be(self.db, &mut self.infer_cache.borrow_mut(), table).ok()
    }

    pub fn get_member_infos(&self, prefix_type: &LuaType) -> Option<Vec<LuaMemberInfo>> {
        let module_index = self.db.get_module_index();
        if let Some(workspace_id) = module_index.get_workspace_id(self.file_id) {
            return member::find_members_in_workspace_for_file(
                self.db,
                prefix_type,
                workspace_id,
                self.file_id,
            );
        }

        find_members(self.db, prefix_type)
    }

    pub fn get_member_infos_at_offset(
        &self,
        prefix_type: &LuaType,
        position_offset: rowan::TextSize,
    ) -> Option<Vec<LuaMemberInfo>> {
        let module_index = self.db.get_module_index();
        if let Some(workspace_id) = module_index.get_workspace_id(self.file_id) {
            return member::find_members_in_workspace_for_file_at_offset(
                self.db,
                prefix_type,
                workspace_id,
                self.file_id,
                position_offset,
            );
        }

        find_members(self.db, prefix_type)
    }

    pub fn get_member_info_with_key(
        &self,
        prefix_type: &LuaType,
        member_key: LuaMemberKey,
        find_all: bool,
    ) -> Option<Vec<LuaMemberInfo>> {
        let module_index = self.db.get_module_index();
        if let Some(workspace_id) = module_index.get_workspace_id(self.file_id) {
            return member::find_members_with_key_in_workspace_for_file(
                self.db,
                prefix_type,
                member_key,
                find_all,
                workspace_id,
                self.file_id,
            );
        }

        find_members_with_key(self.db, prefix_type, member_key, find_all)
    }

    pub fn get_member_info_with_key_at_offset(
        &self,
        prefix_type: &LuaType,
        member_key: LuaMemberKey,
        find_all: bool,
        position_offset: rowan::TextSize,
    ) -> Option<Vec<LuaMemberInfo>> {
        let module_index = self.db.get_module_index();
        if let Some(workspace_id) = module_index.get_workspace_id(self.file_id) {
            return member::find_members_with_key_in_workspace_for_file_at_offset(
                self.db,
                prefix_type,
                member_key,
                find_all,
                workspace_id,
                self.file_id,
                position_offset,
            );
        }

        find_members_with_key(self.db, prefix_type, member_key, find_all)
    }

    /// The class the global `name` names in this file: the one a
    /// scripted-class scope binds it to, such as the gamemode class `GM` names
    /// inside a gamemode folder, else the global class of that name.
    pub fn resolve_global_class(&self, name: &str) -> LuaTypeDeclId {
        infer::resolve_global_singleton_scripted_type_decl_id(
            self.db,
            &mut self.infer_cache.borrow_mut(),
            name,
        )
        .unwrap_or_else(|| LuaTypeDeclId::global(name))
    }

    pub fn get_member_info_map(
        &self,
        prefix_type: &LuaType,
    ) -> Option<FxHashMap<LuaMemberKey, Vec<LuaMemberInfo>>> {
        let module_index = self.db.get_module_index();
        if let Some(workspace_id) = module_index.get_workspace_id(self.file_id) {
            return member::get_member_map_in_workspace_for_file(
                self.db,
                prefix_type,
                workspace_id,
                self.file_id,
            );
        }

        get_member_map(self.db, prefix_type)
    }

    pub fn get_member_info_map_at_offset(
        &self,
        prefix_type: &LuaType,
        position_offset: rowan::TextSize,
    ) -> Option<FxHashMap<LuaMemberKey, Vec<LuaMemberInfo>>> {
        let module_index = self.db.get_module_index();
        if let Some(workspace_id) = module_index.get_workspace_id(self.file_id) {
            return member::get_member_map_in_workspace_for_file_at_offset(
                self.db,
                prefix_type,
                workspace_id,
                self.file_id,
                position_offset,
            );
        }

        get_member_map(self.db, prefix_type)
    }

    pub fn type_check(&self, source: &LuaType, compact_type: &LuaType) -> TypeCheckResult {
        check_type_compact_for_file(self.db, self.file_id, source, compact_type)
    }

    pub fn type_check_detail(&self, source: &LuaType, compact_type: &LuaType) -> TypeCheckResult {
        check_type_compact_detail(self.db, self.file_id, source, compact_type)
    }

    pub fn type_check_expr_detail(
        &self,
        source: &LuaType,
        compact_expr: &LuaExpr,
    ) -> TypeCheckResult {
        let compact_fact = self.infer_expr_fact(compact_expr.clone());
        self.type_check_expr_detail_with_type(source, compact_fact.typ(), compact_expr)
    }

    pub(crate) fn type_check_expr_detail_with_type(
        &self,
        source: &LuaType,
        compact_type: &LuaType,
        compact_expr: &LuaExpr,
    ) -> TypeCheckResult {
        let mut member_facts = FxHashMap::default();
        self.collect_table_expr_member_facts(compact_expr, &mut member_facts);
        let runtime_compact_type = self.infer_closure_body_type_for_check(compact_expr);
        check_type_compact_detail_with_member_facts(
            self.db,
            self.file_id,
            source,
            runtime_compact_type.as_ref().unwrap_or(compact_type),
            member_facts,
        )
    }

    fn infer_closure_body_type_for_check(&self, expr: &LuaExpr) -> Option<LuaType> {
        let closure = LuaClosureExpr::cast(expr.syntax().clone())?;
        crate::compilation::analyzer::infer_closure_body_function_type(
            self.db,
            &mut self.infer_cache.borrow_mut(),
            &closure,
        )
    }

    fn collect_table_expr_member_facts(
        &self,
        expr: &LuaExpr,
        member_facts: &mut FxHashMap<LuaMemberId, LuaTypeFact>,
    ) {
        let Some(table_expr) = LuaTableExpr::cast(expr.syntax().clone()) else {
            return;
        };

        for field in table_expr.get_fields() {
            let Some(value_expr) = field.get_value_expr() else {
                continue;
            };
            let member_id = LuaMemberId::new(field.get_syntax_id(), self.file_id);
            let fact = self.infer_expr_fact(value_expr.clone());
            let fact = match self.infer_closure_body_type_for_check(&value_expr) {
                Some(typ) => fact.with_runtime_type(typ),
                None => fact,
            };
            member_facts.insert(member_id, fact);
            self.collect_table_expr_member_facts(&value_expr, member_facts);
        }
    }

    pub fn infer_call_expr_func(
        &self,
        call_expr: LuaCallExpr,
        arg_count: Option<usize>,
    ) -> Option<Arc<LuaFunctionType>> {
        let prefix_expr = call_expr.get_prefix_expr()?;
        let mut cache = self.infer_cache.borrow_mut();
        let call_expr_type = infer_expr(self.db, &mut cache, prefix_expr).ok()?;
        infer_call_expr_func(
            self.db,
            &mut cache,
            call_expr,
            call_expr_type,
            &InferGuard::new(),
            arg_count,
        )
        .ok()
    }

    /// [`Self::infer_call_expr_func`] for a reader that knows the type
    /// `callee` of what is called and may not need every param.
    pub(crate) fn infer_called_function(
        &self,
        call_expr: LuaCallExpr,
        callee: LuaType,
    ) -> Option<CalledFunction> {
        let mut cache = self.infer_cache.borrow_mut();
        infer_called_function(self.db, &mut cache, call_expr, callee).ok()
    }

    /// Infers the types of an expression list; the last expression triggers multi-value inference
    pub fn infer_expr_list_types(
        &self,
        exprs: &[LuaExpr],
        var_count: Option<usize>,
    ) -> Vec<(LuaType, TextRange)> {
        let cache = &mut self.infer_cache.borrow_mut();
        infer_expr_list_types(self.db, cache, exprs, var_count, |db, cache, expr| {
            Ok(infer_expr(db, cache, expr).unwrap_or(LuaType::Unknown))
        })
        .unwrap_or_default()
    }

    pub fn infer_expr_list_value_type_at(
        &self,
        exprs: &[LuaExpr],
        value_idx: usize,
    ) -> Option<LuaType> {
        infer_expr_list_value_type_at(
            self.db,
            &mut self.infer_cache.borrow_mut(),
            exprs,
            value_idx,
        )
        .ok()
        .flatten()
    }

    /// Returns the value assigned to `target` by a plain `=` assignment.
    ///
    /// Raw expression inference for an assignment target intentionally observes the incoming
    /// flow state. Editor features that describe the write itself can use this projection without
    /// changing that flow contract. Compound assignments are excluded until their operator-result
    /// semantics can be projected.
    pub fn infer_plain_assignment_target_value(&self, target: &LuaVarExpr) -> Option<LuaType> {
        let assign_stat = LuaAssignStat::cast(target.syntax().parent()?)?;
        if assign_stat.get_assign_op()?.get_token_kind() != LuaTokenKind::TkAssign {
            return None;
        }

        let (vars, exprs) = assign_stat.get_var_and_expr_list();
        let target_idx = vars
            .iter()
            .position(|candidate| candidate.syntax() == target.syntax())?;
        self.infer_expr_list_value_type_at(&exprs, target_idx)
    }

    /// Returns the doc-annotated type bound to `target` when it is the left
    /// side of a plain `=` assignment whose statement carries a binding doc
    /// tag (e.g. `---@type GlideWheelBoneConfig[]` on `ENT.WheelBones = nil`).
    ///
    /// The annotation owns the target owner's type cache, so features that
    /// describe the write itself can prefer this over
    /// [`Self::infer_plain_assignment_target_value`], which projects the raw
    /// RHS (`nil` for an annotation-only delete).
    pub fn plain_assignment_target_doc_type(&self, target: &LuaVarExpr) -> Option<LuaType> {
        let assign_stat = LuaAssignStat::cast(target.syntax().parent()?)?;
        if assign_stat.get_assign_op()?.get_token_kind() != LuaTokenKind::TkAssign {
            return None;
        }

        let (vars, _) = assign_stat.get_var_and_expr_list();
        let var_idx = vars
            .iter()
            .position(|candidate| candidate.syntax() == target.syntax())?;
        if !crate::compilation::analyzer::assign_stat_var_carries_doc_type(&assign_stat, var_idx) {
            return None;
        }

        let owner = match target {
            LuaVarExpr::NameExpr(name_expr) => LuaTypeOwner::Decl(LuaDeclId::new(
                self.file_id,
                name_expr.get_name_token()?.get_position(),
            )),
            LuaVarExpr::IndexExpr(index_expr) => {
                LuaTypeOwner::Member(LuaMemberId::new(index_expr.get_syntax_id(), self.file_id))
            }
        };
        match self.db.get_type_index().get_type_cache(&owner)? {
            LuaTypeCache::DocType(typ) => Some(typ.clone()),
            LuaTypeCache::InferType(_) => None,
        }
    }

    pub fn infer_call_arg_expr_list_types(
        &self,
        call_expr: LuaCallExpr,
        var_count: Option<usize>,
    ) -> Arc<[(LuaType, TextRange)]> {
        infer_call_arg_expr_list_types(
            self.db,
            &mut self.infer_cache.borrow_mut(),
            call_expr,
            var_count,
        )
    }

    /// Infers the type a value is already bound to (not the type of the value itself). For example, inferring the left value type from the right value, or the function parameter type from call arguments
    pub fn infer_bind_value_type(&self, expr: LuaExpr) -> Option<LuaType> {
        infer_bind_value_type(self.db, &mut self.infer_cache.borrow_mut(), expr)
    }

    pub fn get_semantic_info(
        &self,
        node_or_token: NodeOrToken<LuaSyntaxNode, LuaSyntaxToken>,
    ) -> Option<SemanticInfo> {
        match node_or_token {
            NodeOrToken::Node(node) => {
                infer_node_semantic_info(self.db, &mut self.infer_cache.borrow_mut(), node)
            }
            NodeOrToken::Token(token) => {
                infer_token_semantic_info(self.db, &mut self.infer_cache.borrow_mut(), token)
            }
        }
    }

    pub fn find_decl(
        &self,
        node_or_token: NodeOrToken<LuaSyntaxNode, LuaSyntaxToken>,
        level: SemanticDeclLevel,
    ) -> Option<LuaSemanticDeclId> {
        match node_or_token {
            NodeOrToken::Node(node) => {
                infer_node_semantic_decl(self.db, &mut self.infer_cache.borrow_mut(), node, level)
            }
            NodeOrToken::Token(token) => {
                infer_token_semantic_decl(self.db, &mut self.infer_cache.borrow_mut(), token, level)
            }
        }
    }

    pub fn is_reference_to(
        &self,
        node: LuaSyntaxNode,
        semantic_decl_id: LuaSemanticDeclId,
        level: SemanticDeclLevel,
    ) -> bool {
        is_reference_to(
            self.db,
            &mut self.infer_cache.borrow_mut(),
            node,
            semantic_decl_id,
            level,
        )
        .unwrap_or(false)
    }

    pub fn is_semantic_visible(
        &self,
        token: LuaSyntaxToken,
        property_owner: LuaSemanticDeclId,
    ) -> bool {
        check_visibility(
            self.db,
            self.file_id,
            &self.emmyrc,
            &mut self.infer_cache.borrow_mut(),
            token,
            property_owner,
        )
        .unwrap_or(true)
    }

    pub fn is_sub_type_of(
        &self,
        sub_type_ref_id: &LuaTypeDeclId,
        super_type_ref_id: &LuaTypeDeclId,
    ) -> bool {
        is_sub_type_of(self.db, sub_type_ref_id, super_type_ref_id)
    }

    /// The members named `key` that subtypes of `type_id` define, one per
    /// subtype, ordered by subtype name.
    pub fn get_subtype_members_for_key(
        &self,
        type_id: &LuaTypeDeclId,
        key: &LuaMemberKey,
    ) -> Vec<(LuaTypeDeclId, LuaMemberId)> {
        let member_index = self.db.get_member_index();
        let mut owners = member_index
            .get_current_members_for_key(key)
            .into_iter()
            .filter_map(
                |member| match member_index.get_current_owner(&member.get_id())? {
                    LuaMemberOwner::Type(owner) if owner != type_id => Some(owner.clone()),
                    _ => None,
                },
            )
            .filter(|owner| is_sub_type_of(self.db, owner, type_id))
            .collect::<Vec<_>>();
        owners.sort_by(|a, b| a.get_name().cmp(b.get_name()));
        owners.dedup();
        owners
            .into_iter()
            .filter_map(|owner| {
                let member = member_index
                    .get_current_owner_members_for_key(&LuaMemberOwner::Type(owner.clone()), key)
                    .into_iter()
                    .next()?;
                Some((owner, member.get_id()))
            })
            .collect()
    }

    pub fn get_emmyrc(&self) -> &Emmyrc {
        &self.emmyrc
    }

    pub fn get_emmyrc_arc(&self) -> Arc<Emmyrc> {
        self.emmyrc.clone()
    }

    pub fn get_root(&self) -> &LuaChunk {
        &self.root
    }

    pub fn get_db(&self) -> &DbIndex {
        self.db
    }

    pub fn get_file_id(&self) -> FileId {
        self.file_id
    }

    pub fn get_cache(&self) -> &LuaInferCacheCell {
        &self.infer_cache
    }

    pub fn get_type(&self, type_owner: LuaTypeOwner) -> LuaType {
        self.db
            .get_type_index()
            .get_type_cache(&type_owner)
            .map(|cache| cache.as_type())
            .unwrap_or(&LuaType::Unknown)
            .clone()
    }

    pub fn get_member_key(&self, index_key: &LuaIndexKey) -> Option<LuaMemberKey> {
        LuaMemberKey::from_index_key(self.db, &mut self.infer_cache.borrow_mut(), index_key).ok()
    }

    pub fn infer_member_type(
        &self,
        prefix_type: &LuaType,
        member_key: &LuaMemberKey,
    ) -> Result<LuaType, InferFailReason> {
        member::infer_raw_member_type_with_cache(
            self.db,
            &mut self.infer_cache.borrow_mut(),
            prefix_type,
            member_key,
        )
    }

    pub(crate) fn infer_index_member_type(
        &self,
        prefix_type: &LuaType,
        index_expr: &LuaIndexExpr,
    ) -> Result<LuaType, InferFailReason> {
        infer::infer_member_by_member_key(
            self.db,
            &mut self.infer_cache.borrow_mut(),
            prefix_type,
            LuaIndexMemberExpr::IndexExpr(index_expr.clone()),
        )
    }

    pub fn get_member_origin_owner(&self, member_id: LuaMemberId) -> Option<LuaSemanticDeclId> {
        find_member_origin_owner(self.db, &mut self.infer_cache.borrow_mut(), member_id)
    }

    pub fn get_member_origin_owner_at_offset(
        &self,
        member_id: LuaMemberId,
        position_offset: rowan::TextSize,
    ) -> Option<LuaSemanticDeclId> {
        find_member_origin_owner_at_offset(
            self.db,
            &mut self.infer_cache.borrow_mut(),
            member_id,
            position_offset,
        )
    }

    pub fn get_index_decl_type(&self, index_expr: LuaIndexExpr) -> Option<LuaType> {
        let cache = &mut self.infer_cache.borrow_mut();
        infer_index_expr(self.db, cache, index_expr, false).ok()
    }
}
