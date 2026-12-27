//! Which derivations a file has, and how each kind is evaluated.

use glua_parser::{
    LuaAst, LuaAstNode, LuaBinaryExpr, LuaChunk, LuaExpr, LuaIndexKey, LuaLiteralToken,
    LuaSyntaxId, LuaTableExpr, LuaTableField, NumberResult, UnaryOperator,
};

use rustc_hash::FxHashMap;
use smol_str::SmolStr;

use super::{
    AnalyzeContext, ScriptedScopes, call_site_params, call_target, dynamic_field, gmod,
    local_inference, lua, setmetatable_factory, synthesize_accessorfunc_members, unresolve,
};
use crate::db_index::derivation::{DerivationId, DerivationKind};
use crate::{DbIndex, FileId, InFiled, LuaSignatureId, LuaType};

/// A table field whose value type is decided purely by its syntax (scalar
/// literal, negated number literal, non-guarded non-array table literal, or
/// closure) and has no expression key, so the source layer can bind it directly
/// unless doc annotations (`@type`/`@class`/`@as`) require full `TableField`
/// evaluation.
pub(super) struct SourceTableField {
    pub(super) syntax_id: LuaSyntaxId,
    pub(super) expr_id: LuaSyntaxId,
    pub(super) inner_expr_id: Option<LuaSyntaxId>,
    pub(super) ty: LuaType,
}

fn static_table_field(
    file_id: FileId,
    field: &LuaTableField,
    syntax_id: LuaSyntaxId,
) -> Option<SourceTableField> {
    if field.is_trailing_spread() {
        return None;
    }
    if field.is_assign_field() && matches!(field.get_field_key(), Some(LuaIndexKey::Expr(_))) {
        return None;
    }
    let value_expr = field.get_value_expr()?;
    let expr_id = value_expr.get_syntax_id();
    let (ty, inner_expr_id) = match &value_expr {
        LuaExpr::LiteralExpr(lit) => {
            let ty = match lit.get_literal()? {
                LuaLiteralToken::Nil(_) => LuaType::Nil,
                LuaLiteralToken::Bool(b) => LuaType::BooleanConst(b.is_true()),
                LuaLiteralToken::Number(num) => match num.get_number_value() {
                    NumberResult::Int(i) => LuaType::IntegerConst(i),
                    NumberResult::Float(f) => LuaType::FloatConst(f),
                    _ => LuaType::Number,
                },
                LuaLiteralToken::String(s) => {
                    LuaType::StringConst(SmolStr::new(s.get_value()).into())
                }
                _ => return None,
            };
            (ty, None)
        }
        LuaExpr::UnaryExpr(unary) => {
            if unary.get_op_token()?.get_op() != UnaryOperator::OpUnm {
                return None;
            }
            let Some(LuaExpr::LiteralExpr(lit)) = unary.get_expr() else {
                return None;
            };
            let Some(LuaLiteralToken::Number(num)) = lit.get_literal() else {
                return None;
            };
            let ty = match num.get_number_value() {
                NumberResult::Int(i) => LuaType::IntegerConst(i.checked_neg()?),
                NumberResult::Float(f) => LuaType::FloatConst(-f),
                _ => return None,
            };
            (ty, Some(lit.get_syntax_id()))
        }
        LuaExpr::TableExpr(table) => {
            if table.is_array() && !table.is_shaped_array_literal() {
                return None;
            }
            // Guarded `x = x or { y = {} }` bootstraps canonicalize across
            // files and must run through full TableField evaluation.
            if field
                .get_parent::<LuaTableExpr>()
                .and_then(|parent| parent.syntax().parent())
                .is_some_and(|parent| LuaBinaryExpr::can_cast(parent.kind().into()))
            {
                return None;
            }
            (
                LuaType::TableConst(InFiled::new(file_id, table.get_range())),
                None,
            )
        }
        LuaExpr::ClosureExpr(closure) => (
            LuaType::Signature(LuaSignatureId::from_closure(file_id, closure)),
            None,
        ),
        _ => return None,
    };
    Some(SourceTableField {
        syntax_id,
        expr_id,
        inner_expr_id,
        ty,
    })
}

/// Whether a table field is a positional value of a table that is not a
/// shaped array literal and is not a trailing call or `...` of an object
/// literal, which analysis never reads or writes.
fn is_inert_value_field(
    field: &LuaTableField,
    shaped_tables: &mut FxHashMap<LuaSyntaxId, bool>,
) -> bool {
    if !field.is_value_field() {
        return false;
    }
    if field.is_trailing_spread() {
        return false;
    }
    if !matches!(field.get_value_expr(), Some(LuaExpr::TableExpr(_))) {
        return true;
    }
    let Some(table) = field.get_parent::<LuaTableExpr>() else {
        return true;
    };
    let shaped = *shaped_tables
        .entry(LuaSyntaxId::from_node(table.syntax()))
        .or_insert_with(|| table.is_shaped_array_literal());
    !shaped
}

/// The derivations of one file's statements, closures, calls, the targets,
/// call-site parameters, net facts and net flows of its calls, the net
/// summaries of its function bodies, its table fields and its dynamic-field
/// write sites, in tree order; positional fields of tables that are not
/// shaped array literals have none, and syntax-decided table fields are
/// returned separately for direct binding in the source layer.
pub(super) fn syntax_derivations(
    file_id: FileId,
    root: &LuaChunk,
) -> (Vec<DerivationId>, Vec<SourceTableField>) {
    let mut ids = Vec::new();
    let mut static_fields = Vec::new();
    let mut shaped_tables = FxHashMap::default();
    // A closure whose block contains no `LuaCallExpr` descendant can never
    // produce a net operation or call a net helper, so its `NetHelper`
    // derivation is omitted.
    struct OpenClosure {
        block_end: rowan::TextSize,
        net_helper_idx: usize,
        syntax_id: LuaSyntaxId,
        has_calls: bool,
        has_direct_calls: bool,
    }
    let chunk = LuaSyntaxId::from_node(root.syntax());
    let mut closure_stack = Vec::<OpenClosure>::new();
    let mut drop_net_helpers: Vec<usize> = Vec::new();
    let mut has_calls = false;
    let mut has_direct_calls = false;
    // The body a call lies directly in gets the one `NetCall` derivation of
    // the calls there.
    let mut note_call = |closure_stack: &mut Vec<OpenClosure>, ids: &mut Vec<DerivationId>| {
        has_calls = true;
        for closure in closure_stack.iter_mut() {
            closure.has_calls = true;
        }
        let (noted, owner) = match closure_stack.last_mut() {
            Some(closure) => (&mut closure.has_direct_calls, closure.syntax_id),
            None => (&mut has_direct_calls, chunk),
        };
        if !std::mem::replace(noted, true) {
            ids.push(DerivationId::new(DerivationKind::NetCall, file_id, owner));
        }
    };
    for node in root.descendants::<LuaAst>() {
        let node_start = node.syntax().text_range().start();
        while let Some(closure) = closure_stack.pop_if(|closure| node_start >= closure.block_end) {
            if !closure.has_calls {
                drop_net_helpers.push(closure.net_helper_idx);
            }
        }
        let kind = match &node {
            LuaAst::LuaLocalStat(_) => DerivationKind::LocalStat,
            LuaAst::LuaAssignStat(_) => DerivationKind::AssignStat,
            LuaAst::LuaForRangeStat(_) => DerivationKind::ForRangeStat,
            LuaAst::LuaFuncStat(_) => DerivationKind::FuncStat,
            LuaAst::LuaLocalFuncStat(_) => DerivationKind::LocalFuncStat,
            LuaAst::LuaTableField(field) => {
                if is_inert_value_field(field, &mut shaped_tables) {
                    continue;
                }
                let syntax_id = LuaSyntaxId::from_node(node.syntax());
                if let Some(static_field) = static_table_field(file_id, field, syntax_id) {
                    static_fields.push(static_field);
                    continue;
                }
                DerivationKind::TableField
            }
            LuaAst::LuaClosureExpr(_) => DerivationKind::Closure,
            LuaAst::LuaCallExpr(call) if super::lua::is_any_setmetatable_call(call) => {
                DerivationKind::Setmetatable
            }
            LuaAst::LuaCallExpr(call) => {
                let syntax_id = LuaSyntaxId::from_node(node.syntax());
                note_call(&mut closure_stack, &mut ids);
                if call.is_colon_call()
                    || call
                        .get_args_list()
                        .is_some_and(|args| args.get_args().next().is_some())
                {
                    ids.push(DerivationId::new(DerivationKind::Call, file_id, syntax_id));
                }
                for kind in [DerivationKind::CallTarget, DerivationKind::CallSiteParam] {
                    ids.push(DerivationId::new(kind, file_id, syntax_id));
                }
                if dynamic_field::is_write_site(node.syntax()) {
                    ids.push(DerivationId::new(
                        DerivationKind::DynamicFieldWrite,
                        file_id,
                        syntax_id,
                    ));
                }
                continue;
            }
            _ => continue,
        };
        let syntax_id = LuaSyntaxId::from_node(node.syntax());
        ids.push(DerivationId::new(kind, file_id, syntax_id));
        if matches!(node, LuaAst::LuaCallExpr(_)) {
            note_call(&mut closure_stack, &mut ids);
            for kind in [DerivationKind::CallTarget, DerivationKind::CallSiteParam] {
                ids.push(DerivationId::new(kind, file_id, syntax_id));
            }
        }
        if let LuaAst::LuaClosureExpr(closure) = &node
            && let Some(block) = closure.get_block()
            && block.get_stats().next().is_some()
        {
            let idx = ids.len();
            ids.push(DerivationId::new(
                DerivationKind::NetHelper,
                file_id,
                syntax_id,
            ));
            closure_stack.push(OpenClosure {
                block_end: block.syntax().text_range().end(),
                net_helper_idx: idx,
                syntax_id,
                has_calls: false,
                has_direct_calls: false,
            });
        }
        if matches!(
            kind,
            DerivationKind::AssignStat
                | DerivationKind::FuncStat
                | DerivationKind::Call
                | DerivationKind::Setmetatable
        ) && dynamic_field::is_write_site(node.syntax())
        {
            ids.push(DerivationId::new(
                DerivationKind::DynamicFieldWrite,
                file_id,
                syntax_id,
            ));
        }
    }
    for closure in closure_stack {
        if !closure.has_calls {
            drop_net_helpers.push(closure.net_helper_idx);
        }
    }
    if has_calls {
        ids.push(DerivationId::new(DerivationKind::NetFlows, file_id, chunk));
    }
    if !drop_net_helpers.is_empty() {
        drop_net_helpers.sort_unstable();
        let mut drop_iter = drop_net_helpers.into_iter().peekable();
        let mut cur = 0usize;
        ids.retain(|_| {
            let keep = if drop_iter.peek() == Some(&cur) {
                drop_iter.next();
                false
            } else {
                true
            };
            cur += 1;
            keep
        });
    }
    (ids, static_fields)
}

/// Every derivation of one file except its source layer, in canonical order:
/// the `syntax` ones, then the guards, then the file-wide kinds.
pub(super) fn file_derivations(
    file_id: FileId,
    root: &LuaChunk,
    mut ids: Vec<DerivationId>,
    guard_candidates: &[InFiled<LuaSyntaxId>],
) -> Vec<DerivationId> {
    let chunk = LuaSyntaxId::from_node(root.syntax());
    ids.extend(
        guard_candidates
            .iter()
            .filter(|candidate| candidate.file_id == file_id)
            .map(|candidate| DerivationId::new(DerivationKind::Guard, file_id, candidate.value)),
    );
    for kind in [
        DerivationKind::GmodHelperScan,
        DerivationKind::ValidGuardScan,
        DerivationKind::GmodLoadCallSites,
        DerivationKind::GmodPre,
        DerivationKind::ChunkReturn,
        DerivationKind::GmodClassCallSites,
        DerivationKind::GmodPost,
        DerivationKind::VguiRelations,
        DerivationKind::AccessorFunc,
        DerivationKind::SetmetatableFactory,
        DerivationKind::CallSiteParams,
    ] {
        ids.push(DerivationId::new(kind, file_id, chunk));
    }
    ids.push(DerivationId::local_fallbacks(file_id));
    ids
}

/// The workspace derivations: each folds per-file facts into one result.
pub(super) const WORKSPACE_DERIVATIONS: [DerivationKind; 5] = [
    DerivationKind::GmodCallRoles,
    DerivationKind::NetHelperNames,
    DerivationKind::GmodLoad,
    DerivationKind::ValidGuards,
    DerivationKind::VguiChains,
];

/// What every evaluation of one engine run shares.
pub(crate) struct Recipes {
    special_call_direct_matcher: lua::call::SpecialCallDirectMatcher,
    scopes: ScriptedScopes,
    /// Each file's inference memo, reused across its evaluations: an entry
    /// holds for as long as the reads it was computed from do. Sharded by
    /// file, so concurrent tasks on different files rarely share a lock.
    caches: Box<[std::sync::Mutex<FxHashMap<FileId, Box<crate::LuaInferCache>>>]>,
    /// Memos of applied results, committed and stored by [`Self::settle_caches`].
    unsettled: std::sync::Mutex<Vec<(FileId, Box<crate::LuaInferCache>)>>,
    /// Each file's dynamic-field write targets, read off its syntax when its
    /// first write site is evaluated.
    write_sites: std::sync::Mutex<FxHashMap<FileId, std::sync::Arc<dynamic_field::FileWriteSites>>>,
    /// Each file's function lookup and local bindings for its net derivations,
    /// read off its syntax when the first of them is evaluated.
    net_syntax: std::sync::Mutex<FxHashMap<FileId, std::sync::Arc<gmod::FileNetSyntax>>>,
    /// Each file's net helper compositions, taken out for one evaluation of a
    /// call's flows and returned for the next.
    net_compositions: std::sync::Mutex<FxHashMap<FileId, gmod::NetCompositions>>,
    /// Per-declaration local-fallback memos reused across `LocalFallbacks` reruns.
    local_fallback_memos:
        Box<[std::sync::Mutex<FxHashMap<FileId, local_inference::FileLocalFallbackMemo>>]>,
}

struct ComputedDynamicFields {
    fields: dynamic_field::SiteDynamicFields,
    cache: Box<crate::LuaInferCache>,
}

impl Recipes {
    pub(super) fn new(db: &DbIndex, scopes: ScriptedScopes) -> Self {
        Self {
            special_call_direct_matcher: lua::call::build_special_call_direct_matcher(db),
            scopes,
            caches: (0..CACHE_SHARDS)
                .map(|_| std::sync::Mutex::default())
                .collect(),
            unsettled: std::sync::Mutex::default(),
            write_sites: std::sync::Mutex::default(),
            net_syntax: std::sync::Mutex::default(),
            net_compositions: std::sync::Mutex::default(),
            local_fallback_memos: (0..CACHE_SHARDS)
                .map(|_| std::sync::Mutex::default())
                .collect(),
        }
    }
}

const CACHE_SHARDS: usize = 64;

struct ActiveFileTask {
    file_id: FileId,
    cache: Option<Box<crate::LuaInferCache>>,
    context: Option<AnalyzeContext>,
    write_sites: Option<std::sync::Arc<dynamic_field::FileWriteSites>>,
    net_syntax: Option<std::sync::Arc<gmod::FileNetSyntax>>,
    net_compositions: Option<gmod::NetCompositions>,
}

thread_local! {
    static ACTIVE_FILE_TASK: std::cell::RefCell<Option<ActiveFileTask>> =
        const { std::cell::RefCell::new(None) };
}

fn make_file_cache(file_id: FileId) -> Box<crate::LuaInferCache> {
    Box::new(crate::LuaInferCache::new(
        file_id,
        crate::CacheOptions {
            analysis_phase: crate::LuaAnalysisPhase::Force,
            dynamic_fields_visible: true,
            call_site_params_visible: true,
        },
    ))
}

impl Recipes {
    /// The shard of the cache store that holds `file_id`'s memo.
    fn cache_shard(
        &self,
        file_id: FileId,
    ) -> std::sync::MutexGuard<'_, FxHashMap<FileId, Box<crate::LuaInferCache>>> {
        self.caches[file_id.id as usize % CACHE_SHARDS]
            .lock()
            .expect("cache store")
    }

    /// The file's inference memo, taken out of the store for one computation,
    /// or a new one under the view a file derivation infers with.
    fn take_cache(&self, _db: &DbIndex, file_id: FileId) -> Box<crate::LuaInferCache> {
        self.cache_shard(file_id)
            .remove(&file_id)
            .unwrap_or_else(|| make_file_cache(file_id))
    }

    fn take_active_cache(&self, file_id: FileId) -> (Box<crate::LuaInferCache>, bool) {
        let from_task = ACTIVE_FILE_TASK.with(|slot| {
            let mut slot = slot.borrow_mut();
            let task = slot.as_mut().filter(|task| task.file_id == file_id)?;
            Some(
                task.cache
                    .take()
                    .or_else(|| {
                        task.context
                            .as_mut()
                            .and_then(|ctx| ctx.infer_manager.take_file(file_id))
                    })
                    .unwrap_or_else(|| make_file_cache(file_id)),
            )
        });
        if let Some(cache) = from_task {
            return (cache, true);
        }
        let cache = self
            .cache_shard(file_id)
            .remove(&file_id)
            .unwrap_or_else(|| make_file_cache(file_id));
        (cache, false)
    }

    fn return_active_cache(
        &self,
        file_id: FileId,
        mut cache: Box<crate::LuaInferCache>,
        from_task: bool,
    ) {
        if from_task {
            cache.clear();
            ACTIVE_FILE_TASK.with(|slot| {
                if let Some(task) = slot.borrow_mut().as_mut()
                    && task.file_id == file_id
                {
                    task.cache = Some(cache);
                }
            });
            return;
        }
        cache.park();
        self.store_cache(file_id, cache);
    }

    fn task_write_sites(
        &self,
        db: &DbIndex,
        file_id: FileId,
    ) -> std::sync::Arc<dynamic_field::FileWriteSites> {
        let cached = ACTIVE_FILE_TASK.with(|slot| {
            slot.borrow()
                .as_ref()
                .filter(|task| task.file_id == file_id)
                .and_then(|task| task.write_sites.clone())
        });
        if let Some(sites) = cached {
            return sites;
        }
        let sites = self.write_sites(db, file_id);
        ACTIVE_FILE_TASK.with(|slot| {
            if let Some(task) = slot.borrow_mut().as_mut()
                && task.file_id == file_id
            {
                task.write_sites = Some(sites.clone());
            }
        });
        sites
    }

    fn task_net_syntax(
        &self,
        db: &DbIndex,
        file_id: FileId,
    ) -> std::sync::Arc<gmod::FileNetSyntax> {
        let cached = ACTIVE_FILE_TASK.with(|slot| {
            slot.borrow()
                .as_ref()
                .filter(|task| task.file_id == file_id)
                .and_then(|task| task.net_syntax.clone())
        });
        if let Some(syntax) = cached {
            return syntax;
        }
        let syntax = self.net_syntax(db, file_id);
        ACTIVE_FILE_TASK.with(|slot| {
            if let Some(task) = slot.borrow_mut().as_mut()
                && task.file_id == file_id
            {
                task.net_syntax = Some(syntax.clone());
            }
        });
        syntax
    }

    fn take_active_net_compositions(&self, file_id: FileId) -> (gmod::NetCompositions, bool) {
        let from_task = ACTIVE_FILE_TASK.with(|slot| {
            let mut slot = slot.borrow_mut();
            let task = slot.as_mut().filter(|task| task.file_id == file_id)?;
            Some(task.net_compositions.take())
        });
        if let Some(existing) = from_task {
            let comp = existing.unwrap_or_else(|| {
                self.net_compositions
                    .lock()
                    .expect("net compositions")
                    .remove(&file_id)
                    .unwrap_or_default()
            });
            return (comp, true);
        }
        let comp = self
            .net_compositions
            .lock()
            .expect("net compositions")
            .remove(&file_id)
            .unwrap_or_default();
        (comp, false)
    }

    fn return_active_net_compositions(
        &self,
        file_id: FileId,
        compositions: gmod::NetCompositions,
        from_task: bool,
    ) {
        if from_task {
            ACTIVE_FILE_TASK.with(|slot| {
                if let Some(task) = slot.borrow_mut().as_mut()
                    && task.file_id == file_id
                {
                    task.net_compositions = Some(compositions);
                }
            });
            return;
        }
        self.net_compositions
            .lock()
            .expect("net compositions")
            .insert(file_id, compositions);
    }

    /// The file's dynamic-field write targets, read once per pass: a pass
    /// rebuilds no source layer.
    fn write_sites(
        &self,
        db: &DbIndex,
        file_id: FileId,
    ) -> std::sync::Arc<dynamic_field::FileWriteSites> {
        if let Some(sites) = self.write_sites.lock().expect("write sites").get(&file_id) {
            return sites.clone();
        }
        let sites = std::sync::Arc::new(
            db.get_vfs()
                .get_syntax_tree(&file_id)
                .map(|tree| dynamic_field::FileWriteSites::new(&tree.get_chunk_node()))
                .unwrap_or_default(),
        );
        self.write_sites
            .lock()
            .expect("write sites")
            .entry(file_id)
            .or_insert(sites)
            .clone()
    }

    /// The file's net syntax, read once per pass: a pass rebuilds no source
    /// layer.
    fn net_syntax(&self, db: &DbIndex, file_id: FileId) -> std::sync::Arc<gmod::FileNetSyntax> {
        if let Some(syntax) = self.net_syntax.lock().expect("net syntax").get(&file_id) {
            return syntax.clone();
        }
        let syntax = std::sync::Arc::new(gmod::FileNetSyntax::new(db, file_id));
        self.net_syntax
            .lock()
            .expect("net syntax")
            .entry(file_id)
            .or_insert(syntax)
            .clone()
    }

    fn local_fallback_memo_shard(
        &self,
        file_id: FileId,
    ) -> std::sync::MutexGuard<'_, FxHashMap<FileId, local_inference::FileLocalFallbackMemo>> {
        self.local_fallback_memos[file_id.id as usize % CACHE_SHARDS]
            .lock()
            .expect("local fallback memo store")
    }

    fn take_local_fallback_memo(&self, file_id: FileId) -> local_inference::FileLocalFallbackMemo {
        self.local_fallback_memo_shard(file_id)
            .remove(&file_id)
            .unwrap_or_default()
    }

    fn store_local_fallback_memo(
        &self,
        file_id: FileId,
        memo: local_inference::FileLocalFallbackMemo,
    ) {
        self.local_fallback_memo_shard(file_id)
            .insert(file_id, memo);
    }

    /// Returns the file's inference memo to the store.
    fn store_cache(&self, file_id: FileId, cache: Box<crate::LuaInferCache>) {
        self.cache_shard(file_id).insert(file_id, cache);
    }

    /// Holds the memo of a result just applied until [`Self::settle_caches`].
    fn settle_later(&self, file_id: FileId, cache: Box<crate::LuaInferCache>) {
        self.unsettled
            .lock()
            .expect("unsettled memos")
            .push((file_id, cache));
    }

    /// Commits the transaction and parks every memo held
    /// by [`Self::settle_later`], concurrently, and returns it to the store.
    /// Inside a superstep task it settles the memos of the task's files
    /// alone, in place.
    fn settle_caches(&self) {
        let settle = |(file_id, mut cache): (FileId, Box<crate::LuaInferCache>)| {
            cache.commit_transaction();
            cache.park();
            self.store_cache(file_id, cache);
        };
        let mut held = self.unsettled.lock().expect("unsettled memos");
        if held.is_empty() {
            return;
        }
        if !super::parallel::task_running() {
            let unsettled = std::mem::take(&mut *held);
            drop(held);
            crate::par::for_each(unsettled, settle);
            return;
        }
        let mut own = Vec::new();
        let mut i = 0;
        while i < held.len() {
            if super::parallel::task_covers(held[i].0) {
                own.push(held.swap_remove(i));
            } else {
                i += 1;
            }
        }
        drop(held);
        own.into_iter().for_each(settle);
    }

    /// Each file's inference memo.
    pub(super) fn into_memos(self) -> FxHashMap<FileId, Box<crate::LuaInferCache>> {
        let memos = self
            .caches
            .into_vec()
            .into_iter()
            .flat_map(|shard| {
                shard
                    .into_inner()
                    .unwrap_or_else(|poisoned| poisoned.into_inner())
            })
            .collect::<FxHashMap<_, _>>();
        if crate::profile::profiling() {
            let mut footprint = crate::semantic::MemoFootprint::default();
            for cache in memos.values() {
                footprint.add(cache);
            }
            footprint.report("memos of the run");
        }
        memos
    }
}

impl super::engine::Recipe for Recipes {
    fn splits(&self, kind: DerivationKind) -> bool {
        // Call-site contributions are collected with call-site facts invisible.
        // Helper and valid-guard scans read source facts and the folds over other
        // kinds; gmod metadata reads the source layer, call targets and call
        // roles, which no gmod pre pass writes.
        matches!(
            kind,
            DerivationKind::CallSiteParams
                | DerivationKind::GmodLoadCallSites
                | DerivationKind::GmodClassCallSites
                | DerivationKind::GmodHelperScan
                | DerivationKind::ValidGuardScan
                | DerivationKind::GmodPre
        )
    }

    fn compute(&self, db: &DbIndex, id: DerivationId) -> Box<dyn std::any::Any + Send> {
        match id.kind {
            DerivationKind::CallSiteParams => Box::new(
                call_site_params::collect_callback_contributions(db, id.file_id),
            ),
            DerivationKind::GmodLoadCallSites => Box::new(gmod::compute_annotated_call_sites(
                db, id.file_id, true, false,
            )),
            DerivationKind::GmodClassCallSites => Box::new(gmod::compute_annotated_call_sites(
                db, id.file_id, false, true,
            )),
            DerivationKind::DynamicFieldWrite => {
                let sites = self.write_sites(db, id.file_id);
                let mut cache = self.take_cache(db, id.file_id);
                let transaction = cache.begin_transaction();
                let fields = dynamic_field::compute_site_dynamic_fields(
                    db,
                    &mut cache,
                    &sites,
                    id.syntax_id(),
                );
                drop(transaction);
                Box::new(ComputedDynamicFields { fields, cache })
            }
            DerivationKind::GmodHelperScan => Box::new(gmod::compute_helper_scan(db, id.file_id)),
            DerivationKind::ValidGuardScan => Box::new(
                crate::db_index::compute_valid_guard_signatures(db, id.file_id),
            ),
            DerivationKind::GmodPre => Box::new(gmod::compute_pre(db, id.file_id, &self.scopes)),
            DerivationKind::ReceiverAuthority | DerivationKind::CallbackParams => {
                db.queries().compute(db, id)
            }
            kind => unreachable!("{kind:?} does not split"),
        }
    }

    fn apply(&self, db: &mut DbIndex, id: DerivationId, computed: Box<dyn std::any::Any + Send>) {
        match id.kind {
            DerivationKind::CallSiteParams => {
                let contributions = *computed
                    .downcast::<Vec<call_site_params::Contribution>>()
                    .expect("call-site contributions");
                db.get_call_site_param_index_mut()
                    .set_callback_contributions(id.file_id, contributions);
            }
            DerivationKind::GmodLoadCallSites | DerivationKind::GmodClassCallSites => {
                let sites = *computed
                    .downcast::<gmod::PendingAnnotatedCallSites>()
                    .expect("annotated call sites");
                gmod::apply_annotated_call_sites(db, id.file_id, sites);
            }
            DerivationKind::DynamicFieldWrite => {
                let ComputedDynamicFields { fields, cache } = *computed
                    .downcast::<ComputedDynamicFields>()
                    .expect("dynamic fields");
                let site = InFiled::new(id.file_id, id.syntax_id().get_range());
                dynamic_field::apply_site_dynamic_fields(db, &site, fields);
                self.settle_later(id.file_id, cache);
            }
            DerivationKind::GmodHelperScan => {
                let scan = *computed
                    .downcast::<Option<gmod::FileHelperScan>>()
                    .expect("helper scan");
                gmod::apply_helper_scan(db, id.file_id, scan);
            }
            DerivationKind::ValidGuardScan => {
                let found = *computed
                    .downcast::<Vec<(crate::LuaSignatureId, crate::GmodStateMask)>>()
                    .expect("valid-guard signatures");
                crate::db_index::store_valid_guard_signatures(db, id.file_id, found);
            }
            DerivationKind::GmodPre => {
                let metadata = *computed
                    .downcast::<Option<gmod::GmodFileMetadataResult>>()
                    .expect("gmod metadata");
                self.with_file_context(db, id.file_id, |db, context| {
                    gmod::apply_pre(db, context, metadata);
                });
            }
            DerivationKind::ReceiverAuthority | DerivationKind::CallbackParams => {
                db.queries().publish(id, computed)
            }
            kind => unreachable!("{kind:?} does not split"),
        }
    }

    fn settle(&self) {
        self.settle_caches();
    }

    fn discard(&self, id: DerivationId, computed: Box<dyn std::any::Any + Send>) {
        if id.kind != DerivationKind::DynamicFieldWrite {
            return;
        }
        let mut cache = computed
            .downcast::<ComputedDynamicFields>()
            .expect("dynamic fields")
            .cache;
        cache.rollback_transaction();
        self.store_cache(id.file_id, cache);
    }

    fn release_file_caches(&self, rank: u8, files: &[FileId]) {
        if files.is_empty() {
            return;
        }
        let mut dropped = Vec::new();
        for &file_id in files {
            if let Some(cache) = self.cache_shard(file_id).remove(&file_id) {
                dropped.push(cache);
            }
        }
        if rank == DerivationKind::DynamicFieldWrite.rank() {
            let mut sites = self.write_sites.lock().expect("write sites");
            for file_id in files {
                sites.remove(file_id);
            }
        } else if rank == DerivationKind::NetFlows.rank() {
            let mut syntax = self.net_syntax.lock().expect("net syntax");
            let mut compositions = self.net_compositions.lock().expect("net compositions");
            for file_id in files {
                syntax.remove(file_id);
                compositions.remove(file_id);
            }
        }
        if dropped.len() >= 16 {
            crate::par::for_each(dropped, drop);
        }
    }

    fn release_all_caches(&self) {
        let mut dropped = Vec::new();
        for shard in self.caches.iter() {
            let mut map = shard.lock().expect("cache store");
            dropped.extend(map.drain().map(|(_, cache)| cache));
        }
        self.write_sites.lock().expect("write sites").clear();
        self.net_syntax.lock().expect("net syntax").clear();
        self.net_compositions
            .lock()
            .expect("net compositions")
            .clear();
        for shard in self.local_fallback_memos.iter() {
            shard.lock().expect("local fallback memo store").clear();
        }
        if dropped.len() >= 16 {
            crate::par::for_each(dropped, drop);
        }
    }

    fn in_file_task(&self, file_id: FileId, run: &mut dyn FnMut()) {
        struct Guard<'a> {
            recipes: &'a Recipes,
            prev: Option<ActiveFileTask>,
        }
        impl Drop for Guard<'_> {
            fn drop(&mut self) {
                let finished = ACTIVE_FILE_TASK
                    .with(|slot| std::mem::replace(&mut *slot.borrow_mut(), self.prev.take()));
                if let Some(mut task) = finished {
                    let cache = task.cache.take().or_else(|| {
                        task.context
                            .as_mut()
                            .and_then(|ctx| ctx.infer_manager.take_file(task.file_id))
                    });
                    if let Some(mut cache) = cache {
                        cache.park();
                        self.recipes
                            .cache_shard(task.file_id)
                            .entry(task.file_id)
                            .or_insert(cache);
                    }
                    if let Some(compositions) = task.net_compositions {
                        self.recipes
                            .net_compositions
                            .lock()
                            .expect("net compositions")
                            .entry(task.file_id)
                            .or_insert(compositions);
                    }
                }
            }
        }
        let cache = self.cache_shard(file_id).remove(&file_id);
        let prev = ACTIVE_FILE_TASK.with(|slot| {
            slot.borrow_mut().replace(ActiveFileTask {
                file_id,
                cache,
                context: None,
                write_sites: None,
                net_syntax: None,
                net_compositions: None,
            })
        });
        let _guard = Guard {
            recipes: self,
            prev,
        };
        run();
    }

    fn evaluate(&self, db: &mut DbIndex, id: DerivationId) {
        match id.kind {
            DerivationKind::CallTarget => {
                let (mut cache, from_task) = self.take_active_cache(id.file_id);
                cache.with_config(without_call_site_params(&cache), |cache| {
                    call_target::derive_call_target(db, cache, id.syntax_id());
                });
                self.return_active_cache(id.file_id, cache, from_task);
            }
            DerivationKind::CallSiteParam => {
                let (mut cache, from_task) = self.take_active_cache(id.file_id);
                cache.with_config(without_call_site_params(&cache), |cache| {
                    call_site_params::derive_call_site_param(db, cache, id.syntax_id());
                });
                self.return_active_cache(id.file_id, cache, from_task);
            }
            DerivationKind::DynamicFieldWrite => {
                let sites = self.task_write_sites(db, id.file_id);
                let (mut cache, from_task) = self.take_active_cache(id.file_id);
                let fields = dynamic_field::compute_site_dynamic_fields(
                    db,
                    &mut cache,
                    &sites,
                    id.syntax_id(),
                );
                self.return_active_cache(id.file_id, cache, from_task);
                let site = InFiled::new(id.file_id, id.syntax_id().get_range());
                dynamic_field::apply_site_dynamic_fields(db, &site, fields);
            }
            DerivationKind::NetCall => {
                let syntax = self.task_net_syntax(db, id.file_id);
                gmod::evaluate_net_call(db, id, &syntax);
            }
            DerivationKind::NetHelper => {
                let syntax = self.task_net_syntax(db, id.file_id);
                gmod::evaluate_net_helper(db, id, &syntax);
            }
            DerivationKind::NetFlows => {
                let syntax = self.task_net_syntax(db, id.file_id);
                let (mut compositions, from_task) = self.take_active_net_compositions(id.file_id);
                let mut inference = None;
                gmod::evaluate_net_flows(db, id, &syntax, &mut compositions, |db, value| {
                    let (cache, _) =
                        inference.get_or_insert_with(|| self.take_active_cache(id.file_id));
                    crate::infer_expr(db, cache, value).ok()
                });
                if let Some((cache, cache_from_task)) = inference {
                    self.return_active_cache(id.file_id, cache, cache_from_task);
                }
                self.return_active_net_compositions(id.file_id, compositions, from_task);
            }
            DerivationKind::GmodCallRoles => gmod::evaluate_call_roles(db),
            DerivationKind::NetHelperNames => gmod::evaluate_net_helper_names(db),
            DerivationKind::GmodLoad => gmod::evaluate_load(db),
            DerivationKind::ValidGuards => gmod::evaluate_valid_guards(db),
            DerivationKind::VguiChains => {
                let mut context = AnalyzeContext::for_files(db, Vec::new(), &self.scopes);
                gmod::evaluate_vgui_chains(db, &mut context);
            }
            DerivationKind::Source | DerivationKind::Diagnostics | DerivationKind::LocalGuess => {
                unreachable!("{:?} derivations are not evaluated by recipe", id.kind)
            }
            kind if kind.is_query() => {
                let db: &DbIndex = db;
                db.queries().recompute(db, id);
            }
            DerivationKind::LocalFallbacks => {
                if !guesses_locals(db) {
                    return;
                }
                let mut memo = self.take_local_fallback_memo(id.file_id);
                let (mut cache, from_task) = self.take_active_cache(id.file_id);
                let scan = local_inference::scan_file(db, &mut cache, id.file_id, Some(&mut memo));
                self.return_active_cache(id.file_id, cache, from_task);
                if scan.is_idle() {
                    self.store_local_fallback_memo(id.file_id, memo);
                    return;
                }
                let evidence = scan.into_evidence();
                self.with_file_context(db, id.file_id, |db, context| {
                    if let Some(evidence) = evidence {
                        local_inference::publish_unguarded_children(db, context, evidence);
                    }
                    local_inference::stabilize_unknown_locals(db, context, Some(&mut memo));
                });
                self.store_local_fallback_memo(id.file_id, memo);
            }
            DerivationKind::GmodHelperScan
            | DerivationKind::ValidGuardScan
            | DerivationKind::GmodPre => {
                let computed = super::engine::Recipe::compute(self, db, id);
                super::engine::Recipe::apply(self, db, id, computed);
                self.settle_caches();
            }
            _ => self.with_file_context(db, id.file_id, |db, context| {
                self.evaluate_file_derivation(db, context, id);
            }),
        }
    }
}

/// `cache`'s view with the call-site parameter index hidden: what a call's
/// target and its contributions are derived under, since they feed it.
fn without_call_site_params(cache: &crate::LuaInferCache) -> crate::CacheOptions {
    crate::CacheOptions {
        call_site_params_visible: false,
        ..cache.get_config().clone()
    }
}

/// Whether a file's locals are guessed from their uses: only once the run has
/// closed, since a local still waiting on its initializer is not one the
/// initializer left without a type.
fn guesses_locals(db: &DbIndex) -> bool {
    db.stage_rule_holds(crate::db_index::derivation::StageRule::FloorUnsettled)
}

impl Recipes {
    /// Runs `f` with a context for `file_id` that reuses the file's inference
    /// memo, then resolves what it left unresolved.
    fn with_file_context(
        &self,
        db: &mut DbIndex,
        file_id: FileId,
        f: impl FnOnce(&mut DbIndex, &mut AnalyzeContext),
    ) {
        let from_task = ACTIVE_FILE_TASK.with(|slot| {
            let mut slot = slot.borrow_mut();
            let task = slot.as_mut().filter(|task| task.file_id == file_id)?;
            Some((task.context.take(), task.cache.take()))
        });
        if let Some((context, cache)) = from_task {
            let mut context = match context {
                Some(ctx) => {
                    crate::db_index::derivation::note_file_read(file_id);
                    ctx
                }
                None => AnalyzeContext::for_file_reusable(db, file_id, &self.scopes),
            };
            if let Some(cache) = cache {
                context.infer_manager.restore_file(file_id, cache);
            }
            f(db, &mut context);
            unresolve::resolve_inline(db, &mut context);
            context.reset_for_next_derivation(file_id);
            ACTIVE_FILE_TASK.with(|slot| {
                if let Some(task) = slot.borrow_mut().as_mut()
                    && task.file_id == file_id
                {
                    task.context = Some(context);
                }
            });
            return;
        }
        let mut context = AnalyzeContext::for_files(db, vec![file_id], &self.scopes);
        if let Some(cache) = self.cache_shard(file_id).remove(&file_id) {
            context.infer_manager.restore_file(file_id, cache);
        }
        f(db, &mut context);
        unresolve::resolve_inline(db, &mut context);
        if let Some(cache) = context.infer_manager.take_file(file_id) {
            self.return_active_cache(file_id, cache, false);
        }
    }

    /// Analyses a statement without writing, then applies what it wrote; an
    /// assignment in two stages, its homing applied before its values are
    /// analysed.
    fn evaluate_statement(&self, db: &mut DbIndex, context: &mut AnalyzeContext, id: DerivationId) {
        let stage = if id.kind == DerivationKind::AssignStat {
            let (writes, homing) = self.compute(
                db,
                lua::AssignmentStage::Homing(lua::AssignmentHoming::default()),
                context,
                id,
            );
            for write in &writes {
                write.apply(db);
            }
            lua::AssignmentStage::Values(homing)
        } else {
            lua::AssignmentStage::Whole
        };
        let (writes, _) = self.compute(db, stage, context, id);
        for write in &writes {
            write.apply(db);
        }
    }

    fn compute(
        &self,
        db: &DbIndex,
        stage: lua::AssignmentStage,
        context: &mut AnalyzeContext,
        id: DerivationId,
    ) -> (Vec<lua::StatementWrite>, lua::AssignmentHoming) {
        lua::compute_node(
            db,
            stage,
            context,
            &self.special_call_direct_matcher,
            id.file_id,
            id.syntax_id(),
        )
    }

    fn evaluate_file_derivation(
        &self,
        db: &mut DbIndex,
        context: &mut AnalyzeContext,
        id: DerivationId,
    ) {
        let file_ids = [id.file_id];
        match id.kind {
            DerivationKind::Guard => {
                context.add_inferred_guard_candidate(InFiled::new(id.file_id, id.syntax_id()));
                local_inference::publish_inferred_positive_guards(db, context);
            }
            DerivationKind::LocalStat
            | DerivationKind::AssignStat
            | DerivationKind::ForRangeStat
            | DerivationKind::FuncStat
            | DerivationKind::LocalFuncStat
            | DerivationKind::TableField
            | DerivationKind::Closure
            | DerivationKind::Call
            | DerivationKind::Setmetatable
            | DerivationKind::ChunkReturn => self.evaluate_statement(db, context, id),
            DerivationKind::GmodLoadCallSites => gmod::evaluate_load_call_sites(db, context),
            DerivationKind::GmodClassCallSites => gmod::evaluate_class_call_sites(db, context),
            DerivationKind::GmodPost => gmod::evaluate_post(db, context),
            DerivationKind::VguiRelations => gmod::evaluate_vgui_relations(db, context),
            DerivationKind::AccessorFunc => synthesize_accessorfunc_members(db, &file_ids),
            DerivationKind::SetmetatableFactory => {
                setmetatable_factory::synthesize_setmetatable_factory_members(db, &file_ids)
            }
            DerivationKind::CallTarget => {
                let cache = context.infer_manager.get_infer_cache(id.file_id);
                cache.with_config(without_call_site_params(cache), |cache| {
                    call_target::derive_call_target(db, cache, id.syntax_id());
                });
            }
            DerivationKind::CallSiteParam => {
                let cache = context.infer_manager.get_infer_cache(id.file_id);
                cache.with_config(without_call_site_params(cache), |cache| {
                    call_site_params::derive_call_site_param(db, cache, id.syntax_id());
                });
            }
            DerivationKind::CallSiteParams => {
                let contributions =
                    call_site_params::collect_callback_contributions(db, id.file_id);
                db.get_call_site_param_index_mut()
                    .set_callback_contributions(id.file_id, contributions);
            }
            DerivationKind::Source
            | DerivationKind::LocalFallbacks
            | DerivationKind::LocalGuess
            | DerivationKind::DynamicFieldWrite
            | DerivationKind::GmodPre
            | DerivationKind::GmodHelperScan
            | DerivationKind::NetCall
            | DerivationKind::NetHelper
            | DerivationKind::NetFlows
            | DerivationKind::ValidGuardScan
            | DerivationKind::GmodCallRoles
            | DerivationKind::NetHelperNames
            | DerivationKind::GmodLoad
            | DerivationKind::ValidGuards
            | DerivationKind::VguiChains
            | DerivationKind::ReceiverAuthority
            | DerivationKind::CallbackParams
            | DerivationKind::Diagnostics => unreachable!(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{CacheOptions, LuaInferCache, VirtualWorkspace};

    #[test]
    fn a_task_settles_only_its_own_files_memos() {
        let mut ws = VirtualWorkspace::new();
        let own = ws.def_file("lua/autorun/own.lua", "local a = 1");
        let peer = ws.def_file("lua/autorun/peer.lua", "local b = 1");
        let db = ws.get_db_mut();
        let recipes = Recipes::new(db, ScriptedScopes::new(db));
        for file_id in [own, peer] {
            recipes.settle_later(
                file_id,
                Box::new(LuaInferCache::new(file_id, CacheOptions::default())),
            );
        }

        super::super::parallel::in_task(&[own], || recipes.settle_caches());

        let unsettled = recipes.unsettled.lock().expect("unsettled memos");
        assert_eq!(
            unsettled
                .iter()
                .map(|(file_id, _)| *file_id)
                .collect::<Vec<_>>(),
            [peer]
        );
        assert!(recipes.cache_shard(own).contains_key(&own));
    }
}
