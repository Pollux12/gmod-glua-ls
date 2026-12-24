mod cache_options;
mod footprint;
mod tracked;
mod transaction;

pub(crate) use footprint::MemoFootprint;
pub(crate) use transaction::detach_transaction;

pub use cache_options::{CacheOptions, LuaAnalysisPhase};
use glua_parser::{
    LuaAssignStat, LuaAstNode, LuaChunk, LuaClosureExpr, LuaGotoStat, LuaSyntaxId, LuaSyntaxNode,
};
use internment::ArcIntern;
use rowan::{TextRange, TextSize};
use rustc_hash::{FxHashMap, FxHashSet};
use smol_str::SmolStr;
use std::sync::Arc;
pub use tracked::{Lookup, TrackedMap, Untracked};

use crate::db_index::derivation::{
    self, CALL_SITE_PARAMS_GATE, DIAGNOSTICS_PHASE_GATE, DYNAMIC_FIELDS_GATE, FORCE_PHASE_GATE,
    Gates, ORDERED_PHASE_GATE, OpenFrame, Provenance, Reuse,
};
use crate::{
    FileId, FlowId, GmodRealm, InFiled, LuaDeclId, LuaFunctionType, LuaMemberId, LuaMemberKey,
    LuaMemberOwner, LuaSemanticDeclId, LuaSignatureId, VarRefId, VarRefRootId,
    db_index::{LuaType, LuaTypeDeclId},
    semantic::{
        generic::FuncGenericBinding,
        infer::{InferFailReason, ParamInferenceSource},
    },
};

#[derive(Debug, Clone)]
pub enum SmallBucket<T> {
    One(T),
    Many(Vec<T>),
}

impl<T> SmallBucket<T> {
    #[inline]
    pub fn as_slice(&self) -> &[T] {
        match self {
            Self::One(item) => std::slice::from_ref(item),
            Self::Many(items) => items.as_slice(),
        }
    }

    #[inline]
    pub fn as_mut_slice(&mut self) -> &mut [T] {
        match self {
            Self::One(item) => std::slice::from_mut(item),
            Self::Many(items) => items.as_mut_slice(),
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        match self {
            Self::One(_) => 1,
            Self::Many(items) => items.len(),
        }
    }

    #[inline]
    pub fn heap_bytes(&self) -> usize {
        match self {
            Self::One(_) => 0,
            Self::Many(items) => items.capacity() * std::mem::size_of::<T>(),
        }
    }

    #[inline]
    pub fn push(&mut self, value: T) {
        match self {
            Self::One(_) => {
                let mut vec = Vec::with_capacity(2);
                let prev = std::mem::replace(self, Self::Many(Vec::new()));
                if let Self::One(first) = prev {
                    vec.push(first);
                }
                vec.push(value);
                *self = Self::Many(vec);
            }
            Self::Many(items) => items.push(value),
        }
    }
}

pub type MemberQueryMemo = (LuaType, Result<LuaType, InferFailReason>, Provenance);

pub type MemberQueryLocalEntry = (
    LuaType,
    Option<GmodRealm>,
    Gates,
    Result<LuaType, InferFailReason>,
);

pub type FlowCacheInnerKey = (FlowId, GmodRealm, FlowOrigin);

pub type FlowEntries = TrackedMap<FlowCacheInnerKey, CacheEntry<Arc<LuaType>>>;

/// The classes the configured scripted-class scopes bind global singleton
/// names to. Config alone decides it.
#[derive(Debug, Clone, Default)]
pub struct ScriptedSingletons {
    /// The class each global singleton name names.
    pub classes: FxHashMap<String, LuaTypeDeclId>,
    /// The names a file inside a gamemode folder binds to its gamemode class
    /// instead.
    pub gamemode_names: FxHashSet<String>,
}

/// One installed binding at its call site, the identity of a bound value
/// resolved through the RHS locator.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct InstalledBindingCacheKey {
    pub site: InFiled<TextRange>,
    pub binding: crate::InstalledBinding,
}

#[derive(Debug, Copy, Clone, PartialEq, Eq, Hash, Default)]
pub enum FlowOrigin {
    #[default]
    Real,
    NilCounterfactual,
    /// A table's shape before the call, without an earlier statement binding.
    WithoutStatementMetatable,
    /// Follow flow guards without losing installed alternatives at a legacy field write.
    WithInstalledAlternatives,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum VarRefCacheRootKey {
    Decl(LuaDeclId),
    Member(LuaMemberId),
    SelfRef(LuaDeclId),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VarRefCacheKey {
    VarRef(LuaDeclId),
    SelfRef(LuaDeclId),
    IndexRef(VarRefCacheRootKey, ArcIntern<SmolStr>),
    GlobalName(ArcIntern<SmolStr>),
}

impl std::hash::Hash for VarRefCacheKey {
    #[inline]
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        match self {
            Self::VarRef(id) => {
                0u8.hash(state);
                id.hash(state);
            }
            Self::SelfRef(id) => {
                1u8.hash(state);
                id.hash(state);
            }
            Self::IndexRef(root, path) => {
                2u8.hash(state);
                root.hash(state);
                (std::ptr::from_ref(path.as_ref()) as usize).hash(state);
            }
            Self::GlobalName(name) => {
                3u8.hash(state);
                (std::ptr::from_ref(name.as_ref()) as usize).hash(state);
            }
        }
    }
}

impl From<&VarRefRootId> for VarRefCacheRootKey {
    fn from(value: &VarRefRootId) -> Self {
        match value {
            VarRefRootId::Decl(decl_id) => Self::Decl(*decl_id),
            VarRefRootId::Member(member_id) => Self::Member(*member_id),
            VarRefRootId::SelfRef(self_ref_id) => Self::SelfRef(self_ref_id.self_decl_id),
        }
    }
}

impl From<&VarRefId> for VarRefCacheKey {
    fn from(value: &VarRefId) -> Self {
        match value {
            VarRefId::VarRef(decl_id) => Self::VarRef(*decl_id),
            VarRefId::SelfRef(self_ref_id) => Self::SelfRef(self_ref_id.self_decl_id),
            VarRefId::IndexRef(root, path) => Self::IndexRef(root.into(), path.clone()),
            VarRefId::GlobalName(name, _) => Self::GlobalName(name.clone()),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) struct FlowConditionKey {
    pub var_ref: VarRefId,
    pub flow: FlowId,
    pub antecedent: Option<crate::FlowAntecedent>,
    pub view: (u8, bool, bool),
    pub syntax: LuaSyntaxId,
    pub outcome: bool,
    pub realm: Option<GmodRealm>,
    pub origin: FlowOrigin,
    pub baseline: bool,
    pub keyed_origin: Option<LuaType>,
}

#[derive(Debug, Clone)]
pub enum CacheEntry<T> {
    Ready,
    Cache(T),
    /// Cached error result — used during diagnostics to prevent recomputation
    /// of expressions whose type couldn't be resolved. Shared, so an entry
    /// stays two words and the copies a flow walk stores share one reason.
    Error(Arc<InferFailReason>),
}

impl<T> CacheEntry<T> {
    pub fn error(reason: InferFailReason) -> Self {
        Self::Error(Arc::new(reason))
    }
}

/// A closure-baseline walk set aside by [`LuaInferCache::suspend_baseline`].
pub(crate) struct SuspendedBaseline {
    memo: FxHashMap<(VarRefCacheKey, FlowCacheInnerKey), Result<LuaType, InferFailReason>>,
    depth: u32,
    root: Option<VarRefCacheKey>,
    scope: derivation::ScopeMark,
}

/// A `self` seed replaced by [`LuaInferCache::seed_self`], and where its
/// scope began.
#[derive(Debug)]
pub(crate) struct SelfSeed {
    seed: Option<(VarRefId, LuaType)>,
    mark: derivation::ScopeMark,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GenericCallBindings {
    Known(Vec<FuncGenericBinding>),
    Ambiguous,
}

impl GenericCallBindings {
    pub fn record(&mut self, new_bindings: Vec<FuncGenericBinding>) {
        match self {
            GenericCallBindings::Known(existing) => {
                if existing != &new_bindings {
                    *self = GenericCallBindings::Ambiguous;
                }
            }
            GenericCallBindings::Ambiguous => {}
        }
    }
}

#[derive(Debug, Clone)]
pub(crate) struct ActiveFlowWalk {
    key: VarRefCacheKey,
    key_hash: u64,
    realm: GmodRealm,
    origin: FlowOrigin,
    nodes: FxHashSet<FlowId>,
    /// The outermost walk of the same variable, whose `nodes` hold this walk's.
    outermost: Option<usize>,
}

/// Where a file assigns and jumps, for asking what a stretch of it may write.
#[derive(Debug, Default)]
pub(crate) struct FileWrites {
    /// The assignment statements, in position order.
    assigns: Vec<LuaSyntaxId>,
    /// The function bodies, or the chunk, that hold a `goto` of their own.
    goto_bodies: Vec<LuaSyntaxId>,
}

impl FileWrites {
    fn new(root: &LuaChunk) -> Self {
        let mut writes = Self::default();
        for node in root.syntax().descendants() {
            if LuaAssignStat::can_cast(node.kind().into()) {
                writes.assigns.push(LuaSyntaxId::from_node(&node));
            } else if LuaGotoStat::can_cast(node.kind().into())
                && let Some(body) = node.ancestors().find(|ancestor| {
                    let kind = ancestor.kind().into();
                    LuaClosureExpr::can_cast(kind) || LuaChunk::can_cast(kind)
                })
            {
                writes.goto_bodies.push(LuaSyntaxId::from_node(&body));
            }
        }
        writes
    }

    /// The assignment statements that start strictly between `start` and `end`.
    pub(crate) fn assigns_between(&self, start: TextSize, end: TextSize) -> &[LuaSyntaxId] {
        let from = self
            .assigns
            .partition_point(|assign| assign.get_range().start() <= start);
        let assigns = &self.assigns[from..];
        &assigns[..assigns.partition_point(|assign| assign.get_range().start() < end)]
    }

    pub(crate) fn jumps_within(&self, body: &LuaSyntaxNode) -> bool {
        !self.goto_bodies.is_empty() && self.goto_bodies.contains(&LuaSyntaxId::from_node(body))
    }
}

#[derive(Debug, Clone)]
pub struct LuaInferCache {
    file_id: FileId,
    config: CacheOptions,
    transaction: Option<Box<transaction::CacheUndo>>,
    pub expr_cache: TrackedMap<LuaSyntaxId, CacheEntry<LuaType>>,
    pub member_query_cache: FxHashMap<LuaSyntaxId, SmallBucket<MemberQueryMemo>>,
    pub member_query_in_progress: Vec<(LuaSyntaxId, LuaType)>,
    pub member_query_local_cache: FxHashMap<LuaSyntaxId, SmallBucket<MemberQueryLocalEntry>>,
    member_query_local_scope: derivation::ScopeMark,
    /// Expressions being inferred, and where each began: reaching one again
    /// is a recursion cut.
    pub(crate) expr_in_progress: FxHashMap<LuaSyntaxId, derivation::ScopeMark>,
    /// How often inference stopped at an expression, call, param or loop
    /// variable already being inferred.
    recursion_cuts: u64,
    /// Whether a semantic model infers through this cache itself. The index
    /// a model borrows stays as it is while the model lives.
    is_model_root: bool,
    /// Call-site function resolution, keyed by the cheap syntax identity.
    ///
    /// The previous key hashed the whole prefix `LuaType` on every call, even
    /// on a miss. The same call site can legitimately be queried with
    /// different prefix types (e.g. `infer_tpl_ref_call` re-enters with the
    /// extended type while the outer query holds `Ready`), so the prefix type
    /// cannot be dropped from the key — it now selects among a short
    /// per-site bucket by equality instead. Buckets stay tiny (one entry for
    /// almost every call site), lookup order never affects the answer, and the
    /// `Ready` recursion guard keeps its per-type granularity.
    #[allow(clippy::type_complexity)]
    pub call_cache: FxHashMap<
        (LuaSyntaxId, Option<usize>),
        Vec<(LuaType, CacheEntry<Arc<LuaFunctionType>>, Provenance)>,
    >,
    /// Call resolutions only the evaluation that made them may use.
    #[allow(clippy::type_complexity)]
    call_cache_local:
        FxHashMap<(LuaSyntaxId, Option<usize>), Vec<(LuaType, CacheEntry<Arc<LuaFunctionType>>)>>,
    pub call_arg_types_cache: TrackedMap<(LuaSyntaxId, Option<usize>), Arc<[(LuaType, TextRange)]>>,
    pub generic_call_bindings: Untracked<FxHashMap<LuaSyntaxId, GenericCallBindings>>,
    pub flow_node_cache: FxHashMap<VarRefCacheKey, FlowEntries>,
    pub(crate) condition_flow_cache: TrackedMap<FlowConditionKey, Option<Arc<LuaType>>>,
    /// Var refs whose flow entries include some only this evaluation may use.
    flow_local_keys: Vec<VarRefCacheKey>,
    /// The realm flow queries inherit, and the frame depth its scope began at.
    flow_query_realm: Option<(GmodRealm, u32)>,
    /// Flow nodes the normal-mode walks in progress are evaluating, so a
    /// nested query that reaches one answers `RecursiveInfer` instead of
    /// re-entering the walk through a loop back-edge.
    pub(crate) normal_flow_in_progress: Vec<ActiveFlowWalk>,
    normal_flow_set_pool: Vec<FxHashSet<FlowId>>,
    /// Scratch memo for one top-level closure-baseline query. Without it that
    /// walk re-derives each merge point once per path into it.
    ///
    /// Cleared when the outermost baseline query returns: a baseline answer
    /// depends on how far the pass has got, which is not in the key, so one
    /// must never answer a later query. A query for another variable that an
    /// inference during the walk starts is a query of its own, with its own
    /// memo (see [`Self::suspend_baseline`]).
    pub baseline_flow_memo:
        FxHashMap<(VarRefCacheKey, FlowCacheInnerKey), Result<LuaType, InferFailReason>>,
    pub baseline_flow_depth: u32,
    /// The variable the closure-baseline walk in progress is for.
    pub(crate) baseline_root: Option<VarRefCacheKey>,
    /// Where the outermost closure-baseline query began.
    pub(crate) baseline_scope: derivation::ScopeMark,
    /// Whether the numeric-index fast path applies to a var ref, keyed by the
    /// var ref plus the realm the query runs under (the index-key probe goes
    /// through `infer_expr`, which is realm sensitive).
    ///
    /// Derives from the immutable decl initializer plus inference results, so
    /// it is dropped wherever `expr_cache` is dropped.
    pub numeric_table_index_query_cache:
        TrackedMap<(VarRefCacheKey, Option<GmodRealm>), Option<(VarRefRootId, i64)>>,
    /// Result of the unambiguous-integer-const scan, keyed by name and the
    /// read position. The scan walks the whole decl tree, so each distinct
    /// (name, position) pays it at most once per inference wave. Dropped
    /// wherever `expr_cache` is dropped: the scanned types settle over waves.
    pub unambiguous_int_const_cache: Untracked<FxHashMap<(SmolStr, TextSize), Option<i64>>>,
    /// Lazily built per-file `name -> decls` lookup feeding the scan above.
    /// One decl-tree walk per wave instead of one per distinct (name,
    /// position) query. Derives only from the immutable decl tree, so it is
    /// dropped alongside the scan results.
    pub(crate) decl_name_index: Option<FxHashMap<SmolStr, Vec<LuaDeclId>>>,
    /// Whether the branch region between a flow node and a stop point
    /// contains a special call effect matching a var ref, keyed by
    /// (node, stop, var ref, whether a call statement passes it).
    ///
    /// Pure syntax plus the immutable flow index, so it survives deferred and
    /// unresolve clearing like the other structural caches.
    pub branch_special_call_effect_cache: TrackedMap<(FlowId, FlowId, VarRefCacheKey, u8), bool>,
    /// Whether the calls from a flow node back to the next one every walk stops
    /// at leave all variables they are not passed as they were.
    pub(crate) passable_calls_cache: TrackedMap<FlowId, bool>,
    /// Whether an expression folds to a constant, keyed by the expression.
    /// A local read shares its initializer's answer, so a chain of locals
    /// built from earlier ones is classified once per local.
    ///
    /// Pure syntax plus the file's declaration and reference indexes, so it
    /// survives deferred and unresolve clearing like the other structural
    /// caches.
    pub constant_expr_cache: TrackedMap<LuaSyntaxId, bool>,
    /// Empty `visited_flow_ids` buffers for the flow walk. A walk takes one
    /// and returns it afterwards, so repeated and nested walks (a merge point
    /// re-enters through `get_type_at_flow_with_origin`) reuse allocations.
    flow_walk_scratch: Vec<Vec<FlowId>>,
    /// The origin type flow walks of an index ref start from, and where the
    /// caller that set it began.
    index_ref_origin_type_cache:
        FxHashMap<VarRefCacheKey, (CacheEntry<LuaType>, derivation::ScopeMark)>,
    /// The context keys of the references whose walks start from a keyed
    /// origin now: index refs with an origin, and a seeded `self` by
    /// reference and by declaration.
    pub(crate) keyed: Vec<u64>,
    /// Each parameter's type and where it came from.
    pub(crate) param_type_cache: TrackedMap<LuaDeclId, CacheEntry<(LuaType, ParamInferenceSource)>>,
    /// The parameters being inferred, and where each began.
    pub(crate) param_in_progress: FxHashMap<LuaDeclId, derivation::ScopeMark>,
    /// The variable each expression names, if any.
    pub expr_var_ref_id_cache: TrackedMap<LuaSyntaxId, Option<VarRefId>>,
    /// Field comparisons with a literal whose owner is being narrowed by them,
    /// and where each narrowing began: a walk of a path under the owner stops
    /// there.
    pub(crate) field_literal_narrowing: FxHashMap<LuaSyntaxId, derivation::ScopeMark>,
    pub scripted_global_singleton_type_cache: Option<ScriptedSingletons>,
    /// The class of the gamemode the file belongs to.
    pub gamemode_class_cache: TrackedMap<(), Option<LuaTypeDeclId>>,
    pub(crate) file_writes_cache: TrackedMap<(), Arc<FileWrites>>,
    /// Cache for `self` type per enclosing method (keyed by LuaFuncStat syntax_id).
    /// Avoids repeated ancestor walks and type resolution for each `self` reference
    /// within the same method body.
    pub self_type_cache: TrackedMap<LuaSyntaxId, Option<LuaType>>,
    /// Region-aware base type seed for an implicit `self` flow query, set by
    /// `infer_self` for the duration of a single `infer_expr_narrow_type_with_self_base`
    /// call. When the flow walk reaches the origin for the matching `SelfRef`,
    /// this seed is used as the base type instead of the (position-insensitive)
    /// receiver decl/member cache, so reused locals resolve `self` per region
    /// while still going through the normal narrowing pipeline.
    pub self_base_seed: Option<(VarRefId, LuaType)>,
    /// Where `self_base_seed`'s scope began.
    pub(crate) self_base_seed_mark: derivation::ScopeMark,
    /// Flow entries of a reference walked from a given origin — a `self`
    /// seed or an index ref's member type — by that origin: they hold for it
    /// alone.
    keyed_flow_node_cache: FxHashMap<(VarRefCacheKey, LuaType), FlowEntries>,
    /// Keyed flow entry sets holding entries only this evaluation may use.
    keyed_flow_local_keys: Vec<(VarRefCacheKey, LuaType)>,
    /// Cache for `find_decl` results so that multiple diagnostic checkers
    /// processing the same file don't redo the full member-resolution chain.
    pub decl_cache: Untracked<FxHashMap<LuaSyntaxId, Option<LuaSemanticDeclId>>>,
    /// Cache for resolved generic-for variable types. For `pairs` loops over
    /// templated tables, each use of the loop value can otherwise re-run the
    /// full iterator inference from the enclosing `for` statement.
    pub for_range_iter_var_type_cache: Untracked<FxHashMap<LuaDeclId, CacheEntry<LuaType>>>,
    /// Cache for the in-place `ipairs` transform recogniser, keyed by the array
    /// local's declaration. `None` means the block holds no such transform loop;
    /// `Some((loop_end, element_type))` records where the transform completes and
    /// the element type it leaves, so a read is answered without re-scanning the
    /// declaration's block each time.
    pub in_place_ipairs_transform_cache:
        Untracked<FxHashMap<LuaDeclId, Option<(TextSize, LuaType)>>>,
    /// Keyed by where in the caller file the answer holds and whether the
    /// lookup reached the type from a subclass.
    pub dynamic_field_resolution_cache: TrackedMap<
        (
            LuaType,
            LuaMemberKey,
            crate::semantic::member::DynamicFieldSite,
            bool,
            bool,
        ),
        Option<(LuaType, Option<LuaSemanticDeclId>, bool, bool)>,
    >,
    /// A table literal's own informative answer for a literal key, by where
    /// in the caller file it holds. Union reads repeat it for every arm.
    pub exact_table_member_cache: TrackedMap<
        (
            (
                InFiled<TextRange>,
                LuaMemberKey,
                FileId,
                Option<InFiled<rowan::TextSize>>,
            ),
            crate::semantic::member::MemberReadSite,
        ),
        LuaType,
    >,
    /// Memo for `infer_owner_raw_member_type_with_realm`, keyed by owner, key,
    /// caller file, where in the file the answer holds and table-generation
    /// cutoff. The union fold over writers is identical for every read of the
    /// same member from the same place, so repeated reads share one answer.
    /// Position sensitivity comes only from offset visibility, which the read
    /// site and cutoff in the key capture. Derived from member/type/realm index state, so it is
    /// dropped wherever expression inference results are dropped.
    pub owner_raw_member_type_cache: TrackedMap<
        (
            LuaMemberOwner,
            LuaMemberKey,
            FileId,
            crate::semantic::member::MemberReadSite,
            Option<InFiled<TextSize>>,
        ),
        Result<LuaType, InferFailReason>,
    >,
    /// What a member's writers hold together, by the writers visible to a read.
    pub(crate) merged_member_type_cache: TrackedMap<crate::LuaMemberIndexItem, LuaType>,
    /// Whether some member of the name returns a type guard or guards its
    /// receiver.
    pub(crate) guard_member_key_cache: TrackedMap<crate::LuaMemberKey, bool>,
    /// What each global name holds where the given states run, outside a
    /// legacy module.
    pub(crate) global_type_cache: TrackedMap<
        (smol_str::SmolStr, Option<crate::GmodStateMask>),
        Result<LuaType, InferFailReason>,
    >,
    /// The supertypes of each class a read of the file in each realm sees.
    pub(crate) visible_super_types_cache:
        TrackedMap<(LuaTypeDeclId, GmodRealm), Option<Arc<[LuaType]>>>,
    /// The table literals backing each class. An entry without provenance
    /// carries the `DbIndex::type_structure_revision` it was found under and
    /// holds only while that revision does.
    #[allow(clippy::type_complexity)]
    pub(crate) local_class_tables_cache:
        TrackedMap<LuaTypeDeclId, (Option<u64>, Option<Arc<[crate::LuaMemberOwner]>>)>,
    /// Memo for `local_class_table_member_ids`, keyed by class and member key,
    /// with the revision of [`Self::local_class_tables_cache`] and the tables
    /// it was read from.
    #[allow(clippy::type_complexity)]
    pub local_class_table_member_ids_cache: TrackedMap<
        (LuaTypeDeclId, LuaMemberKey),
        (
            Option<u64>,
            Arc<[crate::LuaMemberOwner]>,
            Arc<Vec<LuaMemberId>>,
        ),
    >,
    pub dynamic_field_type_cache: TrackedMap<LuaMemberId, Option<LuaType>>,
    pub installed_binding_type_cache: TrackedMap<InstalledBindingCacheKey, Option<LuaType>>,
    pub installed_definition_rhs_cache:
        TrackedMap<(InFiled<TextRange>, GmodRealm), Option<LuaType>>,
    pub dynamic_field_shared_prefix_cache:
        TrackedMap<(u32, usize, VarRefCacheKey), (usize, Option<LuaType>)>,
    /// Dynamic fields being resolved, and where each began: a read of one is a
    /// recursion cut.
    pub dynamic_field_resolving: FxHashMap<LuaMemberId, derivation::ScopeMark>,
    pub installed_binding_resolving: FxHashMap<InstalledBindingCacheKey, derivation::ScopeMark>,
    pub vgui_parent_fallback_calls: FxHashSet<LuaSyntaxId>,
    /// `GetParent` reads answered *through* a resolved vgui parent chain.
    ///
    /// The mirror of [`Self::vgui_parent_fallback_calls`]: a chain answer taken
    /// before every group's relations landed can be one the final chain state
    /// contradicts, so the files holding these reads are re-derived alongside
    /// the fallback files once the chains settle.
    pub vgui_parent_chain_calls: FxHashSet<LuaSyntaxId>,
    /// Call sites of a local function, keyed by its declaration. Syntax ids,
    /// not nodes: red nodes are `!Send`.
    pub local_function_call_sites_cache: FxHashMap<LuaDeclId, Arc<Vec<LuaSyntaxId>>>,
    /// Whether a call diverges, keyed by the call expression. The flow walk asks
    /// this of every call node it reaches, and answering means resolving what
    /// the call targets through the reference, property, member and signature
    /// indexes.
    pub call_returns_never_cache: TrackedMap<LuaSyntaxId, bool>,
    /// The signatures a call may reach when every one asserts some of its
    /// arguments, keyed by the call expression. Asked of every call node the
    /// flow walk reaches that passes the variable, like
    /// [`Self::call_returns_never_cache`].
    pub asserting_callees_cache: TrackedMap<LuaSyntaxId, Option<Arc<[LuaSignatureId]>>>,
    /// Whether a call site's signature is generic, keyed by the call
    /// expression. Consulted per call-site during inference, so re-inferring
    /// the call prefix each time is avoided.
    pub signature_is_generic_cache: Untracked<FxHashMap<LuaSyntaxId, Option<bool>>>,
}

impl LuaInferCache {
    pub fn new(file_id: FileId, config: CacheOptions) -> Self {
        Self {
            file_id,
            transaction: None,
            config,
            expr_cache: Default::default(),
            member_query_cache: Default::default(),
            member_query_in_progress: Default::default(),
            member_query_local_cache: Default::default(),
            member_query_local_scope: Default::default(),
            expr_in_progress: Default::default(),
            recursion_cuts: 0,
            is_model_root: false,
            call_cache: Default::default(),
            call_cache_local: Default::default(),
            call_arg_types_cache: Default::default(),
            flow_node_cache: Default::default(),
            condition_flow_cache: Default::default(),
            flow_local_keys: Vec::new(),
            flow_query_realm: None,
            normal_flow_in_progress: Vec::new(),
            normal_flow_set_pool: Vec::new(),
            baseline_flow_memo: Default::default(),
            baseline_flow_depth: 0,
            baseline_root: None,
            baseline_scope: derivation::ScopeMark::default(),
            numeric_table_index_query_cache: Default::default(),
            unambiguous_int_const_cache: Default::default(),
            decl_name_index: None,
            branch_special_call_effect_cache: Default::default(),
            passable_calls_cache: Default::default(),
            constant_expr_cache: Default::default(),
            flow_walk_scratch: Vec::new(),
            index_ref_origin_type_cache: Default::default(),
            keyed: Vec::new(),
            param_type_cache: Default::default(),
            param_in_progress: Default::default(),
            expr_var_ref_id_cache: Default::default(),
            field_literal_narrowing: Default::default(),
            scripted_global_singleton_type_cache: None,
            gamemode_class_cache: Default::default(),
            file_writes_cache: Default::default(),
            self_type_cache: Default::default(),
            self_base_seed: None,
            self_base_seed_mark: derivation::ScopeMark::default(),
            keyed_flow_node_cache: Default::default(),
            keyed_flow_local_keys: Vec::new(),
            decl_cache: Default::default(),
            for_range_iter_var_type_cache: Default::default(),
            in_place_ipairs_transform_cache: Default::default(),
            dynamic_field_resolution_cache: Default::default(),
            exact_table_member_cache: Default::default(),
            owner_raw_member_type_cache: Default::default(),
            merged_member_type_cache: Default::default(),
            guard_member_key_cache: Default::default(),
            global_type_cache: Default::default(),
            visible_super_types_cache: Default::default(),
            local_class_tables_cache: Default::default(),
            local_class_table_member_ids_cache: Default::default(),
            dynamic_field_type_cache: Default::default(),
            installed_binding_type_cache: Default::default(),
            installed_definition_rhs_cache: Default::default(),
            dynamic_field_shared_prefix_cache: Default::default(),
            dynamic_field_resolving: Default::default(),
            installed_binding_resolving: Default::default(),
            vgui_parent_fallback_calls: Default::default(),
            vgui_parent_chain_calls: Default::default(),
            local_function_call_sites_cache: Default::default(),
            call_returns_never_cache: Default::default(),
            asserting_callees_cache: Default::default(),
            signature_is_generic_cache: Default::default(),
            generic_call_bindings: Default::default(),
        }
    }

    pub(super) fn mark_model_root(&mut self) {
        self.is_model_root = true;
    }

    /// Stops inference at something already being inferred. What asked depends
    /// on where inference began, see [`Self::recursion_cuts`].
    pub(crate) fn cut_recursion(&mut self) -> InferFailReason {
        self.recursion_cuts += 1;
        InferFailReason::RecursiveInfer
    }

    pub(crate) fn recursion_cuts(&self) -> u64 {
        self.recursion_cuts
    }

    pub fn member_query_local_context(&mut self) -> Option<(Option<GmodRealm>, Gates)> {
        if !self.expr_in_progress.is_empty() {
            return None;
        }
        self.member_query_evaluation_context()
    }

    /// The context a member query made while expressions are being inferred
    /// shares with later ones. Its answer holds for them if computing it cut
    /// no recursion.
    pub(crate) fn member_query_nested_context(&mut self) -> Option<(Option<GmodRealm>, Gates)> {
        if !self.normal_flow_in_progress.is_empty()
            || !self.field_literal_narrowing.is_empty()
            || !self.dynamic_field_resolving.is_empty()
            || !self.installed_binding_resolving.is_empty()
        {
            return None;
        }
        self.member_query_evaluation_context()
    }

    /// Whether what this cache computes for its file's diagnostics holds until
    /// they are done: nothing writes to the index before then.
    fn diagnoses_settled_file(&self) -> bool {
        match derivation::current() {
            Some(id) => id == derivation::DerivationId::diagnostics(self.file_id),
            None => self.is_model_root,
        }
    }

    fn member_query_evaluation_context(&mut self) -> Option<(Option<GmodRealm>, Gates)> {
        if !self.config.analysis_phase.is_diagnostics()
            || !self.diagnoses_settled_file()
            || !self.member_query_in_progress.is_empty()
            || !self.keyed.is_empty()
            || self.self_base_seed.is_some()
            || self.baseline_flow_depth != 0
        {
            return None;
        }
        let scope = derivation::scope_mark();
        if scope != self.member_query_local_scope {
            self.member_query_local_cache.clear();
            self.member_query_local_scope = scope;
        }
        Some((
            self.flow_query_realm.map(|(realm, _)| realm),
            self.view_gates(),
        ))
    }

    pub fn get_member_query_local(
        &self,
        syntax_id: LuaSyntaxId,
        prefix_type: &LuaType,
        realm: Option<GmodRealm>,
        gates: Gates,
    ) -> Option<Result<LuaType, InferFailReason>> {
        self.member_query_local_cache
            .get(&syntax_id)
            .and_then(|bucket| {
                bucket
                    .as_slice()
                    .iter()
                    .find(|(ty, r, g, _)| *r == realm && *g == gates && ty == prefix_type)
            })
            .map(|(_, _, _, value)| value.clone())
    }

    pub fn insert_member_query_local(
        &mut self,
        syntax_id: LuaSyntaxId,
        prefix_type: LuaType,
        realm: Option<GmodRealm>,
        gates: Gates,
        value: Result<LuaType, InferFailReason>,
    ) {
        match self.member_query_local_cache.get_mut(&syntax_id) {
            Some(bucket) => {
                match bucket
                    .as_mut_slice()
                    .iter_mut()
                    .find(|(ty, r, g, _)| *r == realm && *g == gates && *ty == prefix_type)
                {
                    Some(slot) => slot.3 = value,
                    None => bucket.push((prefix_type, realm, gates, value)),
                }
            }
            None => {
                self.member_query_local_cache.insert(
                    syntax_id,
                    SmallBucket::One((prefix_type, realm, gates, value)),
                );
            }
        }
    }

    #[track_caller]
    pub fn get_member_query_cache(
        &mut self,
        syntax_id: LuaSyntaxId,
        prefix_type: &LuaType,
    ) -> Option<Result<LuaType, InferFailReason>> {
        let lookup = self.lookup();
        let bucket = self.member_query_cache.get(&syntax_id)?;
        let at = bucket
            .as_slice()
            .iter()
            .position(|(ty, _, _)| ty == prefix_type)?;
        let entry = &bucket.as_slice()[at];
        match derivation::reuse(&entry.2, lookup.gates, &self.keyed, lookup.realm) {
            Reuse::Held => Some(entry.1.clone()),
            Reuse::Stale => {
                self.capture_member_query(&syntax_id);
                let remove_key = match self.member_query_cache.get_mut(&syntax_id) {
                    Some(SmallBucket::One(_)) => true,
                    Some(SmallBucket::Many(items)) => {
                        let _ = items.swap_remove(at);
                        items.is_empty()
                    }
                    None => false,
                };
                if remove_key {
                    self.member_query_cache.remove(&syntax_id);
                }
                None
            }
            Reuse::Elsewhere => None,
        }
    }

    pub fn insert_member_query_cache(
        &mut self,
        syntax_id: LuaSyntaxId,
        prefix_type: LuaType,
        value: Result<LuaType, InferFailReason>,
        provenance: Provenance,
    ) {
        self.capture_member_query(&syntax_id);
        match self.member_query_cache.get_mut(&syntax_id) {
            Some(bucket) => {
                match bucket
                    .as_mut_slice()
                    .iter_mut()
                    .find(|(ty, _, _)| *ty == prefix_type)
                {
                    Some(slot) => *slot = (prefix_type, value, provenance),
                    None => bucket.push((prefix_type, value, provenance)),
                }
            }
            None => {
                self.member_query_cache.insert(
                    syntax_id,
                    SmallBucket::One((prefix_type, value, provenance)),
                );
            }
        }
    }

    #[cfg(test)]
    pub fn member_query_cache_provenance(
        &self,
        syntax_id: LuaSyntaxId,
        prefix_type: &LuaType,
    ) -> Option<&Provenance> {
        self.member_query_cache
            .get(&syntax_id)?
            .as_slice()
            .iter()
            .find(|(ty, _, _)| ty == prefix_type)
            .map(|(_, _, provenance)| provenance)
    }

    #[cfg(test)]
    pub fn member_query_cache_peek(
        &self,
        syntax_id: LuaSyntaxId,
        prefix_type: &LuaType,
    ) -> Option<&Result<LuaType, InferFailReason>> {
        self.member_query_cache
            .get(&syntax_id)?
            .as_slice()
            .iter()
            .find(|(ty, _, _)| ty == prefix_type)
            .map(|(_, value, _)| value)
    }

    pub fn get_config(&self) -> &CacheOptions {
        &self.config
    }

    pub fn config_mut(&mut self) -> &mut CacheOptions {
        &mut self.config
    }

    pub fn get_file_id(&self) -> FileId {
        self.file_id
    }

    pub(crate) fn absorb_definition_cache(&mut self, child: Self) {
        self.dynamic_field_type_cache = child.dynamic_field_type_cache;
        self.installed_binding_type_cache = child.installed_binding_type_cache;
        self.installed_definition_rhs_cache = child.installed_definition_rhs_cache;
    }

    /// An empty cache inferring under the same view and scoped context.
    pub fn fork_fresh(&self) -> Self {
        let mut fresh = Self::new(self.file_id, self.config.clone());
        fresh.flow_query_realm = self.flow_query_realm;
        fresh.self_base_seed = self.self_base_seed.clone();
        fresh.self_base_seed_mark = self.self_base_seed_mark;
        fresh.index_ref_origin_type_cache = self.index_ref_origin_type_cache.clone();
        fresh.keyed = self.keyed.clone();
        fresh
    }

    /// The view gates this cache infers under.
    fn view_gates(&self) -> Gates {
        let phase = match self.config.analysis_phase {
            LuaAnalysisPhase::Ordered => ORDERED_PHASE_GATE,
            LuaAnalysisPhase::Force => FORCE_PHASE_GATE,
            LuaAnalysisPhase::Diagnostics => DIAGNOSTICS_PHASE_GATE,
            LuaAnalysisPhase::Unordered => 0,
        };
        (u8::from(self.config.dynamic_fields_visible) * DYNAMIC_FIELDS_GATE)
            | (u8::from(self.config.call_site_params_visible) * CALL_SITE_PARAMS_GATE)
            | phase
    }

    /// What a tracked lookup is made under now.
    pub fn lookup(&self) -> Lookup {
        Lookup {
            gates: self.view_gates(),
            realm: self.flow_query_realm,
        }
    }

    /// Closes a frame opened for a memo miss: what the value was computed
    /// from, or `None` when it stays with this evaluation.
    #[track_caller]
    pub fn close_frame(&self, frame: Option<OpenFrame>) -> Option<Provenance> {
        derivation::close_frame(frame?, self.view_gates())
    }

    /// Under `GLUALS_CHECK_CACHE`, starts watching lookups for a value another
    /// evaluation computed; see [`Self::check_reuse`].
    pub(crate) fn watch_reuse(&self) {
        if derivation::check_cache() {
            derivation::take_reused_across();
        }
    }

    /// Under `GLUALS_CHECK_CACHE`, when a lookup since [`Self::watch_reuse`]
    /// took a value another evaluation computed, computes it again in a fresh
    /// cache and reports any difference.
    pub(crate) fn check_reuse<T: PartialEq + std::fmt::Debug>(
        &self,
        site: impl std::fmt::Debug,
        shared: &T,
        recompute: impl FnOnce(&mut Self) -> Option<T>,
    ) {
        if !(derivation::check_cache() && derivation::take_reused_across()) {
            return;
        }
        let fresh = recompute(&mut self.fork_fresh());
        if derivation::worker_requires_canonical() {
            return;
        }
        if fresh.as_ref() != Some(shared) {
            eprintln!(
                "[cache] mismatch {:?} {site:?} {:?} shared={shared:?} fresh={fresh:?}",
                self.get_file_id(),
                derivation::current(),
            );
        }
    }

    /// The realm flow queries inherit, if one is set.
    pub fn query_realm(&self) -> Option<GmodRealm> {
        match self.flow_query_realm {
            Some((realm, base)) => {
                derivation::consult_realm(Some(realm), base);
                Some(realm)
            }
            None => {
                derivation::consult_realm(None, 0);
                None
            }
        }
    }

    /// Sets the realm nested flow queries inherit; hand the result back to
    /// [`Self::restore_query_realm`].
    pub fn set_query_realm(&mut self, realm: Option<GmodRealm>) -> Option<(GmodRealm, u32)> {
        let depth = derivation::frame_depth();
        std::mem::replace(
            &mut self.flow_query_realm,
            realm.map(|realm| (realm, depth)),
        )
    }

    pub fn restore_query_realm(&mut self, previous: Option<(GmodRealm, u32)>) {
        self.flow_query_realm = previous;
    }

    /// Seeds the walks of the implicit `self` `var_ref_id` with `seed`; hand
    /// the result back to [`Self::restore_self_seed`].
    pub(crate) fn seed_self(&mut self, var_ref_id: VarRefId, seed: LuaType) -> SelfSeed {
        let previous = SelfSeed {
            seed: self.self_base_seed.take(),
            mark: std::mem::replace(&mut self.self_base_seed_mark, derivation::scope_mark()),
        };
        if let Some((seeded, _)) = &previous.seed {
            self.unkey(Self::seed_keys(seeded));
        }
        self.key(Self::seed_keys(&var_ref_id));
        self.self_base_seed = Some((var_ref_id, seed));
        previous
    }

    pub(crate) fn restore_self_seed(&mut self, previous: SelfSeed) {
        if let Some((seeded, _)) = self.self_base_seed.take() {
            self.unkey(Self::seed_keys(&seeded));
        }
        if let Some((seeded, _)) = &previous.seed {
            self.key(Self::seed_keys(seeded));
        }
        self.self_base_seed = previous.seed;
        self.self_base_seed_mark = previous.mark;
    }

    /// The context keys a seed for `var_ref_id` answers: the reference, and
    /// its declaration.
    fn seed_keys(var_ref_id: &VarRefId) -> impl Iterator<Item = u64> {
        std::iter::once(Self::flow_context_key(&VarRefCacheKey::from(var_ref_id))).chain(
            var_ref_id
                .get_decl_id_ref()
                .map(Self::self_decl_context_key),
        )
    }

    fn key(&mut self, keys: impl Iterator<Item = u64>) {
        self.keyed.extend(keys);
    }

    fn unkey(&mut self, keys: impl Iterator<Item = u64>) {
        for key in keys {
            if let Some(at) = self.keyed.iter().position(|keyed| *keyed == key) {
                self.keyed.swap_remove(at);
            }
        }
    }

    /// Sets the closure-baseline walk in progress aside, so a query for another
    /// variable runs as a walk of its own; hand the result back to
    /// [`Self::resume_baseline`].
    pub(crate) fn suspend_baseline(&mut self) -> SuspendedBaseline {
        SuspendedBaseline {
            memo: std::mem::take(&mut self.baseline_flow_memo),
            depth: std::mem::take(&mut self.baseline_flow_depth),
            root: self.baseline_root.take(),
            scope: self.baseline_scope,
        }
    }

    /// Resumes the walk [`Self::suspend_baseline`] set aside.
    pub(crate) fn resume_baseline(&mut self, suspended: SuspendedBaseline) {
        self.baseline_flow_memo = suspended.memo;
        self.baseline_flow_depth = suspended.depth;
        self.baseline_root = suspended.root;
        self.baseline_scope = suspended.scope;
    }

    /// Whether dynamic fields are visible, noting the gate consulted.
    pub fn dynamic_fields_visible(&self) -> bool {
        derivation::consult_gates(DYNAMIC_FIELDS_GATE);
        self.config.dynamic_fields_visible
    }

    /// Marks `call` as a `GetParent` read the vgui parent fallback answered.
    /// Readers of the call learn it from here, not from the value, so the
    /// value stays with this evaluation.
    pub(crate) fn mark_vgui_parent_fallback(&mut self, call: LuaSyntaxId) {
        derivation::taint();
        self.vgui_parent_fallback_calls.insert(call);
    }

    /// Marks `call` as a `GetParent` read answered through a resolved vgui
    /// parent chain; see [`Self::mark_vgui_parent_fallback`].
    pub(crate) fn mark_vgui_parent_chain(&mut self, call: LuaSyntaxId) {
        derivation::taint();
        self.vgui_parent_chain_calls.insert(call);
    }

    /// Whether inference runs in the ordered phase, noting the gate consulted.
    pub fn phase_is_ordered(&self) -> bool {
        derivation::consult_gates(ORDERED_PHASE_GATE);
        self.config.analysis_phase.is_ordered()
    }

    /// Whether inference runs in the force phase, noting the gate consulted.
    pub fn phase_is_force(&self) -> bool {
        derivation::consult_gates(FORCE_PHASE_GATE);
        self.config.analysis_phase.is_force()
    }

    /// Whether inference runs for diagnostics, noting the gate consulted.
    pub fn phase_is_diagnostics(&self) -> bool {
        derivation::consult_gates(DIAGNOSTICS_PHASE_GATE);
        self.config.analysis_phase.is_diagnostics()
    }

    /// Whether call-site parameter facts are visible, noting the gate
    /// consulted.
    pub fn call_site_params_visible(&self) -> bool {
        derivation::consult_gates(CALL_SITE_PARAMS_GATE);
        self.config.call_site_params_visible
    }

    /// Presize the maps the file walk and the deferred waves fill, from the
    /// same text-length hint the member/reference indexes reserve with
    /// (`crate::compilation::analyzer::common::estimate_file_index_entries`).
    ///
    /// `expr_cache` alone takes roughly one entry per expression — for a large
    /// file that is thousands of inserts, each one a rehash step on an
    /// unsized map, repeated on every worker walk. `HashMap::clear` keeps
    /// capacity, so sizing once here also covers every deferred-results wave
    /// that reuses this cache. Fractions keep the small maps near their
    /// measured occupancy; under- or over-reserving only changes how much
    /// rehashing remains, never what is cached.
    pub fn reserve_inference_maps(&mut self, entries: usize) {
        self.expr_cache.reserve(entries);
        self.expr_var_ref_id_cache.reserve(entries / 2);
        self.decl_cache.reserve(entries / 4);
        self.call_cache.reserve(entries / 8);
        self.self_type_cache.reserve(entries / 8);
        self.flow_node_cache.reserve(entries / 8);
        self.param_type_cache.reserve(entries / 8);
        self.for_range_iter_var_type_cache.reserve(entries / 16);
    }

    /// The value `map` holds for `key` if it holds now, recording what it was
    /// computed from.
    #[track_caller]
    pub fn tracked_get<K: std::hash::Hash + Eq + Clone, V: Clone>(
        &mut self,
        map: fn(&mut Self) -> &mut TrackedMap<K, V>,
        key: &K,
    ) -> Option<V> {
        let lookup = self.lookup();
        let keyed = std::mem::take(&mut self.keyed);
        let value = map(self).get(key, lookup, &keyed).cloned();
        self.keyed = keyed;
        value
    }

    /// [`FileWrites`] of this cache's file, whose chunk is `root`.
    pub(crate) fn file_writes(&mut self, root: &LuaChunk) -> Arc<FileWrites> {
        if let Some(writes) = self.tracked_get(|cache| &mut cache.file_writes_cache, &()) {
            return writes;
        }
        let frame = derivation::open_frame();
        let writes = Arc::new(FileWrites::new(root));
        self.tracked_insert(
            |cache| &mut cache.file_writes_cache,
            (),
            Arc::clone(&writes),
            frame,
        );
        writes
    }

    /// Closes `frame` and stores which variable the expression `syntax_id`
    /// names. That it names none is kept only when `frame` vouches for it: cut
    /// short by a recursion, a later lookup may still find one.
    #[track_caller]
    pub(crate) fn insert_expr_var_ref(
        &mut self,
        syntax_id: LuaSyntaxId,
        var_ref_id: Option<VarRefId>,
        frame: Option<OpenFrame>,
    ) {
        let provenance = self.close_frame(frame);
        if var_ref_id.is_some() || provenance.is_some() {
            self.expr_var_ref_id_cache
                .insert(syntax_id, var_ref_id, provenance);
        }
    }

    /// Closes `frame` and stores the value computed in it.
    #[track_caller]
    pub fn tracked_insert<K: std::hash::Hash + Eq + Clone, V>(
        &mut self,
        map: fn(&mut Self) -> &mut TrackedMap<K, V>,
        key: K,
        value: V,
        frame: Option<OpenFrame>,
    ) {
        let provenance = self.close_frame(frame);
        map(self).insert(key, value, provenance);
    }

    /// Runs `f` inferring under `config`: memos made under another view are
    /// kept only where tracked, and checked against the view they consulted.
    pub fn with_config<T>(&mut self, config: CacheOptions, f: impl FnOnce(&mut Self) -> T) -> T {
        let previous = std::mem::replace(&mut self.config, config);
        self.clear();
        let result = f(self);
        self.clear();
        self.config = previous;
        result
    }

    pub fn set_phase(&mut self, phase: LuaAnalysisPhase) {
        self.config.analysis_phase = phase;
    }

    /// Records the bindings a generic call resolved with, for the statement
    /// walk to read back: a side channel, so a memo computed through it is
    /// not reusable without it.
    pub fn record_generic_call_bindings(
        &mut self,
        syntax_id: LuaSyntaxId,
        bindings: Vec<FuncGenericBinding>,
    ) {
        derivation::taint();
        match self.generic_call_bindings.0.entry(syntax_id) {
            std::collections::hash_map::Entry::Occupied(mut entry) => {
                entry.get_mut().record(bindings);
            }
            std::collections::hash_map::Entry::Vacant(entry) => {
                entry.insert(GenericCallBindings::Known(bindings));
            }
        }
    }

    pub fn get_generic_call_bindings(
        &self,
        syntax_id: &LuaSyntaxId,
    ) -> Option<&[FuncGenericBinding]> {
        match self.generic_call_bindings.get(syntax_id) {
            Some(GenericCallBindings::Known(bindings)) => Some(bindings),
            _ => None,
        }
    }

    pub fn record_missed_member_read(
        &mut self,
        db: &crate::DbIndex,
        owner: crate::LuaMemberOwner,
        key: LuaMemberKey,
    ) {
        crate::semantic::member::record_member_slot_read(db, &owner, &key);
    }

    /// Drops every memo a write may have made stale while retaining table
    /// capacity for the rest of the pass. Tracked entries stay: each is
    /// checked against its reads when next used.
    pub fn clear(&mut self) {
        self.expr_cache.clear_local();
        self.condition_flow_cache.clear_local();
        self.member_query_in_progress.clear();
        self.normal_flow_in_progress.clear();
        self.member_query_local_cache.clear();
        self.expr_in_progress.clear();
        self.expr_var_ref_id_cache.clear_local();
        self.call_returns_never_cache.clear_local();
        self.asserting_callees_cache.clear_local();
        self.visible_super_types_cache.clear_local();
        self.local_class_tables_cache.clear_local();
        self.local_class_table_member_ids_cache.clear_local();
        self.dynamic_field_resolution_cache.clear_local();
        self.exact_table_member_cache.clear_local();
        self.numeric_table_index_query_cache.clear_local();
        self.branch_special_call_effect_cache.clear_local();
        self.passable_calls_cache.clear_local();
        self.constant_expr_cache.clear_local();
        for key in self.flow_local_keys.drain(..) {
            if let Some(entries) = self.flow_node_cache.get_mut(&key) {
                entries.clear_local();
            }
        }
        self.clear_keyed_flow_locals();
        self.call_cache_local.clear();
        self.call_arg_types_cache.clear_local();
        self.generic_call_bindings.0.clear();
        self.flow_query_realm = None;
        self.baseline_flow_memo.clear();
        self.baseline_flow_depth = 0;
        self.baseline_root = None;
        self.unambiguous_int_const_cache.0.clear();
        self.index_ref_origin_type_cache.clear();
        self.keyed.clear();
        self.param_type_cache.clear_local();
        self.param_in_progress.clear();
        self.field_literal_narrowing.clear();
        self.self_type_cache.clear_local();
        self.self_base_seed = None;
        self.gamemode_class_cache.clear_local();
        self.file_writes_cache.clear_local();

        self.decl_cache.0.clear();
        self.for_range_iter_var_type_cache.0.clear();
        self.in_place_ipairs_transform_cache.0.clear();
        self.owner_raw_member_type_cache.clear_local();
        self.merged_member_type_cache.clear_local();
        self.guard_member_key_cache.clear_local();
        self.global_type_cache.clear_local();
        self.dynamic_field_type_cache.clear_local();
        self.installed_binding_type_cache.clear_local();
        self.installed_definition_rhs_cache.clear_local();
        self.dynamic_field_shared_prefix_cache.clear_local();
        self.dynamic_field_resolving.clear();
        self.installed_binding_resolving.clear();
        self.vgui_parent_fallback_calls.clear();
        self.vgui_parent_chain_calls.clear();
        self.local_function_call_sites_cache.clear();
        self.signature_is_generic_cache.0.clear();
    }

    /// [`Self::clear`]s a memo stored between evaluations, and frees the room
    /// its local values took. A memo is parked before it is stored; `clear` on
    /// its own keeps table capacity for the rest of the pass.
    pub fn park(&mut self) {
        fn release_map<K, V, S: Default>(map: &mut std::collections::HashMap<K, V, S>) {
            if map.capacity() > 0 {
                *map = std::collections::HashMap::default();
            }
        }
        fn release_set<T, S: Default>(set: &mut std::collections::HashSet<T, S>) {
            if set.capacity() > 0 {
                *set = std::collections::HashSet::default();
            }
        }
        for key in std::mem::take(&mut self.flow_local_keys) {
            if let Some(entries) = self.flow_node_cache.get_mut(&key) {
                entries.clear_local();
                entries.release_local();
            }
        }
        for key in std::mem::take(&mut self.keyed_flow_local_keys) {
            if let Some(entries) = self.keyed_flow_node_cache.get_mut(&key) {
                entries.clear_local();
                entries.release_local();
            }
        }
        self.clear();
        self.decl_name_index = None;
        release_map(&mut self.expr_in_progress);
        release_map(&mut self.call_cache_local);
        release_map(&mut self.generic_call_bindings.0);
        release_map(&mut self.baseline_flow_memo);
        release_map(&mut self.unambiguous_int_const_cache.0);
        release_map(&mut self.index_ref_origin_type_cache);
        release_map(&mut self.param_in_progress);
        release_map(&mut self.field_literal_narrowing);
        release_map(&mut self.decl_cache.0);
        release_map(&mut self.for_range_iter_var_type_cache.0);
        release_map(&mut self.in_place_ipairs_transform_cache.0);
        release_map(&mut self.dynamic_field_resolving);
        release_map(&mut self.installed_binding_resolving);
        release_set(&mut self.vgui_parent_fallback_calls);
        release_set(&mut self.vgui_parent_chain_calls);
        release_map(&mut self.local_function_call_sites_cache);
        release_map(&mut self.signature_is_generic_cache.0);
        release_map(&mut self.member_query_local_cache);
        if self.normal_flow_in_progress.capacity() > 0 {
            self.normal_flow_in_progress = Vec::new();
        }
        if self.normal_flow_set_pool.capacity() > 0 {
            self.normal_flow_set_pool = Vec::new();
        }
        if self.member_query_in_progress.capacity() > 0 {
            self.member_query_in_progress = Vec::new();
        }
        macro_rules! release {
            ($($field:ident),+ $(,)?) => {
                $(self.$field.release_local();)+
            };
        }
        release!(
            expr_cache,
            call_arg_types_cache,
            condition_flow_cache,
            numeric_table_index_query_cache,
            branch_special_call_effect_cache,
            passable_calls_cache,
            constant_expr_cache,
            expr_var_ref_id_cache,
            self_type_cache,
            param_type_cache,
            dynamic_field_resolution_cache,
            exact_table_member_cache,
            visible_super_types_cache,
            local_class_tables_cache,
            local_class_table_member_ids_cache,
            dynamic_field_type_cache,
            installed_binding_type_cache,
            installed_definition_rhs_cache,
            dynamic_field_shared_prefix_cache,
            call_returns_never_cache,
            asserting_callees_cache,
            owner_raw_member_type_cache,
            merged_member_type_cache,
            guard_member_key_cache,
            global_type_cache,
            gamemode_class_cache,
            file_writes_cache,
        );
    }

    pub fn get_flow_cache_with_origin(
        &mut self,
        var_ref_id: &VarRefId,
        flow_id: FlowId,
        query_realm: GmodRealm,
        origin: FlowOrigin,
    ) -> Option<&CacheEntry<Arc<LuaType>>> {
        let cache_key = VarRefCacheKey::from(var_ref_id);
        self.get_flow_cache_with_origin_by_key(&cache_key, flow_id, query_realm, origin)
    }

    pub fn set_flow_cache_with_origin(
        &mut self,
        var_ref_id: &VarRefId,
        flow_id: FlowId,
        query_realm: GmodRealm,
        origin: FlowOrigin,
        entry: CacheEntry<Arc<LuaType>>,
    ) {
        let cache_key = VarRefCacheKey::from(var_ref_id);
        self.set_flow_cache_with_origin_by_key(
            &cache_key,
            flow_id,
            query_realm,
            origin,
            entry,
            None,
        );
    }

    #[track_caller]
    pub fn get_flow_cache_with_origin_by_key(
        &mut self,
        cache_key: &VarRefCacheKey,
        flow_id: FlowId,
        query_realm: GmodRealm,
        origin: FlowOrigin,
    ) -> Option<&CacheEntry<Arc<LuaType>>> {
        let lookup = self.lookup();
        let (value, changed) = self.flow_node_cache.get_mut(cache_key)?.get_with_changes(
            &(flow_id, query_realm, origin),
            lookup,
            &self.keyed,
        );
        if changed && let Some(undo) = &mut self.transaction {
            undo.touch_flow(cache_key);
        }
        value
    }

    pub fn set_flow_cache_with_origin_by_key(
        &mut self,
        cache_key: &VarRefCacheKey,
        flow_id: FlowId,
        query_realm: GmodRealm,
        origin: FlowOrigin,
        entry: CacheEntry<Arc<LuaType>>,
        provenance: Option<Provenance>,
    ) {
        let is_local = provenance.is_none();
        if !is_local {
            self.touch_flow(cache_key);
        }
        if let Some(by_flow) = self.flow_node_cache.get_mut(cache_key) {
            let had_local = by_flow.has_local();
            by_flow.insert((flow_id, query_realm, origin), entry, provenance);
            if is_local && !had_local {
                self.flow_local_keys.push(cache_key.clone());
            }
            return;
        }
        self.capture_new_flow(cache_key);
        if is_local {
            self.flow_local_keys.push(cache_key.clone());
        }
        self.flow_node_cache
            .entry(cache_key.clone())
            .or_default()
            .insert((flow_id, query_realm, origin), entry, provenance);
    }

    pub(crate) fn set_flow_cache_batch_with_origin_by_key(
        &mut self,
        cache_key: &VarRefCacheKey,
        visited_flow_ids: &[FlowId],
        flow_id: FlowId,
        query_realm: GmodRealm,
        origin: FlowOrigin,
        entry: CacheEntry<Arc<LuaType>>,
        provenance: Option<Provenance>,
    ) {
        // The walk ordinarily visits its starting node first. The final
        // insert below already publishes it, so reserve and insert it once.
        let visited_flow_ids = visited_flow_ids
            .strip_prefix(&[flow_id])
            .unwrap_or(visited_flow_ids);
        let is_local = provenance.is_none();
        if !is_local {
            self.touch_flow(cache_key);
        }
        if let Some(by_flow) = self.flow_node_cache.get_mut(cache_key) {
            let had_local = by_flow.has_local();
            by_flow.reserve_for(visited_flow_ids.len() + 1, !is_local);
            for visited_flow_id in visited_flow_ids {
                by_flow.insert(
                    (*visited_flow_id, query_realm, origin),
                    entry.clone(),
                    provenance.clone(),
                );
            }
            by_flow.insert((flow_id, query_realm, origin), entry, provenance);
            if is_local && !had_local {
                self.flow_local_keys.push(cache_key.clone());
            }
            return;
        }
        self.capture_new_flow(cache_key);
        if is_local {
            self.flow_local_keys.push(cache_key.clone());
        }
        let by_flow = self.flow_node_cache.entry(cache_key.clone()).or_default();
        by_flow.reserve_for(visited_flow_ids.len() + 1, !is_local);
        for visited_flow_id in visited_flow_ids {
            by_flow.insert(
                (*visited_flow_id, query_realm, origin),
                entry.clone(),
                provenance.clone(),
            );
        }
        by_flow.insert((flow_id, query_realm, origin), entry, provenance);
    }

    /// Takes an empty flow-walk scratch buffer.
    pub(crate) fn take_flow_walk_scratch(&mut self) -> Vec<FlowId> {
        self.flow_walk_scratch.pop().unwrap_or_default()
    }

    pub(crate) fn return_flow_walk_scratch(&mut self, mut scratch: Vec<FlowId>) {
        scratch.clear();
        self.flow_walk_scratch.push(scratch);
    }

    pub(crate) fn begin_normal_flow_walk(
        &mut self,
        key: VarRefCacheKey,
        realm: GmodRealm,
        origin: FlowOrigin,
    ) {
        use std::hash::BuildHasher;
        let key_hash = rustc_hash::FxBuildHasher.hash_one(&key);
        let outermost = self.normal_flow_in_progress.iter().position(|walk| {
            walk.key_hash == key_hash
                && walk.realm == realm
                && walk.origin == origin
                && walk.key == key
        });
        let nodes = match outermost {
            Some(_) => FxHashSet::default(),
            None => self.normal_flow_set_pool.pop().unwrap_or_default(),
        };
        self.normal_flow_in_progress.push(ActiveFlowWalk {
            key,
            key_hash,
            realm,
            origin,
            nodes,
            outermost,
        });
    }

    /// Marks `flow_id` as reached by the innermost walk, or answers `false`
    /// when a walk of the same variable in progress already reached it.
    pub(crate) fn mark_normal_flow_visited(&mut self, flow_id: FlowId) -> bool {
        let len = self.normal_flow_in_progress.len();
        debug_assert!(len > 0);
        let holder = self.normal_flow_in_progress[len - 1]
            .outermost
            .unwrap_or(len - 1);
        self.normal_flow_in_progress[holder].nodes.insert(flow_id)
    }

    /// Ends the innermost walk, which marked `visited`.
    pub(crate) fn end_normal_flow_walk(&mut self, visited: &[FlowId]) {
        let Some(mut walk) = self.normal_flow_in_progress.pop() else {
            return;
        };
        if let Some(outermost) = walk.outermost {
            let nodes = &mut self.normal_flow_in_progress[outermost].nodes;
            for flow_id in visited {
                nodes.remove(flow_id);
            }
            return;
        }
        walk.nodes.clear();
        if walk.nodes.capacity() <= 256 && self.normal_flow_set_pool.len() < 8 {
            self.normal_flow_set_pool.push(walk.nodes);
        }
    }

    #[track_caller]
    pub fn get_call_func_cache(
        &mut self,
        syntax_id: LuaSyntaxId,
        args_count: Option<usize>,
        call_expr_type: &LuaType,
    ) -> Option<CacheEntry<Arc<LuaFunctionType>>> {
        let key = (syntax_id, args_count);
        if let Some((_, entry)) = self
            .call_cache_local
            .get(&key)
            .and_then(|bucket| bucket.iter().find(|(ty, _)| ty == call_expr_type))
        {
            derivation::taint();
            return Some(entry.clone());
        }
        let lookup = self.lookup();
        let bucket = self.call_cache.get_mut(&key)?;
        let at = bucket.iter().position(|(ty, _, _)| ty == call_expr_type)?;
        match derivation::reuse(&bucket[at].2, lookup.gates, &self.keyed, lookup.realm) {
            Reuse::Held => Some(bucket[at].1.clone()),
            Reuse::Stale => {
                self.capture_call(&key);
                if let Some(bucket) = self.call_cache.get_mut(&key) {
                    bucket.swap_remove(at);
                }
                None
            }
            Reuse::Elsewhere => None,
        }
    }

    pub fn insert_call_func_cache(
        &mut self,
        syntax_id: LuaSyntaxId,
        args_count: Option<usize>,
        call_expr_type: LuaType,
        entry: CacheEntry<Arc<LuaFunctionType>>,
        provenance: Option<Provenance>,
    ) {
        let key = (syntax_id, args_count);
        let Some(provenance) = provenance else {
            let bucket = self
                .call_cache_local
                .entry(key)
                .or_insert_with(|| Vec::with_capacity(1));
            match bucket.iter_mut().find(|(ty, _)| *ty == call_expr_type) {
                Some(slot) => *slot = (call_expr_type, entry),
                None => bucket.push((call_expr_type, entry)),
            }
            return;
        };
        if let Some(bucket) = self.call_cache_local.get_mut(&key) {
            bucket.retain(|(ty, _)| *ty != call_expr_type);
        }
        self.capture_call(&key);
        // Almost every call site holds one entry: a bucket starts sized for it.
        let bucket = self
            .call_cache
            .entry(key)
            .or_insert_with(|| Vec::with_capacity(1));
        match bucket.iter_mut().find(|(ty, _, _)| *ty == call_expr_type) {
            Some(slot) => *slot = (call_expr_type, entry, provenance),
            None => bucket.push((call_expr_type, entry, provenance)),
        }
    }

    pub fn remove_call_func_cache(
        &mut self,
        syntax_id: LuaSyntaxId,
        args_count: Option<usize>,
        call_expr_type: &LuaType,
    ) {
        let key = (syntax_id, args_count);
        if let Some(bucket) = self.call_cache_local.get_mut(&key) {
            bucket.retain(|(ty, _)| ty != call_expr_type);
        }
        self.capture_call(&key);
        if let Some(bucket) = self.call_cache.get_mut(&key) {
            bucket.retain(|(ty, _, _)| ty != call_expr_type);
            if bucket.is_empty() {
                self.call_cache.remove(&key);
            }
        }
    }

    /// Swaps in the flow entries `var_ref_id` holds walked from `origin`,
    /// returning the ones it held before; see [`Self::unkey_flow_cache`].
    pub(crate) fn key_flow_cache(
        &mut self,
        var_ref_id: &VarRefId,
        origin: &LuaType,
    ) -> Option<FlowEntries> {
        let cache_key = VarRefCacheKey::from(var_ref_id);
        let keyed_key = (cache_key.clone(), origin.clone());
        self.capture_keyed_flow(&keyed_key);
        self.capture_flow(&cache_key);
        let keyed = self.keyed_flow_node_cache.remove(&keyed_key);
        match keyed {
            Some(keyed) => self.flow_node_cache.insert(cache_key, keyed),
            None => self.flow_node_cache.remove(&cache_key),
        }
    }

    /// Keeps the entries walked from `origin` and restores `previous`. The
    /// entries only this evaluation may use stay until it clears them, as
    /// unkeyed walks keep theirs.
    pub(crate) fn unkey_flow_cache(
        &mut self,
        var_ref_id: &VarRefId,
        origin: LuaType,
        previous: Option<FlowEntries>,
    ) {
        let cache_key = VarRefCacheKey::from(var_ref_id);
        self.capture_flow(&cache_key);
        let keyed_key = (cache_key.clone(), origin);
        self.capture_keyed_flow(&keyed_key);
        if let Some(keyed) = self.flow_node_cache.remove(&cache_key) {
            if keyed.has_local() {
                self.keyed_flow_local_keys.push(keyed_key.clone());
            }
            self.keyed_flow_node_cache.insert(keyed_key, keyed);
        }
        if let Some(previous) = previous {
            self.flow_node_cache.insert(cache_key, previous);
        }
    }

    /// Drops the keyed flow entries only this evaluation may use.
    fn clear_keyed_flow_locals(&mut self) {
        for key in self.keyed_flow_local_keys.drain(..) {
            if let Some(entries) = self.keyed_flow_node_cache.get_mut(&key) {
                entries.clear_local();
            }
        }
    }

    /// The origin walks of `cache_key` start from, when they are keyed by one:
    /// an index ref's member type or a `self` seed.
    pub(crate) fn keyed_origin(&self, cache_key: &VarRefCacheKey) -> Option<&LuaType> {
        if let Some((CacheEntry::Cache(origin), _)) =
            self.index_ref_origin_type_cache.get(cache_key)
        {
            return Some(origin);
        }
        self.self_base_seed
            .as_ref()
            .filter(|(seed_ref, _)| VarRefCacheKey::from(seed_ref) == *cache_key)
            .map(|(_, seed)| seed)
    }

    /// The context key flow walks of `cache_key` absorb reads of.
    pub(crate) fn flow_context_key(cache_key: &VarRefCacheKey) -> u64 {
        use std::hash::BuildHasher;
        rustc_hash::FxBuildHasher.hash_one(cache_key) | 1
    }

    /// The context key of whether an implicit `self` declared at `decl_id`
    /// is seeded.
    pub(crate) fn self_decl_context_key(decl_id: LuaDeclId) -> u64 {
        use std::hash::BuildHasher;
        rustc_hash::FxBuildHasher.hash_one((u8::MAX, decl_id)) | 1
    }

    pub fn take_flow_cache_for_var_ref(&mut self, var_ref_id: &VarRefId) -> Option<FlowEntries> {
        let cache_key = VarRefCacheKey::from(var_ref_id);
        self.capture_flow(&cache_key);
        self.flow_node_cache.remove(&cache_key)
    }

    pub fn restore_flow_cache_for_var_ref(
        &mut self,
        var_ref_id: &VarRefId,
        previous: Option<FlowEntries>,
    ) {
        let cache_key = VarRefCacheKey::from(var_ref_id);
        self.capture_flow(&cache_key);
        if let Some(previous) = previous {
            self.flow_node_cache.insert(cache_key, previous);
        } else {
            self.flow_node_cache.remove(&cache_key);
        }
    }

    #[track_caller]
    pub fn get_index_ref_origin_type_cache(
        &self,
        var_ref_id: &VarRefId,
    ) -> Option<&CacheEntry<LuaType>> {
        let cache_key = VarRefCacheKey::from(var_ref_id);
        let Some((entry, mark)) = self.index_ref_origin_type_cache.get(&cache_key) else {
            // No origin is itself an answer: a walk from inside a setter's
            // scope would have found one.
            derivation::consult_unkeyed(Self::flow_context_key(&cache_key));
            return None;
        };
        // The walks of this reference are keyed by its origin.
        derivation::consult_absorbed(Self::flow_context_key(&cache_key), *mark);
        Some(entry)
    }

    pub fn set_index_ref_origin_type_cache(
        &mut self,
        var_ref_id: &VarRefId,
        entry: CacheEntry<LuaType>,
    ) {
        let cache_key = VarRefCacheKey::from(var_ref_id);
        let key = Self::flow_context_key(&cache_key);
        if self
            .index_ref_origin_type_cache
            .insert(cache_key, (entry, derivation::scope_mark()))
            .is_none()
        {
            self.keyed.push(key);
        }
    }

    pub fn replace_index_ref_origin_type_cache(
        &mut self,
        var_ref_id: &VarRefId,
        entry: CacheEntry<LuaType>,
    ) -> Option<(CacheEntry<LuaType>, derivation::ScopeMark)> {
        let cache_key = VarRefCacheKey::from(var_ref_id);
        let key = Self::flow_context_key(&cache_key);
        let previous = self
            .index_ref_origin_type_cache
            .insert(cache_key, (entry, derivation::scope_mark()));
        if previous.is_none() {
            self.keyed.push(key);
        }
        previous
    }

    pub fn restore_index_ref_origin_type_cache(
        &mut self,
        var_ref_id: &VarRefId,
        previous: Option<(CacheEntry<LuaType>, derivation::ScopeMark)>,
    ) {
        let cache_key = VarRefCacheKey::from(var_ref_id);
        if let Some(previous) = previous {
            self.index_ref_origin_type_cache.insert(cache_key, previous);
        } else if self
            .index_ref_origin_type_cache
            .remove(&cache_key)
            .is_some()
        {
            self.unkey(std::iter::once(Self::flow_context_key(&cache_key)));
        }
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use glua_parser::{LuaSyntaxId, LuaSyntaxKind};
    use internment::ArcIntern;
    use rowan::{TextRange, TextSize};
    use smol_str::SmolStr;

    use super::{CacheEntry, FlowOrigin, LuaInferCache, VarRefCacheKey};
    use crate::{FileId, FlowId, GmodRealm, InferFailReason, LuaType};

    #[test]
    fn clear_discards_literal_narrowing_stop_markers() {
        let file_id = FileId { id: 7 };
        let syntax_id = LuaSyntaxId::new(
            LuaSyntaxKind::IndexExpr.into(),
            TextRange::new(TextSize::from(3), TextSize::from(9)),
        );
        let mut cache = LuaInferCache::new(file_id, Default::default());
        cache
            .field_literal_narrowing
            .insert(syntax_id, crate::db_index::derivation::ScopeMark::default());

        cache.clear();

        assert!(cache.field_literal_narrowing.is_empty());
    }

    #[test]
    fn flow_cache_batch_backfills_success_entries() {
        let file_id = FileId { id: 7 };
        let mut cache = LuaInferCache::new(file_id, Default::default());
        let cache_key = VarRefCacheKey::GlobalName(ArcIntern::new(SmolStr::new("value")));
        let query_realm = GmodRealm::Shared;

        cache.set_flow_cache_batch_with_origin_by_key(
            &cache_key,
            &[],
            FlowId(1),
            query_realm,
            FlowOrigin::Real,
            CacheEntry::Cache(Arc::new(LuaType::String)),
            None,
        );
        assert!(matches!(
            cache.get_flow_cache_with_origin_by_key(
                &cache_key,
                FlowId(1),
                query_realm,
                FlowOrigin::Real
            ),
            Some(CacheEntry::Cache(narrow_type)) if **narrow_type == LuaType::String
        ));

        cache.set_flow_cache_batch_with_origin_by_key(
            &cache_key,
            &[FlowId(2), FlowId(3)],
            FlowId(4),
            query_realm,
            FlowOrigin::Real,
            CacheEntry::Cache(Arc::new(LuaType::Number)),
            None,
        );
        for flow_id in [FlowId(2), FlowId(3), FlowId(4)] {
            assert!(matches!(
                cache.get_flow_cache_with_origin_by_key(
                    &cache_key,
                    flow_id,
                    query_realm,
                    FlowOrigin::Real
                ),
                Some(CacheEntry::Cache(narrow_type)) if **narrow_type == LuaType::Number
            ));
        }

        cache.set_flow_cache_batch_with_origin_by_key(
            &cache_key,
            &[FlowId(5), FlowId(6)],
            FlowId(5),
            query_realm,
            FlowOrigin::Real,
            CacheEntry::Cache(Arc::new(LuaType::Integer)),
            None,
        );
        for flow_id in [FlowId(5), FlowId(6)] {
            assert!(matches!(
                cache.get_flow_cache_with_origin_by_key(
                    &cache_key,
                    flow_id,
                    query_realm,
                    FlowOrigin::Real
                ),
                Some(CacheEntry::Cache(narrow_type)) if **narrow_type == LuaType::Integer
            ));
        }
    }

    #[test]
    fn flow_cache_batch_preserves_error_entries() {
        let file_id = FileId { id: 7 };
        let mut cache = LuaInferCache::new(file_id, Default::default());
        let cache_key = VarRefCacheKey::GlobalName(ArcIntern::new(SmolStr::new("value")));
        let query_realm = GmodRealm::Shared;

        cache.set_flow_cache_batch_with_origin_by_key(
            &cache_key,
            &[],
            FlowId(1),
            query_realm,
            FlowOrigin::Real,
            CacheEntry::error(InferFailReason::None),
            None,
        );
        assert!(matches!(
            cache.get_flow_cache_with_origin_by_key(
                &cache_key,
                FlowId(1),
                query_realm,
                FlowOrigin::Real
            ),
            Some(CacheEntry::Error(reason)) if **reason == InferFailReason::None
        ));

        cache.set_flow_cache_batch_with_origin_by_key(
            &cache_key,
            &[FlowId(2), FlowId(3)],
            FlowId(2),
            query_realm,
            FlowOrigin::Real,
            CacheEntry::error(InferFailReason::FieldNotFound),
            None,
        );
        for flow_id in [FlowId(2), FlowId(3)] {
            assert!(matches!(
                cache.get_flow_cache_with_origin_by_key(
                    &cache_key,
                    flow_id,
                    query_realm,
                    FlowOrigin::Real
                ),
                Some(CacheEntry::Error(reason)) if **reason == InferFailReason::FieldNotFound
            ));
        }
    }

    /// A flow entry is two words whichever answer it holds, so a flow walk's
    /// entries stay small.
    #[test]
    fn flow_cache_entries_stay_two_words() {
        assert_eq!(
            std::mem::size_of::<CacheEntry<Arc<LuaType>>>(),
            2 * std::mem::size_of::<usize>()
        );
    }
}
