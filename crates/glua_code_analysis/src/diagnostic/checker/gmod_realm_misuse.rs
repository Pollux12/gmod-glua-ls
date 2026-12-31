use rustc_hash::FxHashMap;
use rustc_hash::FxHashSet;
use std::collections::HashMap;
use std::rc::Rc;
use std::sync::Arc;
use std::time::{Duration, Instant};

use glua_parser::{
    LuaAstNode, LuaCallExpr, LuaExpr, LuaIndexExpr, LuaIndexKey, LuaSyntaxKind, PathTrait,
};
use rayon::prelude::*;
use rowan::{NodeOrToken, TextRange, TextSize};
use smol_str::SmolStr;

use crate::{
    DiagnosticCode, FileId, GmodRealm, GmodRealmFileMetadata, GmodStateMask, LuaDecl,
    LuaDeclarationTree, LuaInferCache, LuaMemberId, LuaMemberKey, LuaMemberOwner,
    LuaSemanticDeclId, LuaType, LuaTypeDeclId, SemanticDeclLevel, SemanticModel, WorkspaceId,
    semantic::{SemanticDeclGuard, decl_value_expr, infer_expr_semantic_decl, is_sub_type_of},
};

use super::{Checker, CurrentPart, DiagnosticContext, FileNodeBuckets, SharedRead, SharedVersion};

/// The realm each of one file's declarations, members and signatures
/// resolves to as a callee.
pub type FileCalleeRealms = FxHashMap<LuaSemanticDeclId, ResolvedRealm>;

/// The global access paths one file's declarations and members can be called
/// by, in source order. A missing realm means the alias target needs resolution.
pub type FileRealmAccessPaths = Vec<(SmolStr, Option<ResolvedRealm>)>;

/// Immutable, workspace-scoped callee realms, held per declaring file.
#[derive(Debug, Default)]
pub struct PrecomputedCalleeRealmMap {
    by_file: FxHashMap<FileId, (SharedVersion, Arc<FileCalleeRealms>)>,
}

impl PrecomputedCalleeRealmMap {
    /// The realms of `files`, of `version` where `held` does not have the same.
    pub(crate) fn from_files(
        files: impl IntoIterator<Item = (FileId, Arc<FileCalleeRealms>)>,
        held: Option<&Self>,
        version: SharedVersion,
    ) -> Self {
        let by_file = files.into_iter().map(|(file_id, realms)| {
            let kept = held
                .and_then(|held| held.by_file.get(&file_id))
                .filter(|(_, held)| Arc::ptr_eq(held, &realms));
            (file_id, kept.cloned().unwrap_or((version, realms)))
        });
        Self {
            by_file: by_file.collect(),
        }
    }

    pub(super) fn version_of(&self, file_id: FileId) -> Option<SharedVersion> {
        self.by_file.get(&file_id).map(|(version, _)| *version)
    }

    pub(crate) fn get(&self, semantic_decl: &LuaSemanticDeclId) -> Option<ResolvedRealm> {
        let (file_id, _) = semantic_decl_position(semantic_decl)?;
        self.by_file.get(&file_id)?.1.get(semantic_decl).copied()
    }
}

/// Whether they hold the same realms, whatever version of the shared data each
/// is from.
#[cfg(test)]
impl PartialEq for PrecomputedCalleeRealmMap {
    fn eq(&self, other: &Self) -> bool {
        self.by_file.len() == other.by_file.len()
            && self.by_file.iter().all(|(file_id, (_, realms))| {
                other
                    .by_file
                    .get(file_id)
                    .is_some_and(|(_, other)| realms == other)
            })
    }
}

/// How many of the contributions to an access path have each realm.
type RealmCounts = Vec<(Option<ResolvedRealm>, u32)>;

/// The realms each access path can resolve to, sharded by path so replacing
/// one file's contribution copies only the shards its paths fall in.
#[derive(Debug, Clone)]
pub struct PrecomputedRealmCallCandidates {
    shards: Vec<(SharedVersion, Arc<FxHashMap<SmolStr, RealmCounts>>)>,
}

const CANDIDATE_SHARDS: usize = 1024;

impl PrecomputedRealmCallCandidates {
    /// The candidates `parts` contribute between them.
    pub(crate) fn from_access_paths(
        parts: &[&FileRealmAccessPaths],
        version: SharedVersion,
    ) -> Self {
        let mut paths = parts
            .par_iter()
            .flat_map_iter(|part| part.iter())
            .map(|(path, realm)| (Self::shard_of(path), path, *realm))
            .collect::<Vec<_>>();
        paths.par_sort_unstable_by_key(|(shard, ..)| *shard);
        Self {
            shards: (0..CANDIDATE_SHARDS)
                .into_par_iter()
                .map(|shard| {
                    let start = paths.partition_point(|(at, ..)| *at < shard);
                    let mut held = FxHashMap::default();
                    for (_, path, realm) in
                        paths[start..].iter().take_while(|(at, ..)| *at == shard)
                    {
                        Self::count(&mut held, path, *realm, 1);
                    }
                    (version, Arc::new(held))
                })
                .collect(),
        }
    }

    pub(super) fn version_of(&self, shard: u16) -> Option<SharedVersion> {
        self.shards
            .get(usize::from(shard))
            .map(|(version, _)| *version)
    }

    fn shard_of(path: &str) -> usize {
        use std::hash::BuildHasher;
        (rustc_hash::FxBuildHasher.hash_one(path) >> 32) as usize % CANDIDATE_SHARDS
    }

    fn count(
        shard: &mut FxHashMap<SmolStr, RealmCounts>,
        path: &SmolStr,
        realm: Option<ResolvedRealm>,
        change: i32,
    ) {
        let counts = match shard.get_mut(path) {
            Some(counts) => counts,
            None => shard.entry(path.clone()).or_default(),
        };
        match counts.iter_mut().find(|(held, _)| *held == realm) {
            Some((_, count)) => *count = count.saturating_add_signed(change),
            None => counts.push((realm, u32::try_from(change).unwrap_or(0))),
        }
        counts.retain(|(_, count)| *count > 0);
        if counts.is_empty() {
            shard.remove(path);
        }
    }

    /// Takes the contribution `old` out and puts `new` in, giving what that
    /// changes `version`.
    pub(crate) fn replace(
        &mut self,
        old: &FileRealmAccessPaths,
        new: &FileRealmAccessPaths,
        version: SharedVersion,
    ) {
        let mut changes = FxHashMap::<&(SmolStr, Option<ResolvedRealm>), i32>::default();
        for path in new {
            *changes.entry(path).or_default() += 1;
        }
        for path in old {
            *changes.entry(path).or_default() -= 1;
        }
        for ((path, realm), change) in changes {
            if change != 0 {
                let (changed, shard) = &mut self.shards[Self::shard_of(path)];
                *changed = version;
                Self::count(Arc::make_mut(shard), path, *realm, change);
            }
        }
    }

    fn should_check_access_path(
        &self,
        call_realm: ResolvedRealm,
        access_path: &str,
    ) -> Option<bool> {
        self.shards[Self::shard_of(access_path)]
            .1
            .get(access_path)
            .map(|realms| {
                should_check_candidate_realms(call_realm, realms.iter().map(|(realm, _)| *realm))
            })
    }

    /// Each access path's realms, in an order that does not depend on how the
    /// candidates were built.
    #[cfg(test)]
    pub(crate) fn sorted(&self) -> std::collections::BTreeMap<&str, Vec<String>> {
        self.shards
            .iter()
            .flat_map(|(_, shard)| shard.iter())
            .map(|(path, counts)| {
                let mut counts = counts
                    .iter()
                    .map(|count| format!("{count:?}"))
                    .collect::<Vec<_>>();
                counts.sort_unstable();
                (path.as_str(), counts)
            })
            .collect()
    }
}

/// The access paths the annotated gamemode methods can be called by.
pub fn gm_method_access_paths(gm_method_realms: &GmMethodRealmMap) -> FileRealmAccessPaths {
    gm_method_realms
        .iter()
        .flat_map(|(method_name, realms)| {
            realms.iter().flat_map(move |realm| {
                ["GM", "GAMEMODE"].map(|table| {
                    (
                        smol_str::format_smolstr!("{table}.{method_name}"),
                        Some(*realm),
                    )
                })
            })
        })
        .collect()
}

fn should_check_candidate_realms(
    call_realm: ResolvedRealm,
    mut realms: impl ExactSizeIterator<Item = Option<ResolvedRealm>>,
) -> bool {
    realms.len() == 0
        || realms.any(|candidate| {
            let Some(callee) = candidate else {
                return true;
            };
            if call_realm.realm == GmodRealm::Unknown
                && call_realm.evidence == RealmEvidence::Unknown
            {
                matches!(callee.realm, GmodRealm::Client | GmodRealm::Server)
                    && supports_unknown_realm_diagnostic(callee.evidence)
            } else {
                is_known_evidence(callee.evidence) && is_cross_realm_misuse(call_realm, callee)
            }
        })
}

pub struct GmodRealmMisuseChecker;

impl Checker for GmodRealmMisuseChecker {
    const CODES: &[DiagnosticCode] = &[
        DiagnosticCode::GmodRealmMismatch,
        DiagnosticCode::GmodRealmMismatchHeuristic,
        DiagnosticCode::GmodUnknownRealm,
    ];
    const BY_PART: bool = true;

    fn check(context: &mut DiagnosticContext, semantic_model: &SemanticModel) {
        let file_id = semantic_model.get_file_id();
        let db = semantic_model.get_db();
        let infer_index = db.get_gmod_infer_index();
        let Some(file_realm_metadata) = infer_index.get_realm_file_metadata(&file_id) else {
            return;
        };
        if file_realm_metadata.branch_realm_ranges.is_empty()
            && resolve_file_realm(file_realm_metadata).is_universal_runtime_caller()
        {
            return;
        }

        let shared_data = context.shared_data(SharedRead::GmMethodRealms);
        let current_part = Rc::clone(&context.current_part);
        let workspace_id = context.workspace_id();
        let precomputed = shared_data
            .as_ref()
            .and_then(|s| s.gm_method_realms.get(&workspace_id).cloned());
        let fallback;
        let gm_method_realms: &GmMethodRealmMap = match &precomputed {
            Some(pre) => pre.as_ref(),
            None => {
                fallback = collect_annotated_gm_method_realms(context, semantic_model);
                &fallback
            }
        };

        let precomputed_callee_realms = shared_data
            .as_ref()
            .and_then(|s| s.callee_realms_by_workspace.get(&workspace_id))
            .map(|realms| CalleeRealms {
                realms,
                current_part: &current_part,
            });
        let realm_call_candidates = shared_data
            .as_ref()
            .and_then(|s| s.realm_call_candidates_by_workspace.get(&workspace_id))
            .map(Arc::as_ref);
        let decl_tree = db.get_decl_index().get_decl_tree(&file_id);
        let profile_enabled = log::log_enabled!(log::Level::Info);
        let mut profile = profile_enabled.then(GmodRealmMisuseProfile::default);

        let Some(buckets) = context.file_buckets() else {
            return;
        };
        let mut resolved = ResolvedRealms::default();
        let mut call_exprs = context.by_part(semantic_model, &buckets.call_exprs);
        while let Some(call_expr) = &call_exprs.next() {
            if context.is_cancelled() {
                return;
            }
            if call_exprs.entered_part() {
                resolved = ResolvedRealms::default();
            }
            if let Some(profile) = profile.as_mut() {
                profile.calls_scanned += 1;
            }
            let realm_start = profile_enabled.then(Instant::now);
            let call_realm =
                resolve_realm_at_position(file_realm_metadata, call_expr.get_range().start());
            if let (Some(profile), Some(realm_start)) = (profile.as_mut(), realm_start) {
                profile.call_realm_resolution_time += realm_start.elapsed();
            }
            if call_realm.is_universal_runtime_caller() {
                if let Some(profile) = profile.as_mut() {
                    profile.shared_call_skips += 1;
                }
                continue;
            }

            if let Some(profile) = profile.as_mut() {
                profile.calls_checked += 1;
            }
            if let Some(candidates) = realm_call_candidates
                && let Some(should_check) = should_check_static_realm_call(
                    call_expr,
                    call_realm,
                    candidates,
                    decl_tree,
                    &current_part,
                )
                && !should_check
            {
                if let Some(profile) = profile.as_mut() {
                    profile.static_candidate_skips += 1;
                }
                continue;
            }
            let resolve_start = profile_enabled.then(Instant::now);
            let mut callee_realms = resolve_callee_realms(
                context,
                semantic_model,
                call_expr,
                call_realm,
                &gm_method_realms,
                &mut resolved.decl_realms,
                &mut resolved.callee_realms,
                &mut resolved.member_candidates,
                &mut resolved.owner_key_member_candidates,
                &mut resolved.owner_expansions,
                &mut resolved.member_realms,
                precomputed_callee_realms,
                profile.as_mut(),
            );
            if let (Some(profile), Some(resolve_start)) = (profile.as_mut(), resolve_start) {
                profile.callee_resolution_time += resolve_start.elapsed();
            }
            if callee_realms.is_empty() {
                if let Some(profile) = profile.as_mut() {
                    profile.empty_callee_realms += 1;
                }
                continue;
            }

            let has_client = callee_realms.iter().any(|r| r.realm == GmodRealm::Client);
            let has_server = callee_realms.iter().any(|r| r.realm == GmodRealm::Server);
            if has_client && has_server {
                push_unique_realm(
                    &mut callee_realms,
                    ResolvedRealm::new(GmodRealm::Shared, RealmEvidence::InferredDependency),
                );
            }

            if let Some(callee_realm) = unknown_realm_candidate(call_realm, &callee_realms) {
                if is_presence_guarded_call(
                    semantic_model,
                    &buckets,
                    &mut resolved.guarded_names,
                    call_expr,
                ) {
                    continue;
                }
                let call_name = call_expr
                    .get_access_path()
                    .unwrap_or_else(|| "function".into());
                context.add_diagnostic(
                    DiagnosticCode::GmodUnknownRealm,
                    call_expr.get_range(),
                    mismatch_message(
                        DiagnosticCode::GmodUnknownRealm,
                        &call_name,
                        call_realm,
                        callee_realm,
                    ),
                    None,
                );
                if let Some(profile) = profile.as_mut() {
                    profile.diagnostics_emitted += 1;
                }
                continue;
            }

            let Some(callee_realm) =
                pick_best_mismatch_candidate_for_call(call_realm, &callee_realms)
            else {
                continue;
            };
            let compatible_candidate = callee_realms
                .iter()
                .copied()
                .filter(|callee| call_realm.is_compatible_with(*callee))
                .max_by_key(|realm| evidence_priority(realm.evidence));

            if compatible_candidate.is_some_and(|candidate| {
                // When the mismatch comes from an explicit `---@realm` annotation the
                // developer deliberately restricted the function.  Only suppress if the
                // compatible candidate has equally strong (or stronger) evidence.
                // For every other evidence kind (branch, filename, dependency) it means
                // the function simply *exists* in another realm – any concrete compatible
                // definition should suppress the diagnostic.
                if callee_realm.evidence == RealmEvidence::ExplicitAnnotation {
                    evidence_priority(candidate.evidence)
                        >= evidence_priority(callee_realm.evidence)
                } else {
                    candidate.evidence != RealmEvidence::Unknown
                }
            }) {
                continue;
            }

            let Some(code) =
                diagnostic_code_for_mismatch(call_realm.evidence, callee_realm.evidence)
            else {
                continue;
            };
            if is_presence_guarded_call(
                semantic_model,
                &buckets,
                &mut resolved.guarded_names,
                call_expr,
            ) {
                continue;
            }

            let call_name = call_expr
                .get_access_path()
                .unwrap_or_else(|| "function".into());
            context.add_diagnostic(
                code,
                call_expr.get_range(),
                mismatch_message(code, &call_name, call_realm, callee_realm),
                None,
            );
            if let Some(profile) = profile.as_mut() {
                profile.diagnostics_emitted += 1;
            }
        }

        if let Some(profile) = profile {
            profile.log(file_id);
        }
    }
}

/// Whether `call_expr` only runs where its callee is present; a name guard covers only a global callee.
fn is_presence_guarded_call(
    semantic_model: &SemanticModel,
    buckets: &FileNodeBuckets,
    guarded_names: &mut Option<FxHashSet<TextRange>>,
    call_expr: &LuaCallExpr,
) -> bool {
    match call_expr.get_prefix_expr() {
        Some(LuaExpr::IndexExpr(index_expr)) => {
            crate::compilation::analyzer::is_member_path_presence_guarded(
                semantic_model.get_db(),
                &mut semantic_model.get_cache().borrow_mut(),
                &index_expr,
            )
        }
        Some(LuaExpr::NameExpr(name_expr)) => {
            let is_global = name_expr.get_name_text().is_some_and(|name| {
                semantic_model
                    .get_db()
                    .get_decl_index()
                    .get_decl_tree(&semantic_model.get_file_id())
                    .and_then(|tree| tree.find_local_decl(&name, name_expr.get_position()))
                    .is_none()
            });
            is_global
                && guarded_names
                    .get_or_insert_with(|| {
                        super::undefined_global::calc_guarded_name_expr_ranges(
                            semantic_model,
                            buckets,
                        )
                    })
                    .contains(&name_expr.get_range())
        }
        _ => false,
    }
}

#[derive(Default)]
struct GmodRealmMisuseProfile {
    calls_scanned: usize,
    calls_checked: usize,
    shared_call_skips: usize,
    empty_callee_realms: usize,
    diagnostics_emitted: usize,
    gm_method_fast_hits: usize,
    static_candidate_skips: usize,
    decl_cache_hits: usize,
    decl_cache_misses: usize,
    precomputed_callee_hits: usize,
    member_realms_cache_hits: usize,
    member_candidate_cache_hits: usize,
    member_candidate_cache_misses: usize,
    member_candidate_time: Duration,
    call_realm_resolution_time: Duration,
    callee_resolution_time: Duration,
}

impl GmodRealmMisuseProfile {
    fn log(&self, file_id: FileId) {
        log::info!(
            "gmod realm misuse profile: file={:?} calls_scanned={} calls_checked={} shared_skips={} static_skips={} empty_callee={} diagnostics={} gm_fast_hits={} decl_cache_hits={} decl_cache_misses={} precomputed_hits={} member_realms_cache_hits={} member_cache_hits={} member_cache_misses={} member_time={:?} call_realm_time={:?} callee_time={:?}",
            file_id,
            self.calls_scanned,
            self.calls_checked,
            self.shared_call_skips,
            self.static_candidate_skips,
            self.empty_callee_realms,
            self.diagnostics_emitted,
            self.gm_method_fast_hits,
            self.decl_cache_hits,
            self.decl_cache_misses,
            self.precomputed_callee_hits,
            self.member_realms_cache_hits,
            self.member_candidate_cache_hits,
            self.member_candidate_cache_misses,
            self.member_candidate_time,
            self.call_realm_resolution_time,
            self.callee_resolution_time,
        );
    }
}

#[derive(Debug, Copy, Clone, PartialEq, Eq, Hash)]
pub(crate) enum RealmEvidence {
    ExplicitBranch,
    ExplicitAnnotation,
    InferredFilename,
    InferredDependency,
    InferredDefault,
    Unknown,
}

#[derive(Debug, Copy, Clone, PartialEq, Eq, Hash)]
pub struct ResolvedRealm {
    pub(crate) realm: GmodRealm,
    pub(crate) state_mask: GmodStateMask,
    pub(crate) evidence: RealmEvidence,
}

impl ResolvedRealm {
    fn new(realm: GmodRealm, evidence: RealmEvidence) -> Self {
        Self {
            realm,
            state_mask: realm.state_mask(),
            evidence,
        }
    }

    fn with_state_mask(
        realm: GmodRealm,
        state_mask: GmodStateMask,
        evidence: RealmEvidence,
    ) -> Self {
        Self {
            realm,
            state_mask,
            evidence,
        }
    }

    fn restricted_by(self, target: Self) -> Self {
        if self.state_mask.is_empty() {
            return target;
        }
        let overlap = self.state_mask.intersection(target.state_mask);
        if overlap.is_empty() {
            return self;
        }
        let evidence = if overlap != self.state_mask
            || (overlap == target.state_mask
                && evidence_priority(target.evidence) > evidence_priority(self.evidence))
        {
            target.evidence
        } else {
            self.evidence
        };
        Self::with_state_mask(overlap.to_realm(self.realm), overlap, evidence)
    }

    fn is_compatible_with(self, callee: Self) -> bool {
        self.state_mask.is_compatible_with(callee.state_mask)
    }

    fn is_strictly_incompatible_with(self, callee: Self) -> bool {
        self.state_mask
            .is_strictly_incompatible_with(callee.state_mask)
    }

    fn is_universal_runtime_caller(self) -> bool {
        let runtime_mask = self.state_mask.without_menu();
        runtime_mask.contains(GmodStateMask::SHARED)
    }
}

pub type GmMethodRealmMap = HashMap<String, Vec<ResolvedRealm>>;
type CalleeRealmCache = FxHashMap<LuaSemanticDeclId, Vec<ResolvedRealm>>;
type MemberCandidateCache = FxHashMap<(LuaType, LuaMemberKey, bool), Vec<LuaMemberId>>;
type OwnerKeyMemberCandidateCache = FxHashMap<(LuaMemberOwner, LuaMemberKey), Vec<LuaMemberId>>;
type OwnerExpansionCache = FxHashMap<(LuaType, bool), Vec<LuaMemberOwner>>;
/// Cache for the final resolved realm set for member calls, keyed by owner type, member key,
/// and whether the receiver is GMod's `BaseClass`. The latter expands inherited members.
type MemberRealmsCache = FxHashMap<(LuaType, LuaMemberKey, bool), Vec<ResolvedRealm>>;
/// Cache for per-decl resolved realm, avoiding repeated file metadata + annotation lookups.
/// `None` stored as `Option::None` sentinel (use `Option<Option<ResolvedRealm>>`).
type DeclRealmCache = FxHashMap<LuaSemanticDeclId, Option<ResolvedRealm>>;

/// The callee realms the workspace holds, each file's read by the part that
/// looks one up.
#[derive(Clone, Copy)]
struct CalleeRealms<'a> {
    realms: &'a PrecomputedCalleeRealmMap,
    current_part: &'a CurrentPart,
}

impl CalleeRealms<'_> {
    fn get(self, semantic_decl: &LuaSemanticDeclId) -> Option<ResolvedRealm> {
        let (file_id, _) = semantic_decl_position(semantic_decl)?;
        self.current_part
            .read_shared(SharedRead::CalleeRealms(file_id));
        self.realms.get(semantic_decl)
    }
}

/// What the calls of one part of a file resolved.
#[derive(Default)]
struct ResolvedRealms {
    callee_realms: CalleeRealmCache,
    member_candidates: MemberCandidateCache,
    owner_key_member_candidates: OwnerKeyMemberCandidateCache,
    owner_expansions: OwnerExpansionCache,
    member_realms: MemberRealmsCache,
    decl_realms: DeclRealmCache,
    guarded_names: Option<FxHashSet<TextRange>>,
}

fn should_check_static_realm_call(
    call_expr: &LuaCallExpr,
    call_realm: ResolvedRealm,
    candidates: &PrecomputedRealmCallCandidates,
    decl_tree: Option<&LuaDeclarationTree>,
    current_part: &CurrentPart,
) -> Option<bool> {
    let access_path = call_expr.get_access_path()?;
    let root_name = access_path_root_name(&access_path)?;
    if decl_tree
        .and_then(|tree| tree.find_local_decl(root_name, call_expr.get_position()))
        .is_some()
    {
        return None;
    }

    let shard = PrecomputedRealmCallCandidates::shard_of(&access_path) as u16;
    current_part.read_shared(SharedRead::PathRealms(shard));
    candidates.should_check_access_path(call_realm, &access_path)
}

fn access_path_root_name(access_path: &str) -> Option<&str> {
    let root_end = access_path
        .find('.')
        .or_else(|| access_path.find('['))
        .unwrap_or(access_path.len());
    (root_end > 0).then(|| &access_path[..root_end])
}

fn resolve_callee_realms(
    context: &DiagnosticContext,
    semantic_model: &SemanticModel,
    call_expr: &LuaCallExpr,
    call_realm: ResolvedRealm,
    gm_method_realms: &GmMethodRealmMap,
    decl_realm_cache: &mut DeclRealmCache,
    callee_realm_cache: &mut CalleeRealmCache,
    member_candidate_cache: &mut MemberCandidateCache,
    owner_key_member_candidate_cache: &mut OwnerKeyMemberCandidateCache,
    owner_expansion_cache: &mut OwnerExpansionCache,
    member_realms_cache: &mut MemberRealmsCache,
    precomputed_callee_realms: Option<CalleeRealms<'_>>,
    mut profile: Option<&mut GmodRealmMisuseProfile>,
) -> Vec<ResolvedRealm> {
    // Resolve declaration — needed both as cache key and for non-member resolution paths
    let Some(prefix_expr) = call_expr.get_prefix_expr() else {
        return Vec::new();
    };

    let is_bare_name_call = matches!(prefix_expr, LuaExpr::NameExpr(_));

    // Fast path: GM method annotations (O(1) hash lookup, no inference needed).
    // Only applies to member calls (index expressions like GM:Method or GAMEMODE.Method).
    if !is_bare_name_call {
        if let Some(index_expr) = LuaIndexExpr::cast(prefix_expr.syntax().clone()) {
            let gm_realms = resolve_annotated_gm_method_realms(&index_expr, gm_method_realms);
            if !gm_realms.is_empty() {
                if let Some(profile) = profile.as_mut() {
                    profile.gm_method_fast_hits += 1;
                }
                return gm_realms;
            }
        }
    }

    // Dynamic member calls (`tbl[expr]()` where `expr` is not a compile-time
    // constant) produce `LuaMemberKey::ExprType` keys. Those keys match *any*
    // other dynamic access whose key infers to the same type — e.g. an
    // unrelated `ent[k] = v` in a server file — never the member actually
    // being called, so realm evidence resolved through them is meaningless.
    if let Some(index_expr) = LuaIndexExpr::cast(prefix_expr.syntax().clone())
        && let Some(index_key) = index_expr.get_index_key()
        && LuaMemberKey::index_key_is_dynamic(
            semantic_model.get_db(),
            &mut semantic_model.get_cache().borrow_mut(),
            &index_key,
        )
    {
        return Vec::new();
    }

    // A table whose metatable can provide any field has no definitive callee for a member it
    // lacks in this realm: the call may be served by the metatable, whatever other realms declare.
    if let Some(index_expr) = LuaIndexExpr::cast(prefix_expr.syntax().clone())
        && let Some(owner_expr) = index_expr.get_prefix_expr()
        && let Ok(owner_type) = semantic_model.infer_expr(owner_expr)
        && super::check_field::has_unresolved_metatable_index(
            context,
            semantic_model,
            &owner_type,
            Some(call_expr.get_position()),
        )
    {
        return Vec::new();
    }

    let semantic_decl = semantic_model.find_decl(
        NodeOrToken::Node(prefix_expr.syntax().clone()),
        if is_bare_name_call {
            SemanticDeclLevel::TraceLocalAliases
        } else {
            SemanticDeclLevel::default()
        },
    );

    // Check file-local cache first for bare declarations. Member calls are
    // call-site-sensitive: different owner/key expressions can resolve to the
    // same semantic declaration after assignment collapsing, but still need
    // different realm candidate sets.
    if let Some(ref decl) = semantic_decl {
        if is_bare_name_call && let Some(cached) = callee_realm_cache.get(decl) {
            if let Some(profile) = profile.as_mut() {
                profile.decl_cache_hits += 1;
            }
            return cached.clone();
        }
        if let Some(profile) = profile.as_mut() {
            profile.decl_cache_misses += 1;
        }
    }

    let mut realms = Vec::new();
    if let Some(ref decl) = semantic_decl {
        if is_bare_name_call {
            realms = resolve_global_name_candidate_realms(context, semantic_model, decl);
            if context.is_cancelled() {
                return realms;
            }
        }
        if realms.is_empty()
            && let Some(precomputed) = precomputed_callee_realms.and_then(|map| map.get(decl))
        {
            if let Some(profile) = profile.as_mut() {
                profile.precomputed_callee_hits += 1;
            }
            realms.push(precomputed);
        }
    }

    // Member calls may resolve through a collapsed assignment in the precomputed
    // cache. Merge owner/key candidates only when the normally resolved callee
    // is missing or incompatible; a known compatible callee suppresses any
    // mismatch from alternate candidates later anyway.
    if !is_bare_name_call && !has_known_compatible_realm(call_realm, &realms) {
        if let Some(member_realms) = resolve_member_candidate_realms(
            context,
            semantic_model,
            call_expr,
            semantic_decl.as_ref(),
            decl_realm_cache,
            member_candidate_cache,
            owner_key_member_candidate_cache,
            owner_expansion_cache,
            member_realms_cache,
            precomputed_callee_realms,
            profile,
        ) && !member_realms.is_empty()
        {
            for realm in member_realms {
                push_unique_realm(&mut realms, realm);
            }
        }
    }

    // Final fallback: decl resolution for non-globals
    if realms.is_empty() && !is_bare_name_call {
        if let Some(ref decl) = semantic_decl {
            if let Some(realm) = resolve_decl_realm_cached(
                semantic_model,
                decl,
                decl_realm_cache,
                precomputed_callee_realms,
            ) {
                push_unique_realm(&mut realms, realm);
            }

            if let LuaSemanticDeclId::Member(member_id) = decl.clone()
                && let Some(origin_owner) = semantic_model.get_member_origin_owner(member_id)
            {
                if let Some(realm) = resolve_decl_realm_cached(
                    semantic_model,
                    &origin_owner,
                    decl_realm_cache,
                    precomputed_callee_realms,
                ) {
                    push_unique_realm(&mut realms, realm);
                }
            }
        }
    }

    if is_bare_name_call && let Some(decl) = semantic_decl {
        callee_realm_cache.insert(decl, realms.clone());
    }
    realms
}

fn has_known_compatible_realm(call_realm: ResolvedRealm, callee_realms: &[ResolvedRealm]) -> bool {
    callee_realms
        .iter()
        .any(|callee| call_realm.is_compatible_with(*callee) && is_known_evidence(callee.evidence))
}

fn needs_alias_target(decl: &LuaDecl, realm: ResolvedRealm) -> bool {
    realm.evidence != RealmEvidence::ExplicitAnnotation
        && decl.get_value_syntax_id().is_some_and(|id| {
            matches!(
                id.get_kind(),
                LuaSyntaxKind::NameExpr | LuaSyntaxKind::IndexExpr
            )
        })
}

fn alias_target(model: &SemanticModel, decl: &LuaDecl) -> Option<LuaSemanticDeclId> {
    let db = model.get_db();
    let value = decl_value_expr(db, decl.get_id())?;
    if decl.get_file_id() == model.get_file_id() {
        return model.find_decl(
            value.syntax().clone().into(),
            SemanticDeclLevel::TraceLocalAliases,
        );
    }
    let config = model.get_cache().borrow_mut().get_config().clone();
    let mut cache = LuaInferCache::new(decl.get_file_id(), config);
    infer_expr_semantic_decl(
        db,
        &mut cache,
        value,
        SemanticDeclGuard::default(),
        SemanticDeclLevel::TraceLocalAliases,
    )
}

fn resolve_global_name_candidate_realms(
    context: &DiagnosticContext,
    model: &SemanticModel,
    semantic_decl: &LuaSemanticDeclId,
) -> Vec<ResolvedRealm> {
    let db = model.get_db();
    let global_name = |id: &LuaSemanticDeclId| {
        let LuaSemanticDeclId::LuaDecl(id) = id else {
            return None;
        };
        let decl = db.get_decl_index().get_decl(id)?;
        decl.is_global().then(|| decl.get_name())
    };
    let Some(name) = global_name(semantic_decl) else {
        return Vec::new();
    };

    let modules = db.get_module_index();
    let mut realms = Vec::new();
    let mut pending = vec![(name, context.workspace_id(), None::<ResolvedRealm>)];
    let mut visited = FxHashSet::default();
    while let Some((name, workspace, restriction)) = pending.pop() {
        let Some(tiers) = db
            .get_global_index()
            .get_global_decl_id_priority_tiers(name, modules, workspace)
        else {
            continue;
        };
        for id in tiers.into_iter().flat_map(|(_, ids)| ids) {
            if context.is_cancelled() {
                return realms;
            }
            let Some(realm) = resolve_decl_realm(model, &LuaSemanticDeclId::LuaDecl(id)) else {
                continue;
            };
            let candidate = restriction.map_or(realm, |export| export.restricted_by(realm));
            if let Some(export) = db.get_decl_index().get_decl(&id)
                && needs_alias_target(export, realm)
                && let Some(target) = alias_target(model, export)
            {
                if let Some(name) = global_name(&target) {
                    let workspace = modules
                        .get_workspace_id(id.file_id)
                        .unwrap_or(WorkspaceId::MAIN);
                    if visited.insert((name, workspace, candidate)) {
                        pending.push((name, workspace, Some(candidate)));
                    }
                    continue;
                }
                if let Some(target_realm) = resolve_decl_realm(model, &target) {
                    push_unique_realm(&mut realms, candidate.restricted_by(target_realm));
                    continue;
                }
            }
            push_unique_realm(&mut realms, candidate);
        }
    }
    realms
}

fn resolve_member_candidate_realms(
    context: &DiagnosticContext,
    semantic_model: &SemanticModel,
    call_expr: &LuaCallExpr,
    semantic_decl: Option<&LuaSemanticDeclId>,
    decl_realm_cache: &mut DeclRealmCache,
    member_candidate_cache: &mut MemberCandidateCache,
    owner_key_member_candidate_cache: &mut OwnerKeyMemberCandidateCache,
    owner_expansion_cache: &mut OwnerExpansionCache,
    member_realms_cache: &mut MemberRealmsCache,
    precomputed_callee_realms: Option<CalleeRealms<'_>>,
    mut profile: Option<&mut GmodRealmMisuseProfile>,
) -> Option<Vec<ResolvedRealm>> {
    // GM method fast-path is handled by the caller (resolve_callee_realms).
    let prefix_expr = call_expr.get_prefix_expr()?;
    let index_expr = LuaIndexExpr::cast(prefix_expr.syntax().clone())?;

    // No type inference needed for the member key.
    let index_key = index_expr.get_index_key()?;
    let member_key = semantic_model.get_member_key(&index_key)?;
    let owner_expr = index_expr.get_prefix_expr()?;
    let include_inherited_members = is_gmod_baseclass_receiver(semantic_model, &owner_expr);

    // Infer the owner type — this is memoized by syntax ID in LuaInferCache, so
    // repeated calls on the same expression node are O(1) after the first.
    let Ok(owner_type) = semantic_model.infer_expr(owner_expr) else {
        return Some(Vec::new());
    };

    // Check member_realms_cache: many call expressions with the same owner type
    // (e.g. `Entity`) and member key share a single computed realm set.
    let cache_key = (
        owner_type.clone(),
        member_key.clone(),
        include_inherited_members,
    );
    if let Some(cached) = member_realms_cache.get(&cache_key) {
        if let Some(profile) = profile.as_mut() {
            profile.member_realms_cache_hits += 1;
        }
        return Some(cached.clone());
    }

    // For realm diagnostics we need ALL candidate declarations across
    // every workspace priority tier. The normal member-resolution path
    // `get_member_info_with_key` returns only realm-compatible members.
    let member_start = profile.is_some().then(Instant::now);
    let mut all_member_ids = collect_all_member_ids_for_type_key(
        semantic_model,
        &owner_type,
        &member_key,
        include_inherited_members,
        member_candidate_cache,
        owner_key_member_candidate_cache,
        owner_expansion_cache,
        #[allow(clippy::needless_option_as_deref)]
        profile.as_deref_mut(),
    );
    if let (Some(profile), Some(member_start)) = (profile.as_mut(), member_start) {
        profile.member_candidate_time += member_start.elapsed();
    }

    let db = semantic_model.get_db();
    let member_index = db.get_member_index();
    if let Some(LuaSemanticDeclId::Member(resolved_member_id)) = semantic_decl
        && let Some(resolved_member) = member_index.get_member(resolved_member_id)
        && resolved_member.get_key() == &member_key
        && let Some(resolved_owner) = member_index.get_current_owner(resolved_member_id)
    {
        let mut seen: FxHashSet<LuaMemberId> = all_member_ids.iter().copied().collect();
        push_cached_member_ids_for_owner_key(
            member_index,
            resolved_owner,
            &member_key,
            owner_key_member_candidate_cache,
            &mut all_member_ids,
            &mut seen,
        );
    }

    let mut realms = Vec::new();
    for member_id in all_member_ids {
        if context.is_cancelled() {
            return Some(realms);
        }
        let property_owner_id = LuaSemanticDeclId::Member(member_id);
        if let Some(realm) = resolve_decl_realm_cached(
            semantic_model,
            &property_owner_id,
            decl_realm_cache,
            precomputed_callee_realms,
        ) {
            push_unique_realm(&mut realms, realm);
        }
    }

    member_realms_cache.insert(cache_key, realms.clone());
    Some(realms)
}

fn is_gmod_baseclass_receiver(semantic_model: &SemanticModel, owner_expr: &LuaExpr) -> bool {
    if !semantic_model.get_db().get_emmyrc().gmod.enabled {
        return false;
    }

    let Some(index_expr) = LuaIndexExpr::cast(owner_expr.syntax().clone()) else {
        return false;
    };
    if !matches!(
        index_expr.get_index_key(),
        Some(LuaIndexKey::Name(name)) if name.get_name_text() == "BaseClass"
    ) {
        return false;
    }

    matches!(
        index_expr.get_prefix_expr(),
        Some(LuaExpr::NameExpr(name)) if name.get_name_text().as_deref() == Some("self")
    )
}

fn resolve_decl_realm(
    semantic_model: &SemanticModel,
    semantic_decl: &LuaSemanticDeclId,
) -> Option<ResolvedRealm> {
    let (decl_file_id, decl_offset) = semantic_decl_position(semantic_decl)?;
    let infer_index = semantic_model.get_db().get_gmod_infer_index();
    let metadata = infer_index.get_realm_file_metadata(&decl_file_id)?;
    if let Some(annotation_realm) =
        resolve_decl_annotation_realm_at_offset(semantic_model, &decl_file_id, decl_offset)
    {
        return Some(ResolvedRealm::new(
            annotation_realm,
            RealmEvidence::ExplicitAnnotation,
        ));
    }

    Some(resolve_realm_at_position(metadata, decl_offset))
}

/// Cached wrapper around `resolve_decl_realm`. The result (including `None`) is memoized
/// per `LuaSemanticDeclId` so that the same member/decl is never resolved twice in a file pass.
fn resolve_decl_realm_cached(
    semantic_model: &SemanticModel,
    semantic_decl: &LuaSemanticDeclId,
    decl_realm_cache: &mut DeclRealmCache,
    precomputed_callee_realms: Option<CalleeRealms<'_>>,
) -> Option<ResolvedRealm> {
    if let Some(cached) = decl_realm_cache.get(semantic_decl) {
        return *cached;
    }
    if let Some(resolved) = precomputed_callee_realms.and_then(|map| map.get(semantic_decl)) {
        decl_realm_cache.insert(semantic_decl.clone(), Some(resolved));
        return Some(resolved);
    }
    let result = resolve_decl_realm(semantic_model, semantic_decl);
    decl_realm_cache.insert(semantic_decl.clone(), result);
    result
}

fn resolve_decl_annotation_realm_at_offset(
    semantic_model: &SemanticModel,
    file_id: &FileId,
    offset: TextSize,
) -> Option<GmodRealm> {
    semantic_model
        .get_db()
        .get_gmod_infer_index()
        .get_member_annotation_realm_at_offset(file_id, offset)
}

fn resolve_decl_annotation_realm_at_offset_from_db(
    db: &crate::DbIndex,
    file_id: &FileId,
    offset: TextSize,
) -> Option<GmodRealm> {
    db.get_gmod_infer_index()
        .get_member_annotation_realm_at_offset(file_id, offset)
}

fn resolve_annotated_gm_method_realms(
    index_expr: &LuaIndexExpr,
    gm_method_realms: &GmMethodRealmMap,
) -> Vec<ResolvedRealm> {
    let Some(LuaExpr::NameExpr(prefix_name)) = index_expr.get_prefix_expr() else {
        return Vec::new();
    };
    let Some(prefix_text) = prefix_name.get_name_text() else {
        return Vec::new();
    };
    if !matches!(prefix_text.as_str(), "GM" | "GAMEMODE") {
        return Vec::new();
    }
    let Some(LuaIndexKey::Name(target_method_name)) = index_expr.get_index_key() else {
        return Vec::new();
    };
    let target_method_name = target_method_name.get_name_text().to_string();

    gm_method_realms
        .get(&target_method_name)
        .cloned()
        .unwrap_or_default()
}

/// Collect ALL member IDs for a given type and key, bypassing the
/// workspace-priority-tier and realm-compatibility filtering that
/// `get_member_info_with_key` applies.
fn collect_all_member_ids_for_type_key(
    semantic_model: &SemanticModel,
    owner_type: &LuaType,
    member_key: &LuaMemberKey,
    include_inherited_members: bool,
    member_candidate_cache: &mut MemberCandidateCache,
    owner_key_member_candidate_cache: &mut OwnerKeyMemberCandidateCache,
    owner_expansion_cache: &mut OwnerExpansionCache,
    mut profile: Option<&mut GmodRealmMisuseProfile>,
) -> Vec<LuaMemberId> {
    let cache_key = (
        owner_type.clone(),
        member_key.clone(),
        include_inherited_members,
    );
    if let Some(cached) = member_candidate_cache.get(&cache_key) {
        if let Some(profile) = profile.as_mut() {
            profile.member_candidate_cache_hits += 1;
        }
        return cached.clone();
    }
    if let Some(profile) = profile.as_mut() {
        profile.member_candidate_cache_misses += 1;
    }

    let db = semantic_model.get_db();
    let member_index = db.get_member_index();

    let owner_cache_key = (owner_type.clone(), include_inherited_members);
    let owners = if let Some(cached) = owner_expansion_cache.get(&owner_cache_key) {
        cached.clone()
    } else {
        let owners = owner_type_to_member_owners(owner_type, db, include_inherited_members);
        owner_expansion_cache.insert(owner_cache_key, owners.clone());
        owners
    };
    let mut result = Vec::new();
    let mut seen = rustc_hash::FxHashSet::default();

    for owner in &owners {
        push_cached_member_ids_for_owner_key(
            member_index,
            owner,
            member_key,
            owner_key_member_candidate_cache,
            &mut result,
            &mut seen,
        );
    }

    // Realm-aware semantic lookup deliberately excludes incompatible subtype
    // members. The diagnostic still needs those raw candidates when the
    // declared owner has no member of its own; otherwise an Entity-typed value
    // can hide a client-only Player method from a server-realm warning.
    if result.is_empty() && !include_inherited_members {
        for subtype_owner in subtype_member_owners_for_key(db, &owners, member_key) {
            push_cached_member_ids_for_owner_key(
                member_index,
                &subtype_owner,
                member_key,
                owner_key_member_candidate_cache,
                &mut result,
                &mut seen,
            );
        }
    }

    member_candidate_cache.insert(cache_key, result.clone());
    result
}

fn subtype_member_owners_for_key(
    db: &crate::DbIndex,
    owners: &[LuaMemberOwner],
    member_key: &LuaMemberKey,
) -> Vec<LuaMemberOwner> {
    let base_type_ids: Vec<_> = owners
        .iter()
        .filter_map(|owner| match owner {
            LuaMemberOwner::Type(type_id) => Some(type_id),
            _ => None,
        })
        .collect();
    if base_type_ids.is_empty() {
        return Vec::new();
    }

    // Bound the search by the requested key before checking inheritance. This
    // avoids repeatedly walking and sorting the complete subtype hierarchy for
    // every missing member name.
    let member_index = db.get_member_index();
    let mut subtype_ids = Vec::new();
    let mut seen = FxHashSet::default();
    for member in member_index.get_current_members_for_key(member_key) {
        let Some(owner) = member_index.get_current_owner(&member.get_id()) else {
            continue;
        };
        let candidate_type_id = match owner {
            LuaMemberOwner::Type(type_id) => type_id.clone(),
            LuaMemberOwner::GlobalPath(path) => LuaTypeDeclId::global(path.get_name()),
            _ => continue,
        };
        if !seen.insert(candidate_type_id.clone()) {
            continue;
        }
        if base_type_ids.iter().any(|base_type_id| {
            candidate_type_id == **base_type_id
                || is_sub_type_of(db, &candidate_type_id, base_type_id)
        }) {
            subtype_ids.push(candidate_type_id);
        }
    }

    subtype_ids.into_iter().map(LuaMemberOwner::Type).collect()
}

fn push_cached_member_ids_for_owner_key(
    member_index: &crate::LuaMemberIndex,
    owner: &LuaMemberOwner,
    member_key: &LuaMemberKey,
    owner_key_member_candidate_cache: &mut OwnerKeyMemberCandidateCache,
    result: &mut Vec<LuaMemberId>,
    seen: &mut FxHashSet<LuaMemberId>,
) -> bool {
    let cache_key = (owner.clone(), member_key.clone());
    if let Some(member_ids) = owner_key_member_candidate_cache.get(&cache_key) {
        if member_ids.is_empty() {
            return false;
        }

        for member_id in member_ids {
            if seen.insert(*member_id) {
                result.push(*member_id);
            }
        }
        return true;
    }

    let mut owner_key_member_ids = Vec::new();
    let found = push_member_ids_for_owner_key(
        member_index,
        owner,
        member_key,
        &mut owner_key_member_ids,
        &mut FxHashSet::default(),
    );
    owner_key_member_candidate_cache.insert(cache_key, owner_key_member_ids.clone());
    if !found {
        return false;
    }

    for member_id in owner_key_member_ids {
        if seen.insert(member_id) {
            result.push(member_id);
        }
    }
    true
}

fn push_member_ids_for_owner_key(
    member_index: &crate::LuaMemberIndex,
    owner: &LuaMemberOwner,
    member_key: &LuaMemberKey,
    result: &mut Vec<LuaMemberId>,
    seen: &mut FxHashSet<LuaMemberId>,
) -> bool {
    let indexed_members = member_index.get_members_for_owner_key(owner, member_key);
    if indexed_members.is_empty() {
        return false;
    }

    let may_have_collapsed_assignment_history = indexed_members.iter().any(|member| {
        member.get_feature().is_file_define()
            && member.get_syntax_id().get_kind() == glua_parser::LuaSyntaxKind::IndexExpr
    });

    for member in indexed_members {
        let member_id = member.get_id();
        if seen.insert(member_id) {
            result.push(member_id);
        }
    }

    if may_have_collapsed_assignment_history {
        for member in member_index.get_current_owner_members_for_key(owner, member_key) {
            let member_id = member.get_id();
            if seen.insert(member_id) {
                result.push(member_id);
            }
        }
    }

    true
}

/// Convert a `LuaType` into one or more `LuaMemberOwner` values to look up
/// members in the index. Mirrors the owner-resolution intent of
/// `find_members_guard` / `find_*_members` in `semantic::member` but returns
/// raw owners (and, for GMod `BaseClass`, superclass owners) without realm/workspace
/// filtering, alias/generic instantiation, or member-info construction.
/// Recursion is bounded by `visited` to guard against pathological
/// self-referential type graphs.
fn owner_type_to_member_owners(
    typ: &LuaType,
    db: &crate::DbIndex,
    include_inherited_members: bool,
) -> Vec<LuaMemberOwner> {
    let mut visited = FxHashSet::default();
    owner_type_to_member_owners_inner(typ, db, &mut visited, include_inherited_members)
}

fn owner_type_to_member_owners_inner(
    typ: &LuaType,
    db: &crate::DbIndex,
    visited: &mut FxHashSet<LuaType>,
    include_inherited_members: bool,
) -> Vec<LuaMemberOwner> {
    if !visited.insert(typ.clone()) {
        return Vec::new();
    }
    match typ {
        LuaType::TableConst(id) => vec![LuaMemberOwner::Element(id.clone())],
        LuaType::Ref(type_decl_id) | LuaType::Def(type_decl_id) => {
            expand_type_decl_member_owners(type_decl_id, db, visited, include_inherited_members)
        }
        LuaType::Generic(generic_type) => expand_type_decl_member_owners(
            &generic_type.get_base_type_id(),
            db,
            visited,
            include_inherited_members,
        ),
        LuaType::Instance(inst) => {
            let mut owners = Vec::new();
            owners.push(LuaMemberOwner::Element(inst.get_range().clone()));
            owners.extend(owner_type_to_member_owners_inner(
                inst.get_base(),
                db,
                visited,
                include_inherited_members,
            ));
            owners
        }
        LuaType::TableOf(inner) => {
            owner_type_to_member_owners_inner(inner, db, visited, include_inherited_members)
        }
        LuaType::Union(union_type) => {
            let mut owners = Vec::new();
            for sub in union_type.types() {
                owners.extend(owner_type_to_member_owners_inner(
                    sub,
                    db,
                    visited,
                    include_inherited_members,
                ));
            }
            owners
        }
        LuaType::MultiLineUnion(multi_union) => owner_type_to_member_owners_inner(
            &multi_union.to_union(),
            db,
            visited,
            include_inherited_members,
        ),
        LuaType::Intersection(intersection_type) => {
            let mut owners = Vec::new();
            for sub in intersection_type.get_types().iter() {
                owners.extend(owner_type_to_member_owners_inner(
                    sub,
                    db,
                    visited,
                    include_inherited_members,
                ));
            }
            owners
        }
        LuaType::ModuleRef(file_id) => {
            if let Some(module_info) = db.get_module_index().get_module(*file_id)
                && let Some(export_type) = &module_info.export_type
            {
                owner_type_to_member_owners_inner(
                    export_type,
                    db,
                    visited,
                    include_inherited_members,
                )
            } else {
                Vec::new()
            }
        }
        _ => Vec::new(),
    }
}

fn expand_type_decl_member_owners(
    type_decl_id: &crate::LuaTypeDeclId,
    db: &crate::DbIndex,
    visited: &mut FxHashSet<LuaType>,
    include_inherited_members: bool,
) -> Vec<LuaMemberOwner> {
    let mut owners = vec![LuaMemberOwner::Type(type_decl_id.clone())];
    if include_inherited_members
        && let Some(super_types) = db.get_type_index().get_super_types(type_decl_id)
    {
        for super_type in super_types {
            owners.extend(owner_type_to_member_owners_inner(
                &super_type,
                db,
                visited,
                include_inherited_members,
            ));
        }
    }
    owners
}

fn collect_annotated_gm_method_realms(
    context: &DiagnosticContext,
    semantic_model: &SemanticModel,
) -> GmMethodRealmMap {
    let mut gm_method_realms = GmMethodRealmMap::default();

    let db = semantic_model.get_db();
    let module_index = db.get_module_index();
    let current_workspace_id = module_index.get_workspace_id(semantic_model.get_file_id());
    for (file_id, method_realms) in db.get_gmod_infer_index().iter_gm_method_realm_annotations() {
        if context.is_cancelled() {
            return gm_method_realms;
        }
        let file_id = *file_id;
        if let Some(current_workspace_id) = current_workspace_id {
            let candidate_workspace_id = module_index
                .get_workspace_id(file_id)
                .unwrap_or(WorkspaceId::MAIN);
            if module_index
                .workspace_resolution_priority(current_workspace_id, candidate_workspace_id)
                .is_none()
            {
                continue;
            }
        }

        for (method_name, realm) in method_realms {
            let entry = gm_method_realms
                .entry(method_name.clone())
                .or_insert_with(Vec::new);
            push_unique_realm(
                entry,
                ResolvedRealm::new(*realm, RealmEvidence::ExplicitAnnotation),
            );
        }
    }

    gm_method_realms
}

fn push_unique_realm(realms: &mut Vec<ResolvedRealm>, realm: ResolvedRealm) {
    if realms.iter().any(|existing| existing == &realm) {
        return;
    }

    realms.push(realm);
}

#[cfg(test)]
fn pick_best_mismatch_candidate(realms: &[ResolvedRealm]) -> ResolvedRealm {
    *realms
        .iter()
        .max_by_key(|realm| mismatch_candidate_sort_key(realm))
        .unwrap_or(&ResolvedRealm::new(
            GmodRealm::Unknown,
            RealmEvidence::Unknown,
        ))
}

fn pick_best_mismatch_candidate_for_call(
    call_realm: ResolvedRealm,
    realms: &[ResolvedRealm],
) -> Option<ResolvedRealm> {
    realms
        .iter()
        .copied()
        .filter(|callee| is_cross_realm_misuse(call_realm, *callee))
        .max_by_key(mismatch_candidate_sort_key)
}

fn evidence_priority(evidence: RealmEvidence) -> u8 {
    match evidence {
        RealmEvidence::ExplicitBranch => 5,
        RealmEvidence::ExplicitAnnotation => 4,
        RealmEvidence::InferredFilename => 3,
        RealmEvidence::InferredDependency => 2,
        RealmEvidence::InferredDefault => 1,
        RealmEvidence::Unknown => 0,
    }
}

fn mismatch_candidate_sort_key(realm: &ResolvedRealm) -> (u8, u8, u8) {
    (
        evidence_priority(realm.evidence),
        realm_ordinal(realm.realm),
        evidence_ordinal(realm.evidence),
    )
}

fn realm_ordinal(realm: GmodRealm) -> u8 {
    match realm {
        GmodRealm::Client => 0,
        GmodRealm::Server => 1,
        GmodRealm::Shared => 2,
        GmodRealm::Menu => 3,
        GmodRealm::Unknown => 4,
    }
}

fn evidence_ordinal(evidence: RealmEvidence) -> u8 {
    match evidence {
        RealmEvidence::ExplicitBranch => 5,
        RealmEvidence::ExplicitAnnotation => 4,
        RealmEvidence::InferredFilename => 3,
        RealmEvidence::InferredDependency => 2,
        RealmEvidence::InferredDefault => 1,
        RealmEvidence::Unknown => 0,
    }
}

fn semantic_decl_position(semantic_decl: &LuaSemanticDeclId) -> Option<(FileId, TextSize)> {
    match semantic_decl {
        LuaSemanticDeclId::LuaDecl(decl_id) => Some((decl_id.file_id, decl_id.position)),
        LuaSemanticDeclId::Member(member_id) => Some((member_id.file_id, member_id.get_position())),
        LuaSemanticDeclId::Signature(signature_id) => {
            Some((signature_id.get_file_id(), signature_id.get_position()))
        }
        LuaSemanticDeclId::TypeDecl(_) => None,
    }
}

fn resolve_realm_at_position(metadata: &GmodRealmFileMetadata, offset: TextSize) -> ResolvedRealm {
    let file_realm = resolve_file_realm(metadata);
    if let Some(branch_realm) = metadata
        .branch_realm_ranges
        .iter()
        .find(|range| range.range.contains(offset))
        .map(|range| range.realm)
    {
        let branch_mask = branch_realm.state_mask();
        let state_mask = if file_realm.state_mask.is_empty() {
            branch_mask
        } else {
            branch_mask.intersection(file_realm.state_mask)
        };
        return ResolvedRealm::with_state_mask(
            branch_realm,
            state_mask,
            RealmEvidence::ExplicitBranch,
        );
    }

    file_realm
}

fn resolve_file_realm(metadata: &GmodRealmFileMetadata) -> ResolvedRealm {
    let realm = if metadata.inferred_realm != GmodRealm::Unknown {
        metadata.inferred_realm
    } else {
        metadata.annotation_realm.unwrap_or(GmodRealm::Unknown)
    };
    let state_mask = if let Some(annotation_realm) = metadata.annotation_realm {
        annotation_realm.state_mask()
    } else if !metadata.load_state_mask.is_empty() {
        metadata.load_state_mask
    } else if metadata.inferred_realm != GmodRealm::Unknown {
        metadata.inferred_realm.state_mask()
    } else {
        GmodStateMask::empty()
    };

    ResolvedRealm::with_state_mask(realm, state_mask, file_realm_evidence(metadata))
}

fn file_realm_evidence(metadata: &GmodRealmFileMetadata) -> RealmEvidence {
    if metadata.annotation_realm.is_some() {
        return RealmEvidence::ExplicitAnnotation;
    }

    if metadata
        .load_status
        .is_some_and(|status| status != crate::GmodLoadStatus::NoKnownLoadPath)
        && metadata.load_realm.is_some()
    {
        return RealmEvidence::InferredDependency;
    }

    if metadata.filename_hint.is_some() {
        return RealmEvidence::InferredFilename;
    }

    if !metadata.dependency_hints.is_empty() {
        return RealmEvidence::InferredDependency;
    }

    if metadata.inferred_realm != GmodRealm::Unknown {
        return RealmEvidence::InferredDefault;
    }

    RealmEvidence::Unknown
}

fn diagnostic_code_for_mismatch(
    call_evidence: RealmEvidence,
    callee_evidence: RealmEvidence,
) -> Option<DiagnosticCode> {
    if is_strict_evidence(call_evidence) && is_strict_evidence(callee_evidence) {
        return Some(DiagnosticCode::GmodRealmMismatch);
    }

    if is_known_evidence(call_evidence) && is_known_evidence(callee_evidence) {
        return Some(DiagnosticCode::GmodRealmMismatchHeuristic);
    }

    None
}

fn unknown_realm_candidate(
    call_realm: ResolvedRealm,
    callee_realms: &[ResolvedRealm],
) -> Option<ResolvedRealm> {
    if call_realm.realm != GmodRealm::Unknown || call_realm.evidence != RealmEvidence::Unknown {
        return None;
    }

    callee_realms
        .iter()
        .copied()
        .filter(|callee| matches!(callee.realm, GmodRealm::Client | GmodRealm::Server))
        .filter(|callee| supports_unknown_realm_diagnostic(callee.evidence))
        .max_by_key(mismatch_candidate_sort_key)
}

fn supports_unknown_realm_diagnostic(evidence: RealmEvidence) -> bool {
    matches!(
        evidence,
        RealmEvidence::ExplicitBranch
            | RealmEvidence::ExplicitAnnotation
            | RealmEvidence::InferredFilename
    )
}

fn is_known_evidence(evidence: RealmEvidence) -> bool {
    evidence != RealmEvidence::Unknown
}

fn is_strict_evidence(evidence: RealmEvidence) -> bool {
    matches!(
        evidence,
        RealmEvidence::ExplicitBranch | RealmEvidence::ExplicitAnnotation
    )
}

fn is_cross_realm_misuse(call_realm: ResolvedRealm, callee_realm: ResolvedRealm) -> bool {
    call_realm.is_strictly_incompatible_with(callee_realm)
}

fn mismatch_message(
    code: DiagnosticCode,
    call_name: &str,
    call: ResolvedRealm,
    callee: ResolvedRealm,
) -> String {
    let call_realm = realm_label(call.realm);
    let callee_realm = realm_label(callee.realm);

    match code {
        DiagnosticCode::GmodRealmMismatch => format!(
            "Realm mismatch: calling `{name}` in {call_realm} realm but declaration is {decl_realm}.",
            name = call_name,
            call_realm = call_realm,
            decl_realm = callee_realm,
        )
        .to_string(),
        DiagnosticCode::GmodRealmMismatchHeuristic => format!(
            "Possible realm mismatch: `{name}` is called in {call_realm} realm ({call_source}) but declaration is {decl_realm} ({decl_source}).",
            name = call_name,
            call_realm = call_realm,
            call_source = evidence_label(call.evidence),
            decl_realm = callee_realm,
            decl_source = evidence_label(callee.evidence),
        )
        .to_string(),
        DiagnosticCode::GmodUnknownRealm => format!(
            "Unable to resolve call realm for `{name}`; declaration appears to be {decl_realm}.",
            name = call_name,
            decl_realm = callee_realm,
        )
        .to_string(),
        _ => format!("Realm mismatch for `{name}`.", name = call_name).to_string(),
    }
}

fn evidence_label(evidence: RealmEvidence) -> &'static str {
    match evidence {
        RealmEvidence::ExplicitBranch => "from a CLIENT/SERVER branch",
        RealmEvidence::ExplicitAnnotation => "from a @realm annotation",
        RealmEvidence::InferredFilename => "inferred from the file path",
        RealmEvidence::InferredDependency => "inferred from how the file is loaded",
        RealmEvidence::InferredDefault => "the default realm",
        RealmEvidence::Unknown => "unknown",
    }
}

fn realm_label(realm: GmodRealm) -> &'static str {
    match realm {
        GmodRealm::Client => "client",
        GmodRealm::Server => "server",
        GmodRealm::Shared => "shared",
        GmodRealm::Menu => "menu",
        GmodRealm::Unknown => "unknown",
    }
}

fn resolve_precomputed_decl_realm(
    db: &crate::DbIndex,
    semantic_decl: &LuaSemanticDeclId,
) -> Option<ResolvedRealm> {
    let (decl_file_id, decl_offset) = semantic_decl_position(semantic_decl)?;
    let metadata = db
        .get_gmod_infer_index()
        .get_realm_file_metadata(&decl_file_id)?;
    if let Some(annotation_realm) =
        resolve_decl_annotation_realm_at_offset_from_db(db, &decl_file_id, decl_offset)
    {
        return Some(ResolvedRealm::new(
            annotation_realm,
            RealmEvidence::ExplicitAnnotation,
        ));
    }

    Some(resolve_realm_at_position(metadata, decl_offset))
}

/// What one file's declarations, members and signatures resolve to as
/// callees, and the global access paths its declarations and members can be
/// called by. Reads only the file's own facts.
pub fn resolve_file_callee_realms(
    db: &crate::DbIndex,
    file_id: FileId,
) -> (FileCalleeRealms, FileRealmAccessPaths) {
    let decl_tree = db.get_decl_index().get_decl_tree(&file_id);
    let mut members = db.get_member_index().get_file_members(file_id);
    let signature_ids = db
        .get_signature_index()
        .get_file_signature_ids(file_id)
        .map(IntoIterator::into_iter);
    let decl_count = decl_tree.map_or(0, |tree| tree.get_decls().len());
    let sig_count = signature_ids.as_ref().map_or(0, |ids| ids.size_hint().0);
    let mut callee_realms = FileCalleeRealms::with_capacity_and_hasher(
        decl_count + members.len() + sig_count,
        Default::default(),
    );
    let mut access_paths = FileRealmAccessPaths::new();
    if let Some(decl_tree) = decl_tree {
        let mut decls: Vec<_> = decl_tree.get_decls().values().collect();
        decls.sort_unstable_by_key(|decl| decl.get_id().position);
        for decl in decls {
            let semantic_decl = LuaSemanticDeclId::LuaDecl(decl.get_id());
            if let Some(realm) = resolve_precomputed_decl_realm(db, &semantic_decl) {
                if decl.is_global() {
                    access_paths.push((
                        SmolStr::new(decl.get_name()),
                        (!needs_alias_target(decl, realm)).then_some(realm),
                    ));
                }
                callee_realms.insert(semantic_decl, realm);
            }
        }
    }

    members.sort_unstable_by_key(|member| member.get_id().get_position());
    for member in members {
        let semantic_decl = LuaSemanticDeclId::Member(member.get_id());
        if let Some(realm) = resolve_precomputed_decl_realm(db, &semantic_decl) {
            if let Some(global_id) = member.get_key().get_name().and(member.get_global_id()) {
                access_paths.push((SmolStr::new(global_id.get_name()), Some(realm)));
            }
            callee_realms.insert(semantic_decl, realm);
        }
    }

    if let Some(signature_ids) = signature_ids {
        for signature_id in signature_ids {
            let semantic_decl = LuaSemanticDeclId::Signature(*signature_id);
            if let Some(realm) = resolve_precomputed_decl_realm(db, &semantic_decl) {
                callee_realms.insert(semantic_decl, realm);
            }
        }
    }

    (callee_realms, access_paths)
}

/// Every file's GM method realm annotations, in the index's order.
pub fn gm_method_realm_annotations(db: &crate::DbIndex) -> Vec<(FileId, &[(String, GmodRealm)])> {
    db.get_gmod_infer_index()
        .iter_gm_method_realm_annotations()
        .map(|(file_id, method_realms)| (*file_id, method_realms.as_slice()))
        .collect()
}

/// The GM method realm annotations of the files `includes` admits, folded in
/// the annotations' order.
pub fn fold_gm_method_realms(
    annotations: &[(FileId, &[(String, GmodRealm)])],
    includes: impl Fn(FileId) -> bool,
) -> GmMethodRealmMap {
    let mut gm_method_realms = GmMethodRealmMap::default();
    for (file_id, method_realms) in annotations {
        if !includes(*file_id) {
            continue;
        }
        for (method_name, realm) in *method_realms {
            let entry = gm_method_realms
                .entry(method_name.clone())
                .or_insert_with(Vec::new);
            push_unique_realm(
                entry,
                ResolvedRealm::new(*realm, RealmEvidence::ExplicitAnnotation),
            );
        }
    }
    gm_method_realms
}

#[cfg(test)]
mod tests {
    use googletest::prelude::*;
    use smol_str::SmolStr;

    use super::{
        PrecomputedRealmCallCandidates, RealmEvidence, ResolvedRealm, SharedVersion,
        pick_best_mismatch_candidate, unknown_realm_candidate,
    };
    use crate::GmodRealm;

    #[gtest]
    fn pick_best_mismatch_candidate_uses_realm_tiebreaker_for_equal_evidence() {
        let candidates = vec![
            ResolvedRealm::new(GmodRealm::Client, RealmEvidence::ExplicitAnnotation),
            ResolvedRealm::new(GmodRealm::Server, RealmEvidence::ExplicitAnnotation),
        ];

        assert_that!(
            pick_best_mismatch_candidate(&candidates),
            eq(ResolvedRealm::new(
                GmodRealm::Server,
                RealmEvidence::ExplicitAnnotation
            ))
        );
    }

    #[gtest]
    fn pick_best_mismatch_candidate_keeps_evidence_priority_dominant() {
        let candidates = vec![
            ResolvedRealm::new(GmodRealm::Client, RealmEvidence::ExplicitBranch),
            ResolvedRealm::new(GmodRealm::Server, RealmEvidence::ExplicitAnnotation),
        ];

        assert_that!(
            pick_best_mismatch_candidate(&candidates),
            eq(ResolvedRealm::new(
                GmodRealm::Client,
                RealmEvidence::ExplicitBranch
            ))
        );
    }

    #[gtest]
    fn unknown_realm_candidate_uses_realm_tiebreaker_for_equal_evidence() {
        let call_realm = ResolvedRealm::new(GmodRealm::Unknown, RealmEvidence::Unknown);
        let callee_realms = vec![
            ResolvedRealm::new(GmodRealm::Client, RealmEvidence::ExplicitAnnotation),
            ResolvedRealm::new(GmodRealm::Server, RealmEvidence::ExplicitAnnotation),
        ];

        assert_that!(
            unknown_realm_candidate(call_realm, &callee_realms),
            some(eq(ResolvedRealm::new(
                GmodRealm::Server,
                RealmEvidence::ExplicitAnnotation
            )))
        );
    }

    #[gtest]
    fn precomputed_realm_call_candidates_skip_only_known_compatible_access_paths() {
        let paths = vec![
            (
                SmolStr::new("SharedOnly"),
                Some(ResolvedRealm::new(
                    GmodRealm::Shared,
                    RealmEvidence::InferredDependency,
                )),
            ),
            (
                SmolStr::new("ClientOnly"),
                Some(ResolvedRealm::new(
                    GmodRealm::Client,
                    RealmEvidence::InferredFilename,
                )),
            ),
        ];
        let candidates =
            PrecomputedRealmCallCandidates::from_access_paths(&[&paths], SharedVersion::next());
        let server_call = ResolvedRealm::new(GmodRealm::Server, RealmEvidence::InferredFilename);

        assert_that!(
            candidates.should_check_access_path(server_call, "SharedOnly"),
            some(eq(false))
        );
        assert_that!(
            candidates.should_check_access_path(server_call, "ClientOnly"),
            some(eq(true))
        );
        assert_that!(
            candidates.should_check_access_path(server_call, "Missing"),
            none()
        );
    }
}
