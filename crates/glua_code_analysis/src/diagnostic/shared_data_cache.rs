use std::collections::{HashMap, HashSet};
use std::sync::{Arc, Mutex};

use internment::ArcIntern;
use log::debug;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

use super::checker::{
    FileCalleeRealms, FileRealmAccessPaths, GmMethodRealmMap, OwnFieldRequirements,
    PrecomputedCalleeRealmMap, PrecomputedMissingRequiredFields, PrecomputedRealmCallCandidates,
    SharedDiagnosticData, SharedVersion, SortedSendFlowCache, WholeVersions, fold_gm_method_realms,
    fold_required_fields, gm_method_access_paths, gm_method_realm_annotations,
    own_field_requirements, own_fields_owner, precompute_property_name_candidates,
    precompute_sorted_send_flows, resolve_file_callee_realms,
};
use crate::compilation::IndexDeltaSlice;
use crate::db_index::derivation::{
    self, DerivationId, DerivationKind, FactKey, Fingerprint, HashedKey,
};
use crate::par;
use crate::{DbIndex, FileId, LuaCompilation, LuaType, LuaTypeDeclId, WorkspaceId};

/// A value derived from the index with the fingerprint of every fact it read:
/// it holds while each of those fingerprints does, which is when computing it
/// again would read the same facts and give the same value. Units read mostly
/// the same facts, so each read is held once for all of them.
struct Recorded<T> {
    value: T,
    reads: Box<[ArcIntern<(HashedKey, Fingerprint)>]>,
}

/// Whether units keep the reads they were computed with, which only a cache
/// refreshed again has a use for.
#[derive(Clone, Copy, PartialEq, Eq)]
enum KeepReads {
    Yes,
    No,
}

/// The derivation a unit records its reads as. Units compute on pool threads
/// that may hold another recording, which [`derivation::detached`] sets aside.
fn unit_id() -> DerivationId {
    DerivationId::workspace(DerivationKind::Diagnostics)
}

impl<T> Recorded<T> {
    /// Computes `f`, recording its reads apart from whatever this thread
    /// records, with the fingerprints they read now.
    fn compute(db: &DbIndex, keep: KeepReads, f: impl FnOnce() -> T) -> Self {
        let (value, keys) = derivation::detached(unit_id(), f);
        if keep == KeepReads::No {
            let reads = Box::default();
            return Self { value, reads };
        }
        let keys = keys
            .into_iter()
            .map(read_out_of_base)
            .collect::<FxHashSet<_>>();
        let reads = keys
            .into_iter()
            .map(|key| {
                let seen = db.fact_fingerprint(&key);
                ArcIntern::new((key, seen))
            })
            .collect();
        Self { value, reads }
    }

    /// Whether every fact read still has the fingerprint it was read with.
    fn holds(&self, db: &DbIndex) -> bool {
        let check = || {
            let graph = db.reader_graph();
            self.reads.iter().all(|read| {
                let (key, seen) = &**read;
                graph.current_fingerprint(key, |key| db.fact_fingerprint(key)) == *seen
            })
        };
        if derivation::recording() {
            derivation::detached(unit_id(), check).0
        } else {
            check()
        }
    }
}

/// `key`, or the key it is read out of when that key's fingerprint covers
/// everything a read of `key` observes: one key per file or member instead of
/// one per position read.
fn read_out_of_base(key: HashedKey) -> HashedKey {
    let base = match key.key() {
        FactKey::GmodRealmAt(file_id, _) => FactKey::GmodRealm(*file_id),
        FactKey::MemberMarks(member_id) => FactKey::Member(*member_id),
        _ => return key,
    };
    HashedKey::new(base)
}

/// What a unit is kept under.
trait UnitKey: Clone + Eq + std::hash::Hash + Send + Sync {
    /// The unit computed from `file_id` itself, which every read of a fact
    /// that file owns can be attributed to without listing it.
    fn of_file(file_id: FileId) -> Option<Self>;
}

impl UnitKey for FileId {
    fn of_file(file_id: FileId) -> Option<Self> {
        Some(file_id)
    }
}

impl UnitKey for LuaTypeDeclId {
    fn of_file(_: FileId) -> Option<Self> {
        None
    }
}

/// The key of a value the workspace holds one of.
#[derive(Clone, PartialEq, Eq, Hash)]
struct Whole;

impl UnitKey for Whole {
    fn of_file(_: FileId) -> Option<Self> {
        None
    }
}

/// What a read of a fact is found by when an index delta names what moved.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum ReadTag {
    /// The hash of the fact's [`FactKey::moves_with`].
    Fact(u64),
    /// The file the fact is filed under or placed in.
    File(FileId),
}

/// The slots of the units that read each fact: a superset, as a unit computed
/// again keeps the entries of the reads it had before.
struct ReadIndex {
    built: Vec<(ReadTag, u32)>,
    added: FxHashMap<ReadTag, Vec<u32>>,
    added_len: usize,
}

impl ReadIndex {
    fn build<K: UnitKey, T: Sync>(units: &[Option<(K, Recorded<T>)>]) -> Self {
        let tags = par::map_indices(units.len(), 1, |slot| {
            let mut tags = Vec::new();
            if let Some((key, unit)) = &units[slot] {
                tags.extend(
                    read_tags(key, unit)
                        .into_iter()
                        .map(|tag| (tag, slot as u32)),
                );
            }
            tags
        });
        let mut built = tags.concat();
        built.par_sort_unstable();
        Self {
            built,
            added: FxHashMap::default(),
            added_len: 0,
        }
    }

    fn add(&mut self, tag: ReadTag, slot: u32) {
        self.added.entry(tag).or_default().push(slot);
        self.added_len += 1;
    }

    fn outgrown(&self) -> bool {
        self.added_len > self.built.len()
    }

    fn slots(&self, tag: ReadTag) -> impl Iterator<Item = u32> + '_ {
        let start = self.built.partition_point(|(held, _)| *held < tag);
        self.built[start..]
            .iter()
            .take_while(move |(held, _)| *held == tag)
            .map(|(_, slot)| *slot)
            .chain(self.added.get(&tag).into_iter().flatten().copied())
    }
}

/// The tags `unit`'s reads are found by, leaving out facts of `key`'s own
/// file.
fn read_tags<K: UnitKey, T>(key: &K, unit: &Recorded<T>) -> FxHashSet<ReadTag> {
    let is_own = |file_id: FileId| K::of_file(file_id).as_ref() == Some(key);
    let mut tags = FxHashSet::default();
    for read in &unit.reads {
        let (read, _) = &**read;
        let root = HashedKey::new(read.key().moves_with());
        if !root.owning_file().is_some_and(is_own) {
            tags.insert(ReadTag::Fact(root.hash()));
        }
        tags.extend(
            [read.owning_file(), read.positional_file()]
                .into_iter()
                .flatten()
                .filter(|file_id| !is_own(*file_id))
                .map(ReadTag::File),
        );
    }
    tags
}

/// Values computed per key, each with the facts it read, and the index from
/// facts to the units that read them. A delta checks only the units that read
/// something it names.
struct Units<K, T> {
    slots: FxHashMap<K, u32>,
    units: Vec<Option<(K, Recorded<T>)>>,
    free: Vec<u32>,
    /// Built by the first refresh that has a delta to look up.
    index: Option<ReadIndex>,
}

impl<K, T> Default for Units<K, T> {
    fn default() -> Self {
        Self {
            slots: FxHashMap::default(),
            units: Vec::new(),
            free: Vec::new(),
            index: None,
        }
    }
}

impl<K: UnitKey, T: Send + Sync> Units<K, T> {
    fn get(&self, key: &K) -> Option<&T> {
        let slot = *self.slots.get(key)?;
        self.units[slot as usize]
            .as_ref()
            .map(|(_, unit)| &unit.value)
    }

    fn iter(&self) -> impl Iterator<Item = (&K, &T)> {
        self.units
            .iter()
            .flatten()
            .map(|(key, unit)| (key, &unit.value))
    }

    /// Holds exactly `wanted`'s units, each as `compute` gives it now.
    /// Returns the keys computed again and whether any unit was dropped.
    fn refresh(
        &mut self,
        db: &DbIndex,
        wanted: &FxHashSet<K>,
        delta: Option<IndexDeltaSlice<'_>>,
        compute: impl Fn(&K, Option<&T>) -> Recorded<T> + Sync,
    ) -> Refreshed<K> {
        let missing = wanted
            .iter()
            .filter(|key| !self.slots.contains_key(*key))
            .cloned()
            .collect::<Vec<_>>();
        let dropped = self.slots.len() + missing.len() != wanted.len();
        if dropped {
            let Self {
                slots, units, free, ..
            } = self;
            slots.retain(|key, slot| {
                let keep = wanted.contains(key);
                if !keep {
                    units[*slot as usize] = None;
                    free.push(*slot);
                }
                keep
            });
        }
        let units = &self.units;
        let recompute = |slot: u32| {
            let (key, unit) = units[slot as usize].as_ref()?;
            (!unit.holds(db)).then(|| (slot, compute(key, Some(&unit.value))))
        };
        let recomputed = match delta {
            Some(delta) => {
                let index = self.index.get_or_insert_with(|| ReadIndex::build(units));
                par::map_ref(&candidates(&self.slots, index, delta), 1, |slot| {
                    recompute(*slot)
                })
            }
            None => par::map_indices(units.len(), 1, |slot| recompute(slot as u32)),
        };
        let recomputed = recomputed.into_iter().flatten().collect::<Vec<_>>();
        let computed = par::map(missing, |key| {
            let unit = compute(&key, None);
            (key, unit)
        });
        let mut keys = Vec::with_capacity(recomputed.len() + computed.len());
        for (slot, unit) in recomputed {
            let Some((key, held)) = &mut self.units[slot as usize] else {
                continue;
            };
            if let Some(index) = &mut self.index {
                let held = read_tags(key, held);
                for tag in read_tags(key, &unit).difference(&held) {
                    index.add(*tag, slot);
                }
            }
            *held = unit;
            keys.push(key.clone());
        }
        for (key, unit) in computed {
            let slot = self.free.pop().unwrap_or(self.units.len() as u32);
            if let Some(index) = &mut self.index {
                for tag in read_tags(&key, &unit) {
                    index.add(tag, slot);
                }
            }
            self.slots.insert(key.clone(), slot);
            let unit = Some((key.clone(), unit));
            match self.units.get_mut(slot as usize) {
                Some(free) => *free = unit,
                None => self.units.push(unit),
            }
            keys.push(key);
        }
        if self.index.as_ref().is_some_and(ReadIndex::outgrown) {
            self.index = None;
        }
        Refreshed {
            computed: keys,
            dropped,
        }
    }
}

/// What [`Units::refresh`] changed.
struct Refreshed<K> {
    computed: Vec<K>,
    dropped: bool,
}

impl<K> Refreshed<K> {
    fn changed_nothing(&self) -> bool {
        self.computed.is_empty() && !self.dropped
    }
}

/// The slots of the units that read something `delta` names.
fn candidates<K: UnitKey>(
    slots: &FxHashMap<K, u32>,
    index: &ReadIndex,
    delta: IndexDeltaSlice<'_>,
) -> Vec<u32> {
    let mut found = Vec::new();
    let mut facts = FxHashSet::default();
    for key in delta.touched_keys() {
        let root = HashedKey::new(key.key().moves_with());
        if facts.insert(root.hash()) {
            found.extend(index.slots(ReadTag::Fact(root.hash())));
            if let Some(unit) = root.owning_file().and_then(K::of_file) {
                found.extend(slots.get(&unit));
            }
        }
    }
    for file_id in delta.edited_files().collect::<FxHashSet<_>>() {
        found.extend(index.slots(ReadTag::File(file_id)));
        if let Some(unit) = K::of_file(file_id) {
            found.extend(slots.get(&unit));
        }
    }
    found.sort_unstable();
    found.dedup();
    found
}

/// `value`, as `held` holds it when the two are equal, so a value computed
/// again unchanged keeps its identity for the values built from it.
fn keep_equal<T: PartialEq>(held: Option<&Arc<T>>, value: T) -> Arc<T> {
    match held {
        Some(held) if **held == value => held.clone(),
        _ => Arc::new(value),
    }
}

/// One file's callee realms and access paths, each kept apart so either can
/// stay unchanged while the other moves.
#[derive(Clone)]
struct FileRealms {
    callees: Arc<FileCalleeRealms>,
    access_paths: Arc<FileRealmAccessPaths>,
}

/// One main workspace's realm data, with the file units it was built from.
struct RealmWorkspace {
    files: Vec<(FileId, FileRealms)>,
    gm_method_realms: Arc<GmMethodRealmMap>,
    gm_method_paths: Arc<FileRealmAccessPaths>,
    callee_realms: Arc<PrecomputedCalleeRealmMap>,
    realm_call_candidates: Arc<PrecomputedRealmCallCandidates>,
}

#[derive(Default)]
struct RealmState {
    file_realms: Units<FileId, FileRealms>,
    workspaces: HashMap<WorkspaceId, RealmWorkspace>,
}

/// One type's required fields, with the chain and own requirements they were
/// folded from.
struct RequiredFields {
    chain: Arc<Vec<LuaType>>,
    owns: Vec<Option<Arc<OwnFieldRequirements>>>,
    fields: Arc<HashSet<String>>,
}

#[derive(Default)]
struct RequiredFieldsState {
    chains: Units<LuaTypeDeclId, Arc<Vec<LuaType>>>,
    own_fields: Units<LuaTypeDeclId, Option<Arc<OwnFieldRequirements>>>,
    types: FxHashMap<LuaTypeDeclId, RequiredFields>,
    map: Arc<PrecomputedMissingRequiredFields>,
}

/// What the last refresh computed again rather than reused.
#[derive(Debug, Default, Clone)]
pub(crate) struct Rebuilt {
    pub(crate) realm_files: Vec<FileId>,
    pub(crate) type_chains: usize,
    pub(crate) own_fields: Vec<LuaTypeDeclId>,
    pub(crate) send_flows: bool,
}

#[derive(Default)]
struct CacheState {
    /// The index revision every unit was last found current at.
    checked: Option<u64>,
    shared: Option<Arc<SharedDiagnosticData>>,
    realms: RealmState,
    required_fields: RequiredFieldsState,
    sorted_send_flows: Units<Whole, Arc<SortedSendFlowCache>>,
    rebuilt: Rebuilt,
}

/// [`SharedDiagnosticData`] kept across diagnostic runs as units that each
/// recorded the facts they read: per-file callee realms, per-type super
/// chains and own field requirements, and the send flows. An index revision
/// the units were already checked at reuses the data whole; any other checks
/// the units that read something the edits since moved, or every unit when
/// what they moved is not known, and computes again only those whose facts
/// moved, then the workspace values built from units that changed. Units hold only while
/// what they read does, so the data equals a cold build's. The property name
/// candidates enumerate the property index, which no fact covers, so they are
/// computed again at every new revision. A poisoned mutex degrades to a cold
/// build, never to a stale answer.
#[derive(Clone, Default)]
pub struct SharedDiagnosticComponentCache {
    state: Arc<Mutex<CacheState>>,
}

impl std::fmt::Debug for SharedDiagnosticComponentCache {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("SharedDiagnosticComponentCache").finish()
    }
}

impl SharedDiagnosticComponentCache {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn invalidate(&self) {
        if let Ok(mut state) = self.state.lock() {
            *state = CacheState::default();
        }
    }

    /// True when the data was last built or checked at `compilation`'s
    /// current index revision: it may be reused whole.
    pub fn is_fresh(&self, compilation: &LuaCompilation) -> bool {
        self.state.lock().is_ok_and(|state| {
            state.shared.is_some() && state.checked == Some(compilation.index_revision())
        })
    }

    /// What the last refresh computed again.
    #[cfg(test)]
    pub(crate) fn last_rebuilt(&self) -> Rebuilt {
        self.state
            .lock()
            .map(|state| state.rebuilt.clone())
            .unwrap_or_default()
    }

    /// The shared data for `compilation`'s index as it stands, reusing every
    /// unit whose reads still hold.
    pub(crate) fn shared_data(&self, compilation: &LuaCompilation) -> Arc<SharedDiagnosticData> {
        let revision = compilation.index_revision();
        let mut state = self
            .state
            .lock()
            .map(|mut state| std::mem::take(&mut *state))
            .unwrap_or_default();
        let current = state
            .shared
            .clone()
            .filter(|_| state.checked == Some(revision));
        let shared = match current {
            Some(shared) => shared,
            None => {
                let _phase = crate::profile::PhaseGuard::new("shared diagnostics: refresh");
                let delta = state
                    .checked
                    .and_then(|checked| compilation.delta_since(checked));
                let shared = refresh(compilation.get_db(), &mut state, delta, KeepReads::Yes);
                state.shared = Some(shared.clone());
                state.checked = Some(revision);
                shared
            }
        };
        if let Ok(mut held) = self.state.lock() {
            *held = state;
        }
        shared
    }
}

/// The shared data for `compilation`'s index as it stands, computed for one
/// use.
pub(crate) fn shared_data_once(compilation: &LuaCompilation) -> Arc<SharedDiagnosticData> {
    let _phase = crate::profile::PhaseGuard::new("shared diagnostics: refresh");
    refresh(
        compilation.get_db(),
        &mut CacheState::default(),
        None,
        KeepReads::No,
    )
}

/// Brings every unit of `state` up to `db` and assembles the shared data.
fn refresh(
    db: &DbIndex,
    state: &mut CacheState,
    delta: Option<IndexDeltaSlice<'_>>,
    keep: KeepReads,
) -> Arc<SharedDiagnosticData> {
    let module_index = db.get_module_index();
    // Callee resolution for a main workspace can select declarations from
    // compatible library and std workspaces, so realms cover every local file.
    let mut local_file_ids = db.get_vfs().get_all_local_file_ids();
    local_file_ids.sort_unstable();
    let mut main_workspace_ids = module_index.get_main_workspace_ids();
    main_workspace_ids.sort_by_key(|workspace_id| workspace_id.id);

    crate::compilation::analyzer::parallel::init_pool();
    let version = SharedVersion::next();
    let CacheState {
        realms,
        required_fields,
        sorted_send_flows,
        ..
    } = &mut *state;
    let mut realm_files = Vec::new();
    let mut refreshed_fields = (0, Vec::new());
    let mut send_flows = false;
    let mut property_name_candidates = None;
    rayon::scope(|s| {
        s.spawn(|_| {
            realm_files = crate::profile::phase("shared diagnostics: realms", || {
                refresh_realms(
                    db,
                    &local_file_ids,
                    &main_workspace_ids,
                    realms,
                    delta,
                    keep,
                    version,
                )
            });
        });
        s.spawn(|_| {
            refreshed_fields = crate::profile::phase("shared diagnostics: required fields", || {
                refresh_required_fields(db, required_fields, delta, keep)
            });
        });
        s.spawn(|_| {
            send_flows = crate::profile::phase("shared diagnostics: send flows", || {
                let whole = FxHashSet::from_iter([Whole]);
                let refreshed = sorted_send_flows.refresh(db, &whole, delta, |_, _| {
                    Recorded::compute(db, keep, || {
                        Arc::new(precompute_sorted_send_flows(
                            db.get_gmod_network_index(),
                            db.get_vfs(),
                        ))
                    })
                });
                !refreshed.changed_nothing()
            });
        });
        s.spawn(|_| {
            property_name_candidates = Some(crate::profile::phase(
                "shared diagnostics: property names",
                || precompute_property_name_candidates(db),
            ));
        });
    });
    let (type_chains, own_fields) = refreshed_fields;
    // `rayon::scope` propagates task panics, so the slot is filled here.
    let property_name_candidates = property_name_candidates.expect("property name candidates ran");

    state.rebuilt = Rebuilt {
        realm_files,
        type_chains,
        own_fields,
        send_flows,
    };
    debug!(
        "shared diagnostic data: {} file realms, {} type chains, {} own field sets computed again, send flows {}",
        state.rebuilt.realm_files.len(),
        state.rebuilt.type_chains,
        state.rebuilt.own_fields.len(),
        if state.rebuilt.send_flows {
            "computed again"
        } else {
            "reused"
        },
    );

    let held = state.shared.as_deref();
    let property_name_candidates = keep_equal(
        held.map(|held| &held.property_name_candidates),
        property_name_candidates,
    );
    let mut gm_method_realms = HashMap::default();
    let mut callee_realms_by_workspace = HashMap::default();
    let mut realm_call_candidates_by_workspace = HashMap::default();
    for (workspace_id, workspace) in &state.realms.workspaces {
        gm_method_realms.insert(*workspace_id, workspace.gm_method_realms.clone());
        callee_realms_by_workspace.insert(*workspace_id, workspace.callee_realms.clone());
        realm_call_candidates_by_workspace
            .insert(*workspace_id, workspace.realm_call_candidates.clone());
    }
    let mut shared = SharedDiagnosticData {
        gm_method_realms,
        callee_realms_by_workspace,
        realm_call_candidates_by_workspace,
        missing_required_fields: state.required_fields.map.clone(),
        property_name_candidates,
        sorted_send_flows: state
            .sorted_send_flows
            .get(&Whole)
            .expect("send flow refresh ran")
            .clone(),
        version,
        whole_versions: WholeVersions::all(version),
    };
    if let Some(held) = held {
        shared.keep_versions(held);
    }
    Arc::new(shared)
}

/// Brings the realm unit of every local file a main workspace resolves
/// callees into up to date, and rebuilds each main workspace's realm data from
/// units that changed. Returns the files computed again.
fn refresh_realms(
    db: &DbIndex,
    local_file_ids: &[FileId],
    main_workspace_ids: &[WorkspaceId],
    state: &mut RealmState,
    delta: Option<IndexDeltaSlice<'_>>,
    keep: KeepReads,
    version: SharedVersion,
) -> Vec<FileId> {
    let module_index = db.get_module_index();
    let includes = |workspace_id: WorkspaceId, file_id: FileId| {
        let candidate_workspace_id = module_index
            .get_workspace_id(file_id)
            .unwrap_or(WorkspaceId::MAIN);
        module_index
            .workspace_resolution_priority(workspace_id, candidate_workspace_id)
            .is_some()
    };
    let resolve_files = local_file_ids
        .iter()
        .copied()
        .filter(|&file_id| {
            main_workspace_ids
                .iter()
                .any(|&workspace_id| includes(workspace_id, file_id))
        })
        .collect::<Vec<_>>();
    let RealmState {
        file_realms,
        workspaces: held_workspaces,
    } = state;
    let mut rebuilt = file_realms
        .refresh(
            db,
            &resolve_files.iter().copied().collect(),
            delta,
            |file_id, held| compute_file_realms(db, *file_id, held, keep),
        )
        .computed;
    rebuilt.sort_unstable();
    let annotations = gm_method_realm_annotations(db);
    let mut workspaces = HashMap::default();
    for &workspace_id in main_workspace_ids {
        let files = resolve_files
            .iter()
            .filter(|file_id| includes(workspace_id, **file_id))
            .filter_map(|file_id| Some((*file_id, file_realms.get(file_id)?.clone())))
            .collect::<Vec<_>>();
        let held_workspace = held_workspaces.remove(&workspace_id);
        let gm_method_realms = keep_equal(
            held_workspace.as_ref().map(|held| &held.gm_method_realms),
            fold_gm_method_realms(&annotations, |file_id| includes(workspace_id, file_id)),
        );
        let gm_method_paths = match &held_workspace {
            Some(held) if Arc::ptr_eq(&held.gm_method_realms, &gm_method_realms) => {
                held.gm_method_paths.clone()
            }
            _ => Arc::new(gm_method_access_paths(&gm_method_realms)),
        };
        let callee_realms = match &held_workspace {
            Some(held) if same_callees(&held.files, &files) => held.callee_realms.clone(),
            _ => Arc::new(PrecomputedCalleeRealmMap::from_files(
                files
                    .iter()
                    .map(|(file_id, realms)| (*file_id, realms.callees.clone())),
                held_workspace.as_ref().map(|held| &*held.callee_realms),
                version,
            )),
        };
        let realm_call_candidates = match &held_workspace {
            Some(held) => {
                let changes = changed_access_paths(held, &files, &gm_method_paths);
                if changes.is_empty() {
                    held.realm_call_candidates.clone()
                } else {
                    let mut candidates = (*held.realm_call_candidates).clone();
                    for (old, new) in changes {
                        candidates.replace(old, new, version);
                    }
                    Arc::new(candidates)
                }
            }
            None => {
                let parts = files
                    .iter()
                    .map(|(_, realms)| realms.access_paths.as_ref())
                    .chain([gm_method_paths.as_ref()])
                    .collect::<Vec<_>>();
                Arc::new(PrecomputedRealmCallCandidates::from_access_paths(
                    &parts, version,
                ))
            }
        };
        workspaces.insert(
            workspace_id,
            RealmWorkspace {
                files,
                gm_method_realms,
                gm_method_paths,
                callee_realms,
                realm_call_candidates,
            },
        );
    }
    *held_workspaces = workspaces;
    rebuilt
}

/// `file_id`'s realm unit computed again, keeping the parts of `held` that
/// came out equal.
fn compute_file_realms(
    db: &DbIndex,
    file_id: FileId,
    held: Option<&FileRealms>,
    keep: KeepReads,
) -> Recorded<FileRealms> {
    let Recorded {
        value: (callees, access_paths),
        reads,
    } = Recorded::compute(db, keep, || resolve_file_callee_realms(db, file_id));
    Recorded {
        value: FileRealms {
            callees: keep_equal(held.map(|held| &held.callees), callees),
            access_paths: keep_equal(held.map(|held| &held.access_paths), access_paths),
        },
        reads,
    }
}

/// Whether `held` and `files` list the same files with the same callee realms
/// each.
fn same_callees(held: &[(FileId, FileRealms)], files: &[(FileId, FileRealms)]) -> bool {
    held.len() == files.len()
        && held
            .iter()
            .zip(files)
            .all(|((held_id, held), (file_id, realms))| {
                held_id == file_id && Arc::ptr_eq(&held.callees, &realms.callees)
            })
}

/// The access paths `held` was built from and those that take their place, for
/// each contributor whose paths changed. Both file lists are sorted.
fn changed_access_paths<'a>(
    held: &'a RealmWorkspace,
    files: &'a [(FileId, FileRealms)],
    gm_method_paths: &'a Arc<FileRealmAccessPaths>,
) -> Vec<(&'a FileRealmAccessPaths, &'a FileRealmAccessPaths)> {
    static NONE: FileRealmAccessPaths = Vec::new();
    let mut changes = Vec::new();
    let mut add = |old: Option<&'a Arc<FileRealmAccessPaths>>,
                   new: Option<&'a Arc<FileRealmAccessPaths>>| {
        if old.zip(new).is_none_or(|(old, new)| !Arc::ptr_eq(old, new)) {
            changes.push((
                old.map_or(&NONE, Arc::as_ref),
                new.map_or(&NONE, Arc::as_ref),
            ));
        }
    };
    let mut held_files = held.files.iter().peekable();
    for (file_id, realms) in files {
        while let Some((_, gone)) = held_files.next_if(|(held_id, _)| held_id < file_id) {
            add(Some(&gone.access_paths), None);
        }
        let old = held_files.next_if(|(held_id, _)| held_id == file_id);
        add(
            old.map(|(_, held)| &held.access_paths),
            Some(&realms.access_paths),
        );
    }
    for (_, gone) in held_files {
        add(Some(&gone.access_paths), None);
    }
    add(Some(&held.gm_method_paths), Some(gm_method_paths));
    changes
}

/// Brings every type's super chain and the own requirements of every type a
/// chain names up to date, and folds again the required fields of each type
/// whose chain or own requirements changed. Returns how many chains, and which
/// own requirements, were computed again.
fn refresh_required_fields(
    db: &DbIndex,
    state: &mut RequiredFieldsState,
    delta: Option<IndexDeltaSlice<'_>>,
    keep: KeepReads,
) -> (usize, Vec<LuaTypeDeclId>) {
    let RequiredFieldsState {
        chains,
        own_fields,
        types,
        map,
    } = state;
    let type_ids = db
        .get_type_index()
        .iter_type_decls()
        .map(|type_decl| type_decl.get_id())
        .collect();
    let refreshed_chains = chains.refresh(db, &type_ids, delta, |type_id, held| {
        let Recorded { value, reads } = Recorded::compute(db, keep, || {
            type_id.collect_super_types_with_self(db, LuaType::Ref(type_id.clone()))
        });
        Recorded {
            value: keep_equal(held, value),
            reads,
        }
    });

    let owner_ids = if refreshed_chains.changed_nothing() {
        own_fields.slots.keys().cloned().collect()
    } else {
        chains
            .iter()
            .flat_map(|(_, chain)| chain.iter().filter_map(own_fields_owner).cloned())
            .collect()
    };
    let refreshed_own_fields = own_fields.refresh(db, &owner_ids, delta, |owner_id, held| {
        let Recorded { value, reads } = Recorded::compute(db, keep, || {
            own_field_requirements(db, owner_id, &mut || false)
        });
        Recorded {
            value: value.map(|own| keep_equal(held.and_then(Option::as_ref), own)),
            reads,
        }
    });

    if !refreshed_chains.changed_nothing() || !refreshed_own_fields.changed_nothing() {
        let own = |owner_id: &LuaTypeDeclId| own_fields.get(owner_id).cloned().flatten();
        let held_types = types.len();
        let folded = chains
            .iter()
            .map(|(type_id, chain)| (type_id, chain, types.remove(type_id)))
            .collect::<Vec<_>>();
        let folded = par::map(folded, |(type_id, chain, held)| {
            let owns = chain
                .iter()
                .map(|typ| own_fields_owner(typ).and_then(own))
                .collect::<Vec<_>>();
            match held {
                Some(held) if Arc::ptr_eq(&held.chain, chain) && same_owns(&held.owns, &owns) => {
                    (type_id.clone(), held, false)
                }
                held => {
                    let fields =
                        fold_required_fields(chain, &mut || false, |owner_id, _| own(owner_id));
                    let fields = keep_equal(held.as_ref().map(|held| &held.fields), fields);
                    let changed = !held
                        .as_ref()
                        .is_some_and(|held| Arc::ptr_eq(&held.fields, &fields));
                    let entry = RequiredFields {
                        chain: chain.clone(),
                        owns,
                        fields,
                    };
                    (type_id.clone(), entry, changed)
                }
            }
        });
        if folded.len() != held_types || folded.iter().any(|(_, _, changed)| *changed) {
            *map = Arc::new(
                folded
                    .iter()
                    .map(|(type_id, entry, _)| (type_id.clone(), entry.fields.clone()))
                    .collect(),
            );
        }
        *types = folded
            .into_iter()
            .map(|(type_id, entry, _)| (type_id, entry))
            .collect();
    }
    let mut own_fields = refreshed_own_fields.computed;
    own_fields.sort_unstable_by(|left, right| left.stable_cmp(right));
    (refreshed_chains.computed.len(), own_fields)
}

fn same_owns(
    held: &[Option<Arc<OwnFieldRequirements>>],
    owns: &[Option<Arc<OwnFieldRequirements>>],
) -> bool {
    held.len() == owns.len()
        && held.iter().zip(owns).all(|pair| match pair {
            (Some(held), Some(own)) => Arc::ptr_eq(held, own),
            (None, None) => true,
            _ => false,
        })
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use lsp_types::{Diagnostic, NumberOrString, Uri};
    use tokio_util::sync::CancellationToken;

    use super::SharedDiagnosticComponentCache;
    use crate::{
        DiagnosticCode, Emmyrc, FileId, LuaTypeDeclId, SharedDiagnosticData, VirtualWorkspace,
    };

    fn workspace() -> VirtualWorkspace {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.diagnostics.enables = vec![
            DiagnosticCode::MissingFields,
            DiagnosticCode::GmodRealmMismatch,
            DiagnosticCode::GmodRealmMismatchHeuristic,
        ];
        ws.update_emmyrc(emmyrc);
        ws
    }

    fn write(ws: &mut VirtualWorkspace, uri: &Uri, text: &str) -> FileId {
        ws.analysis
            .update_file_by_uri(uri, Some(text.to_string()))
            .map(|(id, _)| id)
            .expect("file indexed")
    }

    fn diagnose(
        ws: &VirtualWorkspace,
        files: &[FileId],
        shared: &Arc<SharedDiagnosticData>,
    ) -> Vec<Vec<Diagnostic>> {
        files
            .iter()
            .map(|file_id| {
                ws.analysis
                    .diagnose_file_with_shared(*file_id, CancellationToken::new(), shared.clone())
                    .unwrap_or_default()
            })
            .collect()
    }

    /// Builds the shared data through `cache` and checks it equals a cold
    /// build's, as does what every file diagnoses against it.
    fn build_matching_cold(
        ws: &VirtualWorkspace,
        cache: &SharedDiagnosticComponentCache,
        files: &[FileId],
    ) -> Vec<Vec<Diagnostic>> {
        let diagnostic = &ws.analysis.diagnostic;
        let warm = diagnostic.precompute_shared_data_with_cache(&ws.analysis.compilation, cache);
        let cold = diagnostic.precompute_shared_data(&ws.analysis.compilation);
        assert_eq!(warm.missing_required_fields, cold.missing_required_fields);
        assert_eq!(
            warm.callee_realms_by_workspace,
            cold.callee_realms_by_workspace
        );
        for (workspace_id, candidates) in &cold.realm_call_candidates_by_workspace {
            assert_eq!(
                warm.realm_call_candidates_by_workspace[workspace_id].sorted(),
                candidates.sorted()
            );
        }
        let diagnostics = diagnose(ws, files, &warm);
        assert_eq!(
            diagnostics,
            diagnose(ws, files, &cold),
            "diagnostics against reused shared data equal a cold build's",
        );
        diagnostics
    }

    fn point() -> LuaTypeDeclId {
        LuaTypeDeclId::global("Point")
    }

    #[test]
    fn an_edit_computes_again_only_the_units_whose_reads_moved() {
        let mut ws = workspace();
        let point_uri = ws
            .virtual_url_generator
            .new_uri("lua/autorun/shared/point.lua");
        let point_file = write(
            &mut ws,
            &point_uri,
            "---@class Point\n---@field x number\nlocal Point = {}\n",
        );
        let user_uri = ws
            .virtual_url_generator
            .new_uri("lua/autorun/shared/user.lua");
        let user_file = write(&mut ws, &user_uri, "---@type Point\nlocal p = {}\n");
        let other_uri = ws
            .virtual_url_generator
            .new_uri("lua/autorun/shared/other.lua");
        let other_file = write(&mut ws, &other_uri, "function Gamma() return 1 end\n");
        let api_uri = ws
            .virtual_url_generator
            .new_uri("lua/autorun/server/sv_api.lua");
        let api_file = write(
            &mut ws,
            &api_uri,
            "function ServerOnlyApi() return true end\n",
        );
        let caller_uri = ws
            .virtual_url_generator
            .new_uri("lua/autorun/client/cl_use.lua");
        let caller_file = write(&mut ws, &caller_uri, "ServerOnlyApi()\n");
        let files = [point_file, user_file, other_file, api_file, caller_file];

        let cache = SharedDiagnosticComponentCache::new();
        let cold = build_matching_cold(&ws, &cache, &files);
        assert!(!cold[1].is_empty(), "the literal misses `x`");
        assert!(!cold[4].is_empty(), "the client calls a server function");
        let rebuilt = cache.last_rebuilt();
        assert!(files.iter().all(|file| rebuilt.realm_files.contains(file)));
        assert!(rebuilt.own_fields.contains(&point()));
        assert!(rebuilt.send_flows);
        assert!(cache.is_fresh(&ws.analysis.compilation));

        write(
            &mut ws,
            &other_uri,
            "function Gamma() return 2 end\nfunction Delta() return 3 end\n",
        );
        assert!(!cache.is_fresh(&ws.analysis.compilation));
        assert_eq!(build_matching_cold(&ws, &cache, &files), cold);
        let rebuilt = cache.last_rebuilt();
        assert!(rebuilt.realm_files.contains(&other_file));
        for file in [point_file, user_file, api_file, caller_file] {
            assert!(!rebuilt.realm_files.contains(&file));
        }
        assert!(rebuilt.own_fields.is_empty(), "no type's members moved");
        assert!(!rebuilt.send_flows, "no net flow moved");

        write(
            &mut ws,
            &point_uri,
            "---@class Point\n---@field x number\n---@field y number\nlocal Point = {}\n",
        );
        let edited = build_matching_cold(&ws, &cache, &files);
        assert_ne!(edited[1], cold[1], "the literal now misses `y` too");
        let rebuilt = cache.last_rebuilt();
        assert!(rebuilt.own_fields.contains(&point()));
        assert!(rebuilt.realm_files.contains(&point_file));
        assert!(!rebuilt.realm_files.contains(&other_file));
    }

    /// Facts moving in one file reach the units of another across a chain of
    /// edits, a delete and a reopen.
    #[test]
    fn units_follow_facts_of_other_files_through_edits_deletes_and_reopens() {
        let mut ws = workspace();
        let uri = |path: &str| ws.virtual_url_generator.new_uri(path);
        let base_uri = uri("lua/autorun/shared/base.lua");
        let derived_uri = uri("lua/autorun/shared/derived.lua");
        let user_uri = uri("lua/autorun/shared/user.lua");
        let api_uri = uri("lua/autorun/server/sv_api.lua");
        let caller_uri = uri("lua/autorun/client/cl_use.lua");
        let base = "---@class Base\n---@field x number\nlocal Base = {}\n";
        let wider = "---@class Base\n---@field x number\n---@field y number\nlocal Base = {}\n";
        let base_file = write(&mut ws, &base_uri, base);
        let derived = "---@class Derived : Base\nlocal Derived = {}\n";
        let derived_file = write(&mut ws, &derived_uri, derived);
        let user_file = write(&mut ws, &user_uri, "---@type Derived\nlocal d = {}\n");
        let api = "function ServerOnlyApi() return true end\n";
        let api_file = write(&mut ws, &api_uri, api);
        let caller_file = write(&mut ws, &caller_uri, "ServerOnlyApi()\n");
        let files = [base_file, derived_file, user_file, api_file, caller_file];

        let cache = SharedDiagnosticComponentCache::new();
        let first = build_matching_cold(&ws, &cache, &files);
        let reports = |diagnostics: &[Diagnostic], code: DiagnosticCode| {
            let code = Some(NumberOrString::String(code.get_name().to_string()));
            diagnostics.iter().any(|diagnostic| diagnostic.code == code)
        };
        assert!(reports(&first[2], DiagnosticCode::MissingFields));
        assert!(reports(
            &first[4],
            DiagnosticCode::GmodRealmMismatchHeuristic
        ));

        write(&mut ws, &base_uri, wider);
        let widened = build_matching_cold(&ws, &cache, &files);
        assert_ne!(widened[2], first[2], "`Derived` inherits `y`");

        write(
            &mut ws,
            &derived_uri,
            "---@class Derived\nlocal Derived = {}\n",
        );
        let detached = build_matching_cold(&ws, &cache, &files);
        assert!(!reports(&detached[2], DiagnosticCode::MissingFields));

        write(&mut ws, &derived_uri, derived);
        write(&mut ws, &base_uri, base);
        assert_eq!(build_matching_cold(&ws, &cache, &files), first);

        ws.analysis.remove_file_by_uri(&base_uri);
        ws.analysis.remove_file_by_uri(&api_uri);
        let left = [derived_file, user_file, caller_file];
        let without = build_matching_cold(&ws, &cache, &left);
        assert!(!reports(&without[1], DiagnosticCode::MissingFields));
        assert!(!reports(
            &without[2],
            DiagnosticCode::GmodRealmMismatchHeuristic
        ));

        let base_file = write(&mut ws, &base_uri, base);
        let api_file = write(&mut ws, &api_uri, api);
        let files = [base_file, derived_file, user_file, api_file, caller_file];
        assert_eq!(build_matching_cold(&ws, &cache, &files), first);
    }

    #[test]
    fn a_net_send_computes_the_send_flows_again() {
        let mut ws = workspace();
        ws.def_gmod_call_arg_builtins();
        let sender_uri = ws
            .virtual_url_generator
            .new_uri("lua/autorun/server/sv_send.lua");
        let sender_file = write(&mut ws, &sender_uri, "local x = 1\n");
        let files = [sender_file];
        let cache = SharedDiagnosticComponentCache::new();
        build_matching_cold(&ws, &cache, &files);

        write(
            &mut ws,
            &sender_uri,
            "util.AddNetworkString(\"Ping\")\nnet.Start(\"Ping\")\nnet.WriteString(\"a\")\nnet.Broadcast()\n",
        );
        build_matching_cold(&ws, &cache, &files);
        assert!(cache.last_rebuilt().send_flows);
        let shared = ws
            .analysis
            .diagnostic
            .precompute_shared_data_with_cache(&ws.analysis.compilation, &cache);
        assert!(shared.sorted_send_flows.contains_key("Ping"));
    }

    /// Two compilations built through the same steps reach the same number of
    /// index writes, yet hold different files.
    #[test]
    fn a_cache_built_for_one_compilation_is_not_fresh_for_another() {
        let (mut first, mut second) = (workspace(), workspace());
        let uri = first
            .virtual_url_generator
            .new_uri("lua/autorun/shared/a.lua");
        let file = write(
            &mut first,
            &uri,
            "function Alpha() return 1 end
",
        );
        write(
            &mut second,
            &uri,
            "function Beta() return 2 end
",
        );
        let cache = SharedDiagnosticComponentCache::new();
        build_matching_cold(&first, &cache, &[file]);

        assert!(cache.is_fresh(&first.analysis.compilation));
        assert!(!cache.is_fresh(&second.analysis.compilation));
    }

    /// An editor version stored for text the index already holds writes no
    /// fact, so the cache built before it stays fresh.
    #[test]
    fn a_new_version_of_unchanged_text_keeps_the_cache_fresh() {
        let mut ws = workspace();
        let uri = ws.virtual_url_generator.new_uri("lua/autorun/shared/a.lua");
        let text = "function Alpha() return 1 end\n";
        let file = write(&mut ws, &uri, text);
        let cache = SharedDiagnosticComponentCache::new();
        build_matching_cold(&ws, &cache, &[file]);

        ws.analysis.update_file_preparsed_deferred(
            uri.clone(),
            Some(text.to_string()),
            glua_parser::LuaParser::parse(text, glua_parser::ParserConfig::default()),
            glua_parser::LineIndex::parse(text),
            Some(7),
        );
        ws.analysis.forget_document_version(&uri);

        assert!(cache.is_fresh(&ws.analysis.compilation));
    }

    #[test]
    fn invalidation_drops_every_unit() {
        let mut ws = workspace();
        let uri = ws.virtual_url_generator.new_uri("lua/autorun/shared/a.lua");
        let file = write(&mut ws, &uri, "function Alpha() return 1 end\n");
        let cache = SharedDiagnosticComponentCache::new();
        build_matching_cold(&ws, &cache, &[file]);
        cache.invalidate();
        assert!(!cache.is_fresh(&ws.analysis.compilation));
        build_matching_cold(&ws, &cache, &[file]);
        assert!(cache.last_rebuilt().realm_files.contains(&file));
    }
}
