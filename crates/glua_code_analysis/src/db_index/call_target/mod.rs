//! What each call's callee resolves to, so the passes that read it do not
//! resolve every callee again.

use crate::db_index::cow_shards::CowShards;
use std::sync::Arc;

use rowan::TextRange;
use rustc_hash::{FxHashMap, FxHashSet};

use super::derivation::{self, FactKey, Fingerprint};
use super::traits::LuaIndex;
use crate::{FileId, InFiled, LuaSignatureId, LuaType};

/// A call's callee.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Default)]
pub struct LuaCallTarget {
    /// The signature the declaration the prefix names is bound to.
    pub declared: Option<LuaSignatureId>,
    /// Every signature the prefix's inferred type names, through instances
    /// and unions, sorted.
    pub inferred: Vec<LuaSignatureId>,
    /// The one signature every callable member of the prefix's inferred type
    /// names, through type guards and `TableOf`.
    pub unique: Option<LuaSignatureId>,
    /// For a call that emits a hook by a literal name, the callbacks `hook.Add`
    /// registers under that name, sorted.
    pub hook_callbacks: Vec<LuaSignatureId>,
}

impl LuaCallTarget {
    /// The target of a call whose prefix declaration is bound to `declared`
    /// and whose prefix infers as `prefix_type`.
    pub fn new(declared: Option<LuaSignatureId>, prefix_type: Option<&LuaType>) -> Self {
        let mut inferred = Vec::new();
        if let Some(prefix_type) = prefix_type {
            collect_signature_ids(prefix_type, &mut inferred);
        }
        inferred.sort_unstable_by_key(|signature_id| {
            (signature_id.get_file_id().id, signature_id.get_position())
        });
        inferred.dedup();
        Self {
            declared,
            inferred,
            unique: prefix_type.and_then(unique_signature_id),
            hook_callbacks: Vec::new(),
        }
    }

    /// The target with the hook callbacks the call emits to.
    pub fn with_hook_callbacks(mut self, mut hook_callbacks: Vec<LuaSignatureId>) -> Self {
        hook_callbacks.sort_unstable_by_key(|signature_id| {
            (signature_id.get_file_id().id, signature_id.get_position())
        });
        hook_callbacks.dedup();
        self.hook_callbacks = hook_callbacks;
        self
    }

    /// The one signature the call targets: the declared one, else the one
    /// every callable member of its inferred type names.
    pub fn signature_id(&self) -> Option<LuaSignatureId> {
        self.declared.or(self.unique)
    }

    /// The one signature every callable member of the inferred type names,
    /// then the declared one: where the workspace replaces or aliases a
    /// documented function, the declaration is the workspace's value while the
    /// prefix's type still names the documented contract and its metadata.
    pub fn unique_then_declared(&self) -> impl Iterator<Item = LuaSignatureId> {
        self.unique.into_iter().chain(
            self.declared
                .filter(|declared| self.unique != Some(*declared)),
        )
    }

    fn signature_ids(&self) -> impl Iterator<Item = &LuaSignatureId> {
        self.declared
            .iter()
            .chain(self.inferred.iter())
            .chain(self.unique.iter())
            .chain(self.hook_callbacks.iter())
    }

    pub(crate) fn signature_ids_mut(&mut self) -> impl Iterator<Item = &mut LuaSignatureId> {
        self.declared
            .iter_mut()
            .chain(self.inferred.iter_mut())
            .chain(self.unique.iter_mut())
            .chain(self.hook_callbacks.iter_mut())
    }
}

fn collect_signature_ids(typ: &LuaType, signature_ids: &mut Vec<LuaSignatureId>) {
    match typ {
        LuaType::Signature(signature_id) => signature_ids.push(*signature_id),
        LuaType::Instance(instance) => collect_signature_ids(instance.get_base(), signature_ids),
        LuaType::Union(union) => {
            for typ in union.types() {
                collect_signature_ids(typ, signature_ids);
            }
        }
        LuaType::MultiLineUnion(union) => {
            for (typ, _) in union.get_unions() {
                collect_signature_ids(typ, signature_ids);
            }
        }
        _ => {}
    }
}

fn unique_signature_id(typ: &LuaType) -> Option<LuaSignatureId> {
    match typ {
        LuaType::Signature(signature_id) => Some(*signature_id),
        LuaType::TypeGuard(inner) => unique_signature_id(inner),
        LuaType::TableOf(inner) => unique_signature_id(inner),
        LuaType::Union(union) => {
            let mut signature = None;
            for member in union.types() {
                let Some(candidate) = unique_signature_id(member) else {
                    continue;
                };
                if signature.is_some_and(|existing| existing != candidate) {
                    return None;
                }
                signature = Some(candidate);
            }
            signature
        }
        _ => None,
    }
}

/// Compact on-heap representation of [`LuaCallTarget`]. Most calls resolve to
/// a single signature with no hook callbacks, stored inline in 16 bytes with no
/// heap allocation (vs 72 bytes + `Vec` allocation for `LuaCallTarget`).
#[derive(Debug, Clone, PartialEq, Eq)]
enum StoredCallTarget {
    Empty,
    /// `declared == Some(s), unique == Some(s), inferred == [s], hook_callbacks == []`
    SingleBoth(LuaSignatureId),
    /// `declared == None, unique == Some(s), inferred == [s], hook_callbacks == []`
    SingleInferred(LuaSignatureId),
    /// `declared == Some(s), unique == None, inferred == [], hook_callbacks == []`
    SingleDeclared(LuaSignatureId),
    General(Box<LuaCallTarget>),
}

const _: () = assert!(std::mem::size_of::<StoredCallTarget>() == 16);

impl StoredCallTarget {
    fn from_target(target: LuaCallTarget) -> Self {
        if target.hook_callbacks.is_empty() {
            match (target.declared, target.unique, target.inferred.as_slice()) {
                (None, None, []) => return Self::Empty,
                (Some(s), Some(u), [i]) if s == u && s == *i => return Self::SingleBoth(s),
                (None, Some(u), [i]) if u == *i => return Self::SingleInferred(u),
                (Some(s), None, []) => return Self::SingleDeclared(s),
                _ => {}
            }
        }
        Self::General(Box::new(target))
    }

    fn to_target(&self) -> LuaCallTarget {
        match self {
            Self::Empty => LuaCallTarget::default(),
            Self::SingleBoth(s) => LuaCallTarget {
                declared: Some(*s),
                inferred: vec![*s],
                unique: Some(*s),
                hook_callbacks: Vec::new(),
            },
            Self::SingleInferred(s) => LuaCallTarget {
                declared: None,
                inferred: vec![*s],
                unique: Some(*s),
                hook_callbacks: Vec::new(),
            },
            Self::SingleDeclared(s) => LuaCallTarget {
                declared: Some(*s),
                inferred: Vec::new(),
                unique: None,
                hook_callbacks: Vec::new(),
            },
            Self::General(target) => (**target).clone(),
        }
    }

    fn mentions_file(&self, file_id: FileId) -> bool {
        match self {
            Self::Empty => false,
            Self::SingleBoth(s) | Self::SingleInferred(s) | Self::SingleDeclared(s) => {
                s.get_file_id() == file_id
            }
            Self::General(target) => target.signature_ids().any(|s| s.get_file_id() == file_id),
        }
    }

    fn visit_signature_ids(&self, mut f: impl FnMut(LuaSignatureId)) {
        match self {
            Self::Empty => {}
            Self::SingleBoth(s) => {
                f(*s);
                f(*s);
                f(*s);
            }
            Self::SingleInferred(s) => {
                f(*s);
                f(*s);
            }
            Self::SingleDeclared(s) => f(*s),
            Self::General(target) => {
                for &s in target.signature_ids() {
                    f(s);
                }
            }
        }
    }
}

impl std::hash::Hash for StoredCallTarget {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        match self {
            Self::Empty => {
                Option::<LuaSignatureId>::None.hash(state);
                (&[] as &[LuaSignatureId]).hash(state);
                Option::<LuaSignatureId>::None.hash(state);
                (&[] as &[LuaSignatureId]).hash(state);
            }
            Self::SingleBoth(s) => {
                Some(*s).hash(state);
                std::slice::from_ref(s).hash(state);
                Some(*s).hash(state);
                (&[] as &[LuaSignatureId]).hash(state);
            }
            Self::SingleInferred(s) => {
                Option::<LuaSignatureId>::None.hash(state);
                std::slice::from_ref(s).hash(state);
                Some(*s).hash(state);
                (&[] as &[LuaSignatureId]).hash(state);
            }
            Self::SingleDeclared(s) => {
                Some(*s).hash(state);
                (&[] as &[LuaSignatureId]).hash(state);
                Option::<LuaSignatureId>::None.hash(state);
                (&[] as &[LuaSignatureId]).hash(state);
            }
            Self::General(target) => target.hash(state),
        }
    }
}

/// One file's call targets, by call range, and how many signature ids they
/// name in each file.
#[derive(Debug, Clone, Default, PartialEq)]
struct FileCallTargets {
    targets: FxHashMap<TextRange, StoredCallTarget>,
    /// Subset of `targets` whose `declared` signature carries `@[call_arg]`
    /// metadata. Read by `GmodPre` and `GmodClassCallSites` via
    /// [`FactKey::CallTargetRole`] so ordinary method calls resolving at
    /// `AnalysisStage::Closed` do not wake those whole-file passes.
    role_targets: FxHashMap<TextRange, LuaSignatureId>,
    named: FxHashMap<FileId, usize>,
}

impl FileCallTargets {
    /// Counts the signatures `target` names, adding to `linked` each file
    /// named for the first time.
    fn name(&mut self, target: &StoredCallTarget, linked: &mut Vec<FileId>) {
        target.visit_signature_ids(|signature_id| {
            let count = self.named.entry(signature_id.get_file_id()).or_default();
            *count += 1;
            if *count == 1 {
                linked.push(signature_id.get_file_id());
            }
        });
    }

    /// Uncounts the signatures `target` names, adding to `unlinked` each file
    /// no target names any more.
    fn unname(&mut self, target: &StoredCallTarget, unlinked: &mut Vec<FileId>) {
        target.visit_signature_ids(|signature_id| {
            let file_id = signature_id.get_file_id();
            let Some(count) = self.named.get_mut(&file_id) else {
                return;
            };
            *count -= 1;
            if *count == 0 {
                self.named.remove(&file_id);
                unlinked.push(file_id);
            }
        });
    }
}

#[derive(Debug, Clone, Default)]
pub struct LuaCallTargetIndex {
    files: CowShards<FileId, Arc<FileCallTargets>>,
    /// File -> the holders whose targets name a signature in it.
    referencing: CowShards<FileId, FxHashSet<FileId>>,
}

impl LuaCallTargetIndex {
    pub fn new() -> Self {
        Self::default()
    }

    /// Stores what the call at `range` of `file_id` targets.
    pub fn set_target(
        &mut self,
        file_id: FileId,
        range: TextRange,
        target: LuaCallTarget,
        role_signature: Option<LuaSignatureId>,
    ) {
        derivation::note_write(|| FactKey::CallTarget(InFiled::new(file_id, range)));
        let stored = StoredCallTarget::from_target(target);
        let held = Arc::make_mut(self.files.entry(file_id).or_default());
        let (mut linked, mut unlinked) = (Vec::new(), Vec::new());
        held.name(&stored, &mut linked);
        if let Some(previous) = held.targets.insert(range, stored) {
            held.unname(&previous, &mut unlinked);
        }
        match role_signature {
            Some(signature_id) => {
                held.role_targets.insert(range, signature_id);
            }
            None => {
                held.role_targets.remove(&range);
            }
        }
        self.relink(file_id, linked, unlinked);
    }

    /// Re-files `holder` under the files its targets came to name and no
    /// longer name.
    fn relink(&mut self, holder: FileId, linked: Vec<FileId>, unlinked: Vec<FileId>) {
        for file_id in unlinked {
            if let Some(holders) = self.referencing.get_mut(&file_id) {
                holders.remove(&holder);
                if holders.is_empty() {
                    self.referencing.remove(&file_id);
                }
            }
        }
        for file_id in linked {
            self.referencing.entry(file_id).or_default().insert(holder);
        }
    }

    /// What the call at `range` of `file_id` targets.
    pub fn target(&self, file_id: FileId, range: TextRange) -> Option<LuaCallTarget> {
        derivation::note_read(|| FactKey::CallTarget(InFiled::new(file_id, range)));
        self.files
            .get(&file_id)?
            .targets
            .get(&range)
            .map(StoredCallTarget::to_target)
    }

    /// The signature selected for its `@[call_arg]` metadata at `range` of `file_id`.
    pub fn role_target(&self, file_id: FileId, range: TextRange) -> Option<LuaSignatureId> {
        derivation::note_read(|| FactKey::CallTargetRole(InFiled::new(file_id, range)));
        self.files.get(&file_id)?.role_targets.get(&range).copied()
    }

    /// Drops what the call at `range` of `file_id` targets, before the
    /// derivation that resolved it runs again.
    pub(crate) fn reset_target(&mut self, file_id: FileId, range: TextRange) {
        derivation::note_write(|| FactKey::CallTarget(InFiled::new(file_id, range)));
        let Some(held) = self.files.get_mut(&file_id) else {
            return;
        };
        if !held.targets.contains_key(&range) && !held.role_targets.contains_key(&range) {
            return;
        }
        let held = Arc::make_mut(held);
        let mut unlinked = Vec::new();
        if let Some(previous) = held.targets.remove(&range) {
            held.unname(&previous, &mut unlinked);
        }
        held.role_targets.remove(&range);
        if held.targets.is_empty() {
            self.files.remove(&file_id);
        }
        self.relink(file_id, Vec::new(), unlinked);
    }

    /// Moves the signatures of `remap`'s file the targets name to their new
    /// place. A holder whose target names a signature the edit destroyed has
    /// its targets reported to be resolved again instead.
    pub fn remap_file_identities(&mut self, remap: &crate::FileRemap) -> Vec<crate::LostFact> {
        let mut lost = Vec::new();
        if remap.map.is_identity() {
            return lost;
        }
        let mut holders = self
            .referencing
            .get(&remap.file_id)
            .map(|holders| holders.iter().copied().collect::<Vec<_>>())
            .unwrap_or_default();
        holders.sort_unstable();
        for holder in holders {
            let Some(held) = self.files.get(&holder) else {
                continue;
            };
            let mut moved = Vec::new();
            for (range, stored) in &held.targets {
                let role_mentions = held
                    .role_targets
                    .get(range)
                    .is_some_and(|selected| selected.get_file_id() == remap.file_id);
                if !stored.mentions_file(remap.file_id) && !role_mentions {
                    continue;
                }
                let mut remapped = stored.to_target();
                let mut changed = false;
                let mut named_lost = false;
                for signature_id in remapped.signature_ids_mut() {
                    match remap.signature_id(*signature_id) {
                        crate::Remap::Moved(new) if new != *signature_id => {
                            *signature_id = new;
                            changed = true;
                        }
                        crate::Remap::Lost => named_lost = true,
                        crate::Remap::Moved(_) | crate::Remap::Unrelated => {}
                    }
                }
                if named_lost {
                    lost.push(crate::LostFact::new(
                        holder,
                        FactKey::CallTarget(InFiled::new(holder, *range)),
                    ));
                }
                if changed {
                    let role = held.role_targets.get(range).and_then(|&selected| {
                        match remap.signature_id(selected) {
                            crate::Remap::Moved(new) => Some(new),
                            crate::Remap::Unrelated => Some(selected),
                            crate::Remap::Lost => None,
                        }
                    });
                    moved.push((*range, remapped, role));
                }
            }
            moved.sort_unstable_by_key(|(range, _, _)| (range.start(), range.end()));
            for (range, remapped, role) in moved {
                self.set_target(holder, range, remapped, role);
            }
        }
        lost
    }

    pub(crate) fn fact_fingerprint(&self, key: &FactKey) -> Fingerprint {
        match key {
            FactKey::CallTarget(site) => self
                .files
                .get(&site.file_id)
                .and_then(|held| held.targets.get(&site.value))
                .map_or(derivation::ABSENT, |target| {
                    derivation::in_file(Some(site.file_id), || derivation::fingerprint_of(target))
                }),
            FactKey::CallTargetRole(site) => self
                .files
                .get(&site.file_id)
                .and_then(|held| held.role_targets.get(&site.value))
                .map_or(derivation::ABSENT, |signature_id| {
                    derivation::in_file(Some(site.file_id), || {
                        derivation::fingerprint_of(signature_id)
                    })
                }),
            _ => {
                debug_assert!(false, "{key:?} is not a call target fact");
                derivation::ABSENT
            }
        }
    }

    /// Each file's targets as one fingerprint, for comparing two analyses.
    pub fn file_fingerprints(&self) -> impl Iterator<Item = (FileId, Fingerprint)> + '_ {
        self.files
            .iter()
            .map(|(file_id, held)| (*file_id, targets_fingerprint(*file_id, &held.targets)))
    }
}

fn targets_fingerprint(
    file_id: FileId,
    targets: &FxHashMap<TextRange, StoredCallTarget>,
) -> Fingerprint {
    derivation::in_file(Some(file_id), || {
        targets
            .iter()
            .map(|(range, target)| derivation::fingerprint_of(&(derivation::Local(range), target)))
            .fold(0u64, u64::wrapping_add)
            .max(1)
    })
}

impl LuaIndex for LuaCallTargetIndex {
    fn remove(&mut self, file_id: FileId) {
        if let Some(held) = self.files.remove(&file_id) {
            for range in held.targets.keys() {
                derivation::note_write(|| FactKey::CallTarget(InFiled::new(file_id, *range)));
            }
            self.relink(file_id, Vec::new(), held.named.keys().copied().collect());
        }
    }

    fn clear(&mut self) {
        if derivation::recording() {
            for (file_id, held) in self.files.iter() {
                for range in held.targets.keys() {
                    derivation::note_write(|| FactKey::CallTarget(InFiled::new(*file_id, *range)));
                }
            }
        }
        self.files.clear();
        self.referencing.clear();
    }
}

#[cfg(test)]
mod tests {
    use rowan::{TextRange, TextSize};
    use rustc_hash::{FxHashMap, FxHashSet};

    use super::{LuaCallTarget, LuaCallTargetIndex};
    use crate::{FileId, FileRemap, LuaSignatureId, PositionMap, db_index::LuaIndex};

    /// `referencing` names exactly the holders a scan of every file's targets
    /// finds.
    fn assert_referencing_matches_a_scan(index: &LuaCallTargetIndex) {
        let mut expected: FxHashMap<FileId, FxHashSet<FileId>> = FxHashMap::default();
        for (holder, held) in index.files.iter() {
            for target in held.targets.values() {
                target.visit_signature_ids(|signature_id| {
                    expected
                        .entry(signature_id.get_file_id())
                        .or_default()
                        .insert(*holder);
                });
            }
        }
        let indexed: FxHashMap<_, _> = index
            .referencing
            .iter()
            .map(|(file_id, holders)| (*file_id, holders.clone()))
            .collect();
        assert_eq!(indexed, expected);
    }

    fn declared(file_id: FileId, position: u32) -> LuaCallTarget {
        LuaCallTarget {
            declared: Some(LuaSignatureId::new(file_id, TextSize::new(position))),
            ..LuaCallTarget::default()
        }
    }

    #[test]
    fn referencing_follows_sets_resets_remaps_and_removals() {
        let (callee, holder, other) = (FileId::new(1), FileId::new(2), FileId::new(3));
        let call = TextRange::new(TextSize::new(0), TextSize::new(4));
        let local_call = TextRange::new(TextSize::new(8), TextSize::new(12));
        let mut index = LuaCallTargetIndex::new();
        index.set_target(holder, call, declared(callee, 10), None);
        index.set_target(holder, local_call, declared(holder, 5), None);
        index.set_target(other, call, declared(callee, 20), None);
        assert_referencing_matches_a_scan(&index);

        index.set_target(holder, call, declared(other, 3), None);
        assert_referencing_matches_a_scan(&index);

        let dirty = index.remap_file_identities(&FileRemap::unvalidated(
            callee,
            PositionMap::new("abc", "\nabc"),
        ));
        assert!(dirty.is_empty());
        assert_eq!(
            index.target(other, call).expect("target").declared,
            Some(LuaSignatureId::new(callee, TextSize::new(21)))
        );
        assert_referencing_matches_a_scan(&index);

        index.reset_target(other, call);
        assert!(index.target(other, call).is_none());
        assert_referencing_matches_a_scan(&index);
        index.remove(holder);
        assert!(index.referencing.is_empty());
    }

    #[test]
    fn test_net_review3_remap_preserves_selected_call_role() {
        let (callee, holder) = (FileId::new(1), FileId::new(2));
        let selected = LuaSignatureId::new(callee, TextSize::new(1));
        let moved = LuaSignatureId::new(callee, TextSize::new(2));
        let declared = LuaSignatureId::new(holder, TextSize::new(15));
        let mut index = LuaCallTargetIndex::new();

        for (start, declared) in [(0, Some(declared)), (5, None)] {
            let call = TextRange::new(TextSize::new(start), TextSize::new(start + 4));
            index.set_target(
                holder,
                call,
                LuaCallTarget::new(declared, Some(&crate::LuaType::Signature(selected))),
                Some(selected),
            );
        }
        let lost = index.remap_file_identities(&FileRemap::unvalidated(
            callee,
            PositionMap::new("abc", "\nabc"),
        ));
        assert!(lost.is_empty());
        for start in [0, 5] {
            let call = TextRange::new(TextSize::new(start), TextSize::new(start + 4));
            assert_eq!(index.role_target(holder, call), Some(moved));
        }
    }

    #[test]
    fn merged_same_file_forks_preserve_referencing() {
        use crate::db_index::cow_shards::TaskFork;

        let (callee, holder) = (FileId::new(1), FileId::new(2));
        let call_a = TextRange::new(TextSize::new(0), TextSize::new(4));
        let call_b = TextRange::new(TextSize::new(8), TextSize::new(12));

        let mut base = LuaCallTargetIndex::new();
        base.set_target(holder, call_a, declared(callee, 10), None);
        let frozen = base.clone();

        let mut fork_a = frozen.task_fork();
        fork_a.reset_target(holder, call_a);

        let mut fork_b = frozen.task_fork();
        fork_b.set_target(holder, call_b, declared(callee, 20), None);

        let mut conflicts = vec![Vec::new(); 2];
        base.install_tasks_reporting(&frozen, vec![(0, fork_a), (1, fork_b)], &mut conflicts);
        assert!(conflicts.iter().all(Vec::is_empty));
        assert!(base.target(holder, call_a).is_none());
        assert_eq!(base.target(holder, call_b), Some(declared(callee, 20)));
        assert_referencing_matches_a_scan(&base);
    }
}

fn no_overwrite<T>(
    _: &mut Option<T>,
    _: Option<&T>,
    _: Option<&T>,
) -> crate::db_index::cow_shards::Merged {
    Err(crate::db_index::cow_shards::Conflict)
}

fn merge_file_call_targets(
    current: &mut Option<Arc<FileCallTargets>>,
    frozen: Option<&Arc<FileCallTargets>>,
    fork: Option<&Arc<FileCallTargets>>,
) -> crate::db_index::cow_shards::Merged {
    let mut held = current.take().map(Arc::unwrap_or_clone);
    let mut targets = held.as_mut().map(|f| std::mem::take(&mut f.targets));
    let mut role_targets = held.as_mut().map(|f| std::mem::take(&mut f.role_targets));
    let mut named = held.as_mut().map(|f| std::mem::take(&mut f.named));
    let res_t = crate::db_index::cow_shards::merge_map(
        &mut targets,
        frozen.map(|f| &f.targets),
        fork.map(|f| &f.targets),
        no_overwrite::<StoredCallTarget>,
    );
    let res_r = crate::db_index::cow_shards::merge_map(
        &mut role_targets,
        frozen.map(|f| &f.role_targets),
        fork.map(|f| &f.role_targets),
        no_overwrite::<LuaSignatureId>,
    );
    let res_n = crate::db_index::cow_shards::merge_map(
        &mut named,
        frozen.map(|f| &f.named),
        fork.map(|f| &f.named),
        crate::db_index::cow_shards::merge_sum,
    );
    let merged = FileCallTargets {
        targets: targets.unwrap_or_default(),
        role_targets: role_targets.unwrap_or_default(),
        named: named.unwrap_or_default(),
    };
    *current =
        (!merged.targets.is_empty() || !merged.role_targets.is_empty() || !merged.named.is_empty())
            .then(|| Arc::new(merged));
    res_t.and(res_r).and(res_n)
}

impl LuaCallTargetIndex {
    fn plan_referencing_one(
        &self,
        frozen: &Self,
        fork: &Self,
    ) -> FxHashMap<FileId, FxHashSet<FileId>> {
        let mut multi_holders: FxHashMap<FileId, FxHashSet<FileId>> = FxHashMap::default();
        for holder in CowShards::changed_keys(&frozen.files, &fork.files) {
            if self.files.get(&holder) != frozen.files.get(&holder) {
                let entry = multi_holders.entry(holder).or_default();
                for held in [
                    frozen.files.get(&holder),
                    self.files.get(&holder),
                    fork.files.get(&holder),
                ]
                .into_iter()
                .flatten()
                {
                    entry.extend(held.named.keys().copied());
                }
            }
        }
        multi_holders
    }

    fn plan_referencing_batch(
        &self,
        frozen: &Self,
        forks: &mut [(usize, Self)],
    ) -> FxHashMap<FileId, FxHashSet<FileId>> {
        let mut holder_touches: FxHashMap<FileId, usize> = FxHashMap::default();
        let mut per_fork_holders: Vec<Vec<FileId>> = Vec::with_capacity(forks.len());
        for (_, fork) in forks.iter() {
            let changed = CowShards::changed_keys(&frozen.files, &fork.files);
            for &holder in &changed {
                *holder_touches.entry(holder).or_default() += 1;
            }
            per_fork_holders.push(changed);
        }
        let mut multi_holders: FxHashMap<FileId, FxHashSet<FileId>> = FxHashMap::default();
        for (idx, (_, fork)) in forks.iter().enumerate() {
            for &holder in &per_fork_holders[idx] {
                if holder_touches[&holder] > 1
                    || self.files.get(&holder) != frozen.files.get(&holder)
                {
                    let entry = multi_holders.entry(holder).or_default();
                    if entry.is_empty() {
                        for held in [frozen.files.get(&holder), self.files.get(&holder)]
                            .into_iter()
                            .flatten()
                        {
                            entry.extend(held.named.keys().copied());
                        }
                    }
                    if let Some(held) = fork.files.get(&holder) {
                        entry.extend(held.named.keys().copied());
                    }
                }
            }
        }
        multi_holders
    }

    fn reconcile_referencing(&mut self, multi_holders: FxHashMap<FileId, FxHashSet<FileId>>) {
        for (holder, callees) in multi_holders {
            let held = self.files.get(&holder);
            for callee in callees {
                let present = held.is_some_and(|h| h.named.contains_key(&callee));
                if present {
                    self.referencing.entry(callee).or_default().insert(holder);
                } else if let Some(holders) = self.referencing.get_mut(&callee) {
                    holders.remove(&holder);
                    if holders.is_empty() {
                        self.referencing.remove(&callee);
                    }
                }
            }
        }
    }
}

crate::db_index::cow_shards::task_fork_fields!(LuaCallTargetIndex {
    files => merge_file_call_targets,
    referencing => crate::db_index::cow_shards::merge_set,
} prepare plan_referencing_one then reconcile_referencing
  by_field plan_referencing_batch => reconcile_referencing);
