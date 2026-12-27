use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use hashbrown::HashTable;
use rustc_hash::FxHashMap;

use super::graph::{Freshness, NewKey};
use super::{Evaluation, Fingerprint, HashedKey, KeyIdx, KeyTable, NamedRead, ReaderGraph, frames};

mod worker;
pub(crate) use worker::{
    FactStateRef, RecordingSnapshot, TaskRecorder, TaskRecording, clear_kept_keys,
    compute_recorded, note_observed_query_read, query_requires_canonical, require_canonical_query,
    worker_query_readiness,
};
pub(super) use worker::{SavedRecording, TaskLogReuse, WorkerContext, report_worker_replays};

#[must_use]
pub(crate) struct ReleaseQuarantine {
    active: Arc<AtomicBool>,
    started: u64,
}

impl ReleaseQuarantine {
    pub(super) fn new(active: Arc<AtomicBool>, started: u64) -> Self {
        Self { active, started }
    }

    pub(crate) fn started(&self) -> u64 {
        self.started
    }

    pub(crate) fn finish(self, table: &mut KeyTable) {
        table.finish_quarantine(&self.active);
    }
}

impl Drop for ReleaseQuarantine {
    fn drop(&mut self) {
        self.active.store(false, Ordering::Release);
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum WorkerKey {
    Known(KeyIdx),
    New(u32),
}

const FLAG_TAINTS: u8 = 1 << 0;
const FLAG_QUERY: u8 = 1 << 1;
const FLAG_WINDOWED: u8 = 1 << 2;
const FLAG_NEW: u8 = 1 << 3;
const FLAG_SEEN: u8 = 1 << 4;

#[derive(Debug, Clone, Copy)]
pub(crate) struct WorkerEntry {
    hash: u64,
    written: u64,
    index: u32,
    flags: u8,
}

const _: () = assert!(std::mem::size_of::<WorkerEntry>() == 24);

impl WorkerEntry {
    #[inline]
    pub(crate) fn key(self) -> WorkerKey {
        if self.flags & FLAG_NEW != 0 {
            WorkerKey::New(self.index)
        } else {
            WorkerKey::Known(self.index)
        }
    }

    #[inline]
    fn is_tainted(self) -> bool {
        self.flags & FLAG_TAINTS != 0
    }

    #[inline]
    fn is_query(self) -> bool {
        self.flags & FLAG_QUERY != 0
    }

    #[inline]
    fn is_windowed(self) -> bool {
        self.flags & FLAG_WINDOWED != 0
    }

    #[inline]
    fn set_windowed(&mut self, windowed: bool) {
        if windowed {
            self.flags |= FLAG_WINDOWED;
        } else {
            self.flags &= !FLAG_WINDOWED;
        }
    }

    #[inline]
    fn is_seen(self) -> bool {
        self.flags & FLAG_SEEN != 0
    }

    /// Marks the entry written at stamp `now`: its value may have moved.
    #[inline]
    fn write(&mut self, now: u64) {
        self.written = now;
        self.flags &= !FLAG_SEEN;
    }
}

#[derive(Debug, Default)]
pub(crate) struct WorkerKeys {
    entries: Vec<WorkerEntry>,
    /// Per-entry visitation stamp kept in a dense array (8 per cache line) so
    /// hot read/replay loops avoid pulling 24-byte `WorkerEntry` records.
    visitation: Vec<u64>,
    /// The fingerprint of each entry marked as having one, taken since the
    /// latest write of it here.
    seen: Vec<Fingerprint>,
    new_keys: Vec<HashedKey>,
    known: FxHashMap<KeyIdx, u32>,
    /// `WorkerKey::New` entries by their key's hash, as `entries[i].hash` holds them.
    lookup: HashTable<u32>,
    /// The slots and entries of the keys looked up last.
    slot_cache: worker::SlotCache,
    /// Persistent 2-way cache of `(tag, identity) -> (slot, local)` across
    /// tasks and supersteps.
    identity_cache: worker::IdentityCache,
    /// Persistent 2-way cache of `(tag, owner, name) -> (slot, local)` across
    /// tasks and supersteps.
    named_cache: worker::NamedCache,
    /// The entries an evaluation here computes again, each with the stamp it
    /// was written at before; see [`KeyTable::open_window`].
    windows: FxHashMap<u32, u64>,
    /// Whether a window is open on a key others are read out of.
    base_windowed: bool,
    /// Whether any entry pushed into this task has `FLAG_TAINTS` set.
    any_tainted: bool,
    /// Whether any entry pushed into this task has `FLAG_QUERY` set.
    any_query: bool,
    /// The new entries of keys read out of another ([`FactKey::base`]), each
    /// of the first [`Self::derived`] of them filed there under its base's
    /// hash: a write of a base files the rest.
    ///
    /// [`FactKey::base`]: super::FactKey::base
    new_based: Vec<u32>,
    derived: HashTable<(u64, u32)>,
    /// The stamp of the latest write here.
    last_written: u64,
    /// Keys written here that nothing had read, here or in the snapshot: a
    /// task that read one meanwhile has it stamped at the barrier.
    unread_writes: rustc_hash::FxHashSet<HashedKey>,
    /// The entries of the keys read by identity, see
    /// [`super::note_read_by`]. A key's entry keeps what its identity names
    /// alive, so an identity names one key as long as `self` lives.
    identified_reads: HashTable<IdentifiedRead>,
    /// The entries of the keys read by owner and name, see
    /// [`super::note_named_read`].
    named_reads: HashTable<NamedRead>,
}

#[derive(Debug, Clone, Copy)]
struct IdentifiedRead {
    identity: [u64; 2],
    local: u32,
    tag: u8,
}

const _: () = assert!(std::mem::size_of::<IdentifiedRead>() == 24);

impl IdentifiedRead {
    fn new((tag, identity): (u8, u128), local: u32) -> Self {
        Self {
            identity: [identity as u64, (identity >> 64) as u64],
            local,
            tag,
        }
    }

    fn hash(&self) -> u64 {
        use std::hash::BuildHasher;
        rustc_hash::FxBuildHasher.hash_one((self.identity, self.tag))
    }

    fn names_same(&self, other: &Self) -> bool {
        self.identity == other.identity && self.tag == other.tag
    }
}

/// What the barrier needs of a task's [`WorkerKeys`].
#[derive(Debug, Default)]
pub(crate) struct SealedKeys {
    /// Each entry's snapshot slot, or [`KeyIdx::MAX`] for a new key: the new
    /// keys stand in the order of their entries.
    entries: Vec<KeyIdx>,
    new_keys: Vec<HashedKey>,
    written: WrittenKeys,
}

/// The entries a task wrote, and the keys it wrote that nothing had read.
#[derive(Debug, Default)]
pub(crate) struct WrittenKeys {
    entries: Vec<u32>,
    unread: rustc_hash::FxHashSet<HashedKey>,
}

impl WrittenKeys {
    /// The slots written, each entry's own at `slots`.
    pub(crate) fn slots(&self, slots: &[KeyIdx], table: &KeyTable) -> Vec<KeyIdx> {
        let entries = self.entries.iter().map(|local| slots[*local as usize]);
        entries
            .chain(self.unread.iter().filter_map(|key| table.find(key)))
            .collect()
    }
}

impl SealedKeys {
    /// Whether every snapshot slot named here is still live in `table`.
    pub(crate) fn known_live(&self, table: &KeyTable) -> bool {
        self.entries
            .iter()
            .all(|slot| *slot == KeyIdx::MAX || table.live_key(*slot).is_some())
    }

    /// Takes the keys new here, in the order they were first read, with what
    /// interning them in `table` needs looked up.
    pub(crate) fn take_new(&mut self, table: &KeyTable, stamp: u64) -> Vec<NewKey> {
        assert!(
            table.quarantines(stamp),
            "worker publication outside its release epoch"
        );
        std::mem::take(&mut self.new_keys)
            .into_iter()
            .map(|key| table.new_key(key))
            .collect()
    }

    /// Interns the keys new here in `table`, in the order they were first
    /// read, and returns their slots.
    pub(crate) fn intern_new(&mut self, table: &mut KeyTable, stamp: u64) -> Vec<KeyIdx> {
        let new_keys = self.take_new(table, stamp);
        table.intern_worker_reads(new_keys)
    }

    pub(crate) fn take_written(&mut self) -> WrittenKeys {
        std::mem::take(&mut self.written)
    }

    /// Each entry's slot, the new keys at `new_slots`.
    pub(crate) fn into_slots(self, new_slots: &[KeyIdx]) -> Vec<KeyIdx> {
        let mut slots = self.entries;
        let new = slots.iter_mut().filter(|slot| **slot == KeyIdx::MAX);
        for (slot, new_slot) in new.zip(new_slots) {
            *slot = *new_slot;
        }
        slots
    }
}

impl WorkerKeys {
    /// The keys of a new task, in what this thread kept of an earlier one's.
    pub(super) fn for_snapshot() -> Self {
        let mut keys = worker::take_kept_keys();
        keys.slot_cache.start_task();
        keys.identity_cache.start_task();
        keys.named_cache.start_task();
        keys
    }

    /// Leaves the slot caches to the next task of this thread.
    pub(super) fn release_slot_cache(&mut self) {
        worker::keep_keys(Self {
            slot_cache: std::mem::take(&mut self.slot_cache),
            identity_cache: std::mem::take(&mut self.identity_cache),
            named_cache: std::mem::take(&mut self.named_cache),
            ..Self::default()
        });
    }

    /// Leaves the slot cache and every buffer, emptied, to the next task of
    /// this thread.
    pub(super) fn recycle(mut self) {
        macro_rules! empty {
            ($($field:ident),*) => {$(
                if self.$field.capacity() > super::SPARE_ROOM {
                    self.$field = Default::default();
                }
                self.$field.clear();
            )*};
        }
        empty!(
            entries,
            visitation,
            seen,
            new_keys,
            known,
            lookup,
            windows,
            new_based,
            derived,
            unread_writes,
            identified_reads,
            named_reads
        );
        self.base_windowed = false;
        self.any_tainted = false;
        self.any_query = false;
        self.last_written = 0;
        worker::keep_keys(self);
    }

    /// The slot `snapshot` has for `key`.
    pub(super) fn find_slot(&self, snapshot: &ReaderGraph, key: &HashedKey) -> Option<KeyIdx> {
        match self.slot_cache.find(snapshot, key) {
            Some(held) => Some(held.slot),
            None => snapshot.find_slot(key),
        }
    }

    fn push(&mut self, key: WorkerKey, hash: u64, snapshot: &ReaderGraph) -> u32 {
        let local = u32::try_from(self.entries.len()).expect("fewer than 2^32 fact keys");
        let (index, is_new, stored) = match key {
            WorkerKey::Known(slot) => (slot, false, snapshot.key(slot)),
            WorkerKey::New(index) => (index, true, self.new_keys[index as usize].key()),
        };
        let query = stored.is_query_output();
        let has_base = stored.has_base();
        let taints = self.snapshot_taints(key, stored, snapshot);
        let windowed = self.base_windowed
            && stored
                .base()
                .and_then(|base| self.find(&HashedKey::new(base), snapshot))
                .is_some_and(|base| self.entries[base as usize].is_windowed());
        self.any_tainted |= taints;
        self.any_query |= query;
        let flags = (u8::from(taints) * FLAG_TAINTS)
            | (u8::from(query) * FLAG_QUERY)
            | (u8::from(windowed) * FLAG_WINDOWED)
            | (u8::from(is_new) * FLAG_NEW);
        self.entries.push(WorkerEntry {
            hash,
            written: 0,
            index,
            flags,
        });
        self.visitation.push(0);
        if is_new {
            let entries = &self.entries;
            self.lookup
                .insert_unique(hash, local, |local| entries[*local as usize].hash);
        }
        if is_new && has_base {
            self.new_based.push(local);
        }
        if windowed {
            self.windows.insert(local, 0);
        }
        local
    }

    /// The entry of the snapshot's `slot`, whose key's hash is `hash` if the
    /// caller has it.
    fn known(&mut self, slot: KeyIdx, hash: Option<u64>, snapshot: &ReaderGraph) -> u32 {
        if let Some(local) = self.known.get(&slot) {
            return *local;
        }
        let local = self.push(WorkerKey::Known(slot), hash.unwrap_or(0), snapshot);
        self.known.insert(slot, local);
        local
    }

    fn find_new(&self, key: &HashedKey) -> Option<u32> {
        if self.lookup.is_empty() {
            return None;
        }
        self.lookup
            .find(key.hash, |local| {
                let entry = self.entries[*local as usize];
                entry.hash == key.hash && self.new_keys[entry.index as usize].key() == key.key()
            })
            .copied()
    }

    fn intern(&mut self, key: HashedKey, snapshot: &ReaderGraph) -> u32 {
        let slot = match self.slot_cache.find(snapshot, &key) {
            Some(held) => {
                if let Some(local) = self.slot_cache.entry_of(held) {
                    return local;
                }
                held.slot
            }
            None => {
                if let Some(local) = self.find_new(&key) {
                    return local;
                }
                match snapshot.find_slot(&key) {
                    Some(slot) => slot,
                    None => return self.push_new(key, snapshot),
                }
            }
        };
        let local = self.known(slot, Some(key.hash), snapshot);
        self.slot_cache.keep(key.hash, slot, local);
        local
    }

    fn push_new(&mut self, key: HashedKey, snapshot: &ReaderGraph) -> u32 {
        let index = u32::try_from(self.new_keys.len()).expect("fewer than 2^32 fact keys");
        let hash = key.hash;
        self.new_keys.push(key);
        self.push(WorkerKey::New(index), hash, snapshot)
    }

    /// The entry `key` has here, without adding one.
    fn find(&self, key: &HashedKey, snapshot: &ReaderGraph) -> Option<u32> {
        let slot = match self.slot_cache.find(snapshot, key) {
            Some(held) => {
                if let Some(local) = self.slot_cache.entry_of(held) {
                    return Some(local);
                }
                Some(held.slot)
            }
            None => {
                if let Some(local) = self.find_new(key) {
                    return Some(local);
                }
                snapshot.find_slot(key)
            }
        };
        self.known.get(&slot?).copied()
    }

    /// The entries a write of `key` marks, its own first: one if anything
    /// read the key, here or in the snapshot, as [`KeyTable::mark_written`]
    /// marks only slots, and those of the keys read out of it. The ones the
    /// snapshot has slots for get entries, so they are marked with it.
    fn written_entries(
        &mut self,
        key: &HashedKey,
        snapshot: &ReaderGraph,
    ) -> (Option<u32>, Vec<u32>) {
        let mut derived = Vec::new();
        let local = match self.find_slot(snapshot, key) {
            Some(slot) => {
                let local = self.known(slot, Some(key.hash), snapshot);
                self.slot_cache.keep(key.hash, slot, local);
                for derived_slot in snapshot.keys().derived_slots_of(slot, key) {
                    derived.push(self.known(*derived_slot, None, snapshot));
                }
                Some(local)
            }
            None => self.find_new(key),
        };
        if !self.new_based.is_empty() && key.is_base() {
            self.file_derived();
            derived.extend(
                self.derived
                    .iter_hash(key.hash)
                    .filter(|(hash, local)| {
                        *hash == key.hash && self.new_key(*local).base().as_ref() == Some(key.key())
                    })
                    .map(|(_, local)| *local),
            );
        }
        (local, derived)
    }

    /// The key of `local`, an entry new here.
    fn new_key(&self, local: u32) -> &super::FactKey {
        self.new_keys[self.entries[local as usize].index as usize].key()
    }

    /// Files the entries of [`Self::new_based`] not in [`Self::derived`] yet.
    fn file_derived(&mut self) {
        for at in self.derived.len()..self.new_based.len() {
            let local = self.new_based[at];
            let base = self
                .new_key(local)
                .base()
                .expect("an entry filed as read out of a base has one");
            let hash = HashedKey::hash_fact(&base);
            self.derived
                .insert_unique(hash, (hash, local), |(hash, _)| *hash);
        }
    }

    /// Stamps the entries a write of `key` marks; the key's own, if any.
    fn stamp(&mut self, key: &HashedKey, now: u64, snapshot: &ReaderGraph) -> Option<u32> {
        let (local, derived) = self.written_entries(key, snapshot);
        for marked in local.iter().chain(&derived) {
            self.last_written = self.last_written.max(now);
            self.entries[*marked as usize].write(now);
        }
        if local.is_none() {
            self.unread_writes.insert(key.clone());
        }
        local
    }

    /// Marks `key` written at stamp `now`; whether an evaluation that began
    /// at stamp `since` logged it, as [`KeyTable::mark_written_logged`].
    pub(crate) fn mark_written_logged(
        &mut self,
        key: &HashedKey,
        since: u64,
        now: u64,
        snapshot: &ReaderGraph,
    ) -> bool {
        self.stamp(key, now, snapshot)
            .is_some_and(|local| self.visitation[local as usize] >= since)
    }

    /// Marks `key` written at stamp `now`, as [`KeyTable::mark_written`].
    pub(crate) fn mark_written(&mut self, key: &HashedKey, now: u64, snapshot: &ReaderGraph) {
        self.stamp(key, now, snapshot);
    }

    /// Marks `key` written at `now` by an evaluation that computes it again,
    /// as [`KeyTable::open_window`].
    pub(crate) fn open_window(&mut self, key: &HashedKey, now: u64, snapshot: &ReaderGraph) {
        let (local, derived) = self.written_entries(key, snapshot);
        if local.is_none() {
            self.unread_writes.insert(key.clone());
        }
        self.base_windowed |= key.is_base();
        for marked in local.iter().chain(&derived) {
            self.last_written = self.last_written.max(now);
            let entry = &mut self.entries[*marked as usize];
            self.windows.entry(*marked).or_insert(entry.written);
            entry.write(now);
            entry.set_windowed(true);
        }
    }

    /// Closes every window: a key `unchanged` accepts, and each key read out
    /// of it, is written as it was before its window opened, as
    /// [`KeyTable::close_windows`].
    pub(crate) fn close_windows(
        &mut self,
        snapshot: &ReaderGraph,
        unchanged: impl Fn(&HashedKey) -> bool,
    ) {
        let windows = std::mem::take(&mut self.windows);
        self.base_windowed = false;
        for (local, before) in &windows {
            self.entries[*local as usize].set_windowed(false);
            if self.key(*local, snapshot).has_base() {
                continue;
            }
            let key = self.hashed_key(*local, snapshot);
            if !unchanged(&key) {
                continue;
            }
            self.entries[*local as usize].written = *before;
            if !key.is_base() {
                continue;
            }
            for derived in self.written_entries(&key, snapshot).1 {
                if let Some(before) = windows.get(&derived) {
                    self.entries[derived as usize].written = *before;
                }
            }
        }
    }

    /// Whether `key` is computed again here.
    pub(crate) fn windowed(&self, key: &HashedKey, snapshot: &ReaderGraph) -> bool {
        !self.windows.is_empty()
            && self
                .find(key, snapshot)
                .is_some_and(|local| self.entries[local as usize].is_windowed())
    }

    /// How the entry `local` was written here after stamp `since`, as
    /// [`KeyTable::written_since`] answers for a slot.
    fn entry_freshness(&self, local: u32, since: u64) -> Freshness {
        if self.entries[local as usize].written <= since {
            return Freshness::Unwritten;
        }
        match self.windows.get(&local) {
            Some(before) if *before <= since => Freshness::Recomputing,
            _ => Freshness::Written,
        }
    }

    /// Whether any of the entries `locals` was written here after `since`.
    pub(crate) fn freshness(&self, locals: &[u32], since: u64) -> Freshness {
        if self.last_written <= since {
            return Freshness::Unwritten;
        }
        Freshness::combine(
            locals
                .iter()
                .map(|&local| self.entry_freshness(local, since)),
        )
    }

    /// Whether any of the snapshot's `slots` was written here after `since`.
    pub(crate) fn snapshot_freshness(&self, slots: &[KeyIdx], since: u64) -> Freshness {
        if self.last_written <= since {
            return Freshness::Unwritten;
        }
        Freshness::combine(
            slots
                .iter()
                .filter_map(|slot| self.known.get(slot))
                .map(|&local| self.entry_freshness(local, since)),
        )
    }

    /// The fingerprint of the entry `local` as it stands here, taken by
    /// `fingerprint` once until the entry is written again. A query output is
    /// fingerprinted each time: no write tells that its answer moved.
    fn entry_fingerprint(
        &mut self,
        local: u32,
        snapshot: &ReaderGraph,
        fingerprint: impl FnOnce(FactStateRef<'_>) -> Fingerprint,
    ) -> Fingerprint {
        let at = local as usize;
        let entry = self.entries[at];
        if entry.is_seen() {
            return self.seen[at];
        }
        let seen = fingerprint(match entry.key() {
            WorkerKey::Known(slot) if entry.written == 0 => FactStateRef::Snapshot(slot),
            _ => FactStateRef::Written(self.key(local, snapshot)),
        });
        if !entry.is_query() {
            if self.seen.len() <= at {
                self.seen.resize(self.entries.len(), 0);
            }
            self.seen[at] = seen;
            self.entries[at].flags |= FLAG_SEEN;
        }
        seen
    }

    /// [`Self::entry_fingerprint`] of the key in the snapshot's `slot`.
    fn slot_fingerprint(
        &mut self,
        slot: KeyIdx,
        snapshot: &ReaderGraph,
        fingerprint: impl FnOnce(FactStateRef<'_>) -> Fingerprint,
    ) -> Fingerprint {
        match self.known.get(&slot).copied() {
            Some(local) => self.entry_fingerprint(local, snapshot, fingerprint),
            None => fingerprint(FactStateRef::Snapshot(slot)),
        }
    }

    /// [`Self::entry_fingerprint`] of `key`, whether or not it has an entry.
    fn key_fingerprint(
        &mut self,
        key: &HashedKey,
        snapshot: &ReaderGraph,
        fingerprint: impl FnOnce(FactStateRef<'_>) -> Fingerprint,
    ) -> Fingerprint {
        if let Some(slot) = self.find_slot(snapshot, key) {
            return self.slot_fingerprint(slot, snapshot, fingerprint);
        }
        match self.find_new(key) {
            Some(local) => self.entry_fingerprint(local, snapshot, fingerprint),
            None => fingerprint(FactStateRef::Written(key.key())),
        }
    }

    /// The snapshot slot of the entry `local`, unless its key is new here.
    pub(crate) fn snapshot_slot(&self, local: u32) -> Option<KeyIdx> {
        match self.entries[local as usize].key() {
            WorkerKey::Known(slot) => Some(slot),
            WorkerKey::New(_) => None,
        }
    }

    /// Whether the entry `local` was written here.
    pub(crate) fn written_here_local(&self, local: u32) -> bool {
        self.entries[local as usize].written != 0
    }

    /// Every key written here.
    #[cfg(test)]
    pub(crate) fn written_keys<'a>(
        &'a self,
        snapshot: &'a ReaderGraph,
    ) -> impl Iterator<Item = HashedKey> + 'a {
        let len = if self.last_written == 0 {
            0
        } else {
            self.entries.len() as u32
        };
        (0..len)
            .filter(|local| self.entries[*local as usize].written != 0)
            .map(|local| self.hashed_key(local, snapshot))
            .chain(self.unread_writes.iter().cloned())
    }

    pub(crate) fn key<'a>(&'a self, local: u32, snapshot: &'a ReaderGraph) -> &'a super::FactKey {
        match self.entries[local as usize].key() {
            WorkerKey::Known(slot) => snapshot.key(slot),
            WorkerKey::New(index) => self.new_keys[index as usize].key(),
        }
    }

    fn hashed_key(&self, local: u32, snapshot: &ReaderGraph) -> HashedKey {
        let key = self.key(local, snapshot);
        let stored = self.entries[local as usize].hash;
        HashedKey {
            hash: if stored != 0 {
                stored
            } else {
                HashedKey::hash_fact(key)
            },
            key: key.clone(),
        }
    }

    fn snapshot_taints(
        &self,
        key: WorkerKey,
        stored: &super::FactKey,
        snapshot: &ReaderGraph,
    ) -> bool {
        if !snapshot.keys().has_any_tainted() {
            return false;
        }
        if let WorkerKey::Known(slot) = key
            && snapshot.keys().taints(slot)
        {
            return true;
        }
        let mut base = stored.base();
        while let Some(key) = base {
            let key = HashedKey::new(key);
            if self
                .find_slot(snapshot, &key)
                .is_some_and(|slot| snapshot.keys().taints(slot))
            {
                return true;
            }
            base = key.base();
        }
        false
    }

    fn log(&mut self, evaluation: &mut Evaluation, local: u32, _snapshot: &ReaderGraph) {
        let idx = local as usize;
        let frame_stamp = evaluation.frame_stamp();
        let vis = &mut self.visitation[idx];
        if *vis < frame_stamp {
            let first = *vis < evaluation.stamp;
            *vis = frame_stamp;
            evaluation.log.push(local);
            if first {
                evaluation.read.push(local);
            }
        }
        if self.any_query || self.any_tainted || !self.windows.is_empty() {
            let entry = self.entries[idx];
            if entry.is_query()
                && let Some(frame) = evaluation.frames.last_mut()
            {
                frame.has_query = true;
            }
            if entry.is_tainted() || entry.is_windowed() {
                frames::taint_evaluation(evaluation);
            }
        }
    }

    /// Logs one replayed read at hoisted stamps, returning whether it is a
    /// query read and whether it taints, for the caller to apply in batch.
    fn log_replayed(
        &mut self,
        evaluation: &mut Evaluation,
        local: u32,
        frame_stamp: u64,
        eval_stamp: u64,
    ) -> (bool, bool) {
        let idx = local as usize;
        let vis = &mut self.visitation[idx];
        if *vis < frame_stamp {
            let first = *vis < eval_stamp;
            *vis = frame_stamp;
            evaluation.log.push(local);
            if first {
                evaluation.read.push(local);
            }
        }
        let entry = self.entries[idx];
        (entry.is_query(), entry.is_tainted() || entry.is_windowed())
    }

    /// Replays a non-query slice of `evaluation`'s own log into it. Every
    /// local in `range` was already logged by this evaluation, so
    /// `visitation >= evaluation.stamp` and `evaluation.read` already
    /// contains it.
    pub(super) fn replay_own_log_range_no_query(
        &mut self,
        evaluation: &mut Evaluation,
        range: std::ops::Range<usize>,
        frame_stamp: u64,
    ) {
        let visitation = self.visitation.as_mut_slice();
        if !self.any_tainted && self.windows.is_empty() {
            for at in range {
                let local = evaluation.log[at];
                let vis = &mut visitation[local as usize];
                debug_assert!(!self.entries[local as usize].is_query());
                debug_assert!(*vis >= evaluation.stamp);
                if *vis < frame_stamp {
                    *vis = frame_stamp;
                    evaluation.log.push(local);
                }
            }
            return;
        }
        let entries = self.entries.as_slice();
        let mut tainted = false;
        for at in range {
            let local = evaluation.log[at];
            let idx = local as usize;
            let vis = &mut visitation[idx];
            debug_assert!(!entries[idx].is_query());
            debug_assert!(*vis >= evaluation.stamp);
            if *vis < frame_stamp {
                *vis = frame_stamp;
                evaluation.log.push(local);
            }
            if !tainted {
                let entry = entries[idx];
                if entry.is_tainted() || entry.is_windowed() {
                    tainted = true;
                }
            }
        }
        if tainted {
            frames::taint_evaluation(evaluation);
        }
    }

    /// Replays a slice of non-query reads into `evaluation`, hoisting stamps
    /// and batching taint propagation out of the per-read loop.
    fn replay_reads_no_query(&mut self, evaluation: &mut Evaluation, reads: &[u32]) {
        let frame_stamp = evaluation.frame_stamp();
        let eval_stamp = evaluation.stamp;
        let visitation = self.visitation.as_mut_slice();
        if !self.any_tainted && self.windows.is_empty() {
            for &local in reads {
                let vis = &mut visitation[local as usize];
                debug_assert!(!self.entries[local as usize].is_query());
                if *vis < frame_stamp {
                    let first = *vis < eval_stamp;
                    *vis = frame_stamp;
                    evaluation.log.push(local);
                    if first {
                        evaluation.read.push(local);
                    }
                }
            }
            return;
        }
        let entries = self.entries.as_slice();
        let mut tainted = false;
        for &local in reads {
            let idx = local as usize;
            let vis = &mut visitation[idx];
            debug_assert!(!entries[idx].is_query());
            if *vis < frame_stamp {
                let first = *vis < eval_stamp;
                *vis = frame_stamp;
                evaluation.log.push(local);
                if first {
                    evaluation.read.push(local);
                }
            }
            if !tainted {
                let entry = entries[idx];
                if entry.is_tainted() || entry.is_windowed() {
                    tainted = true;
                }
            }
        }
        if tainted {
            frames::taint_evaluation(evaluation);
        }
    }

    fn is_query(&self, local: u32) -> bool {
        self.entries[local as usize].is_query()
    }

    pub(crate) fn record(
        &mut self,
        evaluation: &mut Evaluation,
        key: HashedKey,
        snapshot: &ReaderGraph,
    ) -> u32 {
        let local = self.intern(key, snapshot);
        self.log(evaluation, local, snapshot);
        local
    }

    pub(crate) fn record_identity(
        &mut self,
        evaluation: &mut Evaluation,
        identity: (u8, u128),
        key: impl FnOnce() -> super::FactKey,
        snapshot: &ReaderGraph,
    ) {
        let read = IdentifiedRead::new(identity, 0);
        let hash = read.hash();
        match self.identity_cache.probe(hash, read.tag, read.identity) {
            worker::IdentityHit::Local(local) => {
                self.log(evaluation, local, snapshot);
                return;
            }
            worker::IdentityHit::Slot(slot) => {
                if snapshot
                    .live_key(slot)
                    .is_some_and(|k| k.matches_identity(identity.0, identity.1))
                {
                    let local = self.known(slot, None, snapshot);
                    self.identity_cache
                        .keep(hash, read.tag, read.identity, slot, local);
                    self.log(evaluation, local, snapshot);
                    return;
                }
            }
            worker::IdentityHit::Miss => {}
        }
        let found = self
            .identified_reads
            .find(hash, |known| known.names_same(&read))
            .map(|known| known.local);
        let local = found.unwrap_or_else(|| {
            let local = self.intern(HashedKey::new(key()), snapshot);
            let read = IdentifiedRead { local, ..read };
            self.identified_reads
                .insert_unique(hash, read, IdentifiedRead::hash);
            if let Some(slot) = self.snapshot_slot(local) {
                self.identity_cache
                    .keep(hash, read.tag, read.identity, slot, local);
            }
            local
        });
        self.log(evaluation, local, snapshot);
    }

    pub(crate) fn record_named(
        &mut self,
        evaluation: &mut Evaluation,
        (tag, owner, name): (u8, u128, Option<&str>),
        key: impl FnOnce() -> super::FactKey,
        snapshot: &ReaderGraph,
    ) {
        let hash = super::named_read_hash(tag, owner, name);
        match self.named_cache.probe(snapshot, hash, tag, owner, name) {
            worker::IdentityHit::Local(local) => {
                self.log(evaluation, local, snapshot);
                return;
            }
            worker::IdentityHit::Slot(slot) => {
                let local = self.known(slot, None, snapshot);
                self.named_cache.keep(hash, slot, local);
                self.log(evaluation, local, snapshot);
                return;
            }
            worker::IdentityHit::Miss => {}
        }
        let found = self
            .named_reads
            .find(hash, |read| read.names(tag, owner, name))
            .map(|read| read.slot);
        let local = found.unwrap_or_else(|| {
            let local = self.intern(HashedKey::new(key()), snapshot);
            let read = NamedRead::new(tag, owner, name, local);
            self.named_reads.insert_unique(hash, read, NamedRead::hash);
            if let Some(slot) = self.snapshot_slot(local) {
                self.named_cache.keep(hash, slot, local);
            }
            local
        });
        self.log(evaluation, local, snapshot);
    }

    pub(crate) fn record_known(
        &mut self,
        evaluation: &mut Evaluation,
        slot: KeyIdx,
        snapshot: &ReaderGraph,
    ) -> Option<u32> {
        let local = match self.known.get(&slot) {
            Some(local) => *local,
            None => {
                snapshot.live_key(slot)?;
                self.known(slot, None, snapshot)
            }
        };
        self.log(evaluation, local, snapshot);
        Some(local)
    }

    /// Takes what the barrier needs, without the lookups `self` needed only
    /// while it recorded.
    pub(crate) fn seal(&mut self) -> SealedKeys {
        let mut entries = Vec::with_capacity(self.entries.len());
        entries.extend(self.entries.iter().map(|entry| match entry.key() {
            WorkerKey::Known(slot) => slot,
            WorkerKey::New(_) => KeyIdx::MAX,
        }));
        let written = if self.last_written == 0 {
            Vec::new()
        } else {
            (0..self.entries.len() as u32)
                .filter(|local| self.written_here_local(*local))
                .collect()
        };
        SealedKeys {
            entries,
            new_keys: std::mem::take(&mut self.new_keys),
            written: WrittenKeys {
                entries: written,
                unread: std::mem::take(&mut self.unread_writes),
            },
        }
    }

    pub(crate) fn canonical_slots(
        mut self,
        table: &mut KeyTable,
        stamp: u64,
    ) -> Option<Vec<KeyIdx>> {
        let mut sealed = self.seal();
        if !sealed.known_live(table) {
            return None;
        }
        let new_slots = sealed.intern_new(table, stamp);
        Some(sealed.into_slots(&new_slots))
    }

    pub(crate) fn canonicalise(
        self,
        mut evaluation: Evaluation,
        table: &mut KeyTable,
    ) -> Option<Evaluation> {
        let slots = self.canonical_slots(table, evaluation.stamp)?;
        remap(&mut evaluation, &slots);
        Some(evaluation)
    }
}

/// Rewrites the entries `evaluation` recorded as the slots they canonicalise
/// to.
fn remap_ended(ended: &mut super::EndedEvaluation, slots: &[KeyIdx]) {
    debug_assert!(
        ended.rare.as_ref().is_none_or(|rare| rare.reads.is_empty()),
        "worker reads bypassed its registry"
    );
    for guess in ended.rare.iter_mut().flat_map(|rare| &mut rare.guesses) {
        for slot in &mut guess.reads {
            *slot = slots[*slot as usize];
        }
    }
    if let Some(log_handle) = &ended.log_handle
        && Arc::strong_count(log_handle) > 1
    {
        for slot in &mut ended.log {
            *slot = slots[*slot as usize];
        }
        log_handle.freeze_window(std::mem::take(&mut ended.log), ended.log_len);
    } else {
        ended.log = Vec::new();
    }
}

fn remap(evaluation: &mut Evaluation, slots: &[KeyIdx]) {
    assert!(
        evaluation.frames.is_empty(),
        "worker publication with open frames"
    );
    assert!(
        evaluation.reads.is_empty() && evaluation.viewed.is_none(),
        "worker reads bypassed its registry"
    );
    for slot in &mut evaluation.log {
        *slot = slots[*slot as usize];
    }
    for slot in &mut evaluation.read {
        *slot = slots[*slot as usize];
    }
    for slot in evaluation.read_identities.values_mut() {
        if *slot != KeyIdx::MAX {
            *slot = slots[*slot as usize];
        }
    }
    for read in evaluation.named_reads.iter_mut() {
        if read.slot != KeyIdx::MAX {
            read.slot = slots[read.slot as usize];
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::{self as derivation, DerivationId, DerivationKind, FactKey, new_stamp};
    use super::*;
    use crate::FileId;
    use rowan::TextSize;

    fn key(file: u32) -> HashedKey {
        HashedKey::new(FactKey::GmodRealm(FileId::new(file)))
    }

    fn evaluation() -> Evaluation {
        let _recording = derivation::begin(DerivationId::workspace(DerivationKind::ValidGuards));
        derivation::suspend()
    }

    #[test]
    fn parallel_transport_frame_visitation_matches_canonical_logging_with_unrelated_stamps() {
        let mut graph = ReaderGraph::default();
        for file in 1..=3 {
            graph.intern_read(key(file));
        }
        let mut reference = graph.keys().clone();
        let mut keys = WorkerKeys::default();
        let mut reference_log = Vec::new();
        let mut reference_reads = Vec::new();
        derivation::lend_keys(KeyTable::default());
        let _recording = derivation::begin(DerivationId::workspace(DerivationKind::ValidGuards));
        let mut read = |file| {
            derivation::RECORDER.with(|r| {
                let mut current = r.current.borrow_mut();
                let evaluation = current.as_mut().unwrap();
                let local = keys.record(evaluation, key(file), &graph);
                let slot = reference.find(&key(file)).unwrap();
                if let (Some(first), _) =
                    reference.log(slot, evaluation.frame_stamp(), evaluation.stamp)
                {
                    reference_log.push(local);
                    if first {
                        reference_reads.push(local);
                    }
                }
            });
        };
        read(1);
        read(1);
        let outer = derivation::open_frame().unwrap();
        read(1);
        std::thread::spawn(|| {
            for _ in 0..32 {
                new_stamp();
            }
        })
        .join()
        .unwrap();
        read(1);
        let child = derivation::open_frame().unwrap();
        read(1);
        read(2);
        read(2);
        derivation::close_frame(child, 0).unwrap();
        read(1);
        read(2);
        let sibling = derivation::open_frame().unwrap();
        read(1);
        read(2);
        derivation::close_frame(sibling, 0).unwrap();
        derivation::close_frame(outer, 0).unwrap();
        read(1);
        read(2);
        read(3);
        read(3);
        let evaluation = derivation::end();
        derivation::take_keys();
        assert_eq!(evaluation.log, reference_log);
        assert_eq!(evaluation.read, reference_reads);
        assert_eq!(evaluation.log, vec![0, 0, 0, 1, 0, 1, 2]);
        assert_eq!(evaluation.read, vec![0, 1, 2]);
    }

    #[test]
    fn parallel_transport_quarantine_preserves_old_free_slots_and_retirement_stamps() {
        let mut graph = ReaderGraph::default();
        let old = graph.intern_read(key(1));
        let available = graph.intern_read(key(2));
        graph.release_keys(vec![available]);
        let guard = graph.quarantine_releases();
        let worker_stamp = new_stamp();
        assert!(worker_stamp > guard.started());
        graph.release_keys(vec![old]);
        assert!(graph.keys().live_key(old).is_none());
        assert_eq!(graph.intern_read(key(3)), available);
        assert_ne!(graph.intern_read(key(4)), old);
        let mut table = graph.lend_keys();
        guard.finish(&mut table);
        let reused = table.intern_read(key(5), new_stamp());
        assert_eq!(reused, old);
        assert!(table.written_after(worker_stamp));
        graph.restore_keys(table);
    }

    #[test]
    fn parallel_transport_quarantine_releases_on_unwind_after_table_lending() {
        let mut graph = ReaderGraph::default();
        let slot = graph.intern_read(key(1));
        let guard = graph.quarantine_releases();
        graph.release_keys(vec![slot]);
        let mut table = graph.lend_keys();
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _guard = guard;
            panic!("abort epoch");
        }));
        assert!(result.is_err());
        assert_eq!(table.intern_read(key(2), new_stamp()), slot);
        graph.restore_keys(table);
    }

    #[test]
    fn parallel_transport_registry_is_sparse_and_retired_known_reads_fail() {
        assert_eq!(size_of::<WorkerKey>(), 8);
        let mut graph = ReaderGraph::default();
        let global = graph.intern_read(key(1));
        let guard = graph.quarantine_releases();
        let mut evaluation = evaluation();
        let mut keys = WorkerKeys::default();
        let known = keys.record(&mut evaluation, key(1), &graph);
        let new = keys.record(&mut evaluation, key(9), &graph);
        assert_eq!(keys.record(&mut evaluation, key(9), &graph), new);
        assert_eq!(keys.entries.len(), 2);
        assert_eq!(keys.new_keys.len(), 1);
        assert_eq!(keys.entries[known as usize].key(), WorkerKey::Known(global));
        assert_eq!(evaluation.log, vec![known, new]);
        graph.release_keys(vec![global]);
        assert_ne!(graph.intern_read(key(2)), global);
        let mut table = graph.lend_keys();
        assert!(keys.canonicalise(evaluation, &mut table).is_none());
        guard.finish(&mut table);
        graph.restore_keys(table);
    }

    #[test]
    fn parallel_transport_new_projected_reads_taint_for_held_and_windowed_bases() {
        for held in [false, true] {
            let mut graph = ReaderGraph::default();
            graph.intern_read(key(1));
            if held {
                graph.hold_windows([&key(1)]);
            } else {
                let mut table = graph.lend_keys();
                table.open_window(&key(1), new_stamp());
                graph.restore_keys(table);
            }
            derivation::lend_keys(KeyTable::default());
            let _recording =
                derivation::begin(DerivationId::workspace(DerivationKind::ValidGuards));
            let frame = derivation::open_frame().unwrap();
            let mut evaluation = derivation::suspend();
            let table = derivation::take_keys();
            let mut keys = WorkerKeys::default();
            let child = HashedKey::new(FactKey::GmodRealmAt(FileId::new(1), TextSize::new(5)));
            keys.record(&mut evaluation, child, &graph);
            assert_eq!(keys.new_keys.len(), 1);
            derivation::lend_keys(table);
            let _recording = derivation::resume(evaluation);
            assert!(derivation::close_frame(frame, 0).is_none());
            derivation::end();
            derivation::take_keys();
        }
    }

    #[test]
    fn parallel_transport_cached_taint_covers_known_new_and_inherited_flags() {
        for held in [false, true] {
            for known in [false, true] {
                for inherited in [false, true] {
                    let mut graph = ReaderGraph::default();
                    let child =
                        HashedKey::new(FactKey::GmodRealmAt(FileId::new(1), TextSize::new(5)));
                    let flagged = if inherited { key(1) } else { child.clone() };
                    graph.intern_read(flagged.clone());
                    if held {
                        graph.hold_windows([&flagged]);
                    } else {
                        let mut table = graph.lend_keys();
                        table.open_window(&flagged, new_stamp());
                        graph.restore_keys(table);
                    }
                    if known {
                        graph.intern_read(child.clone());
                    }
                    let guard = graph.quarantine_releases();
                    derivation::lend_keys(KeyTable::default());
                    let _recording =
                        derivation::begin(DerivationId::workspace(DerivationKind::ValidGuards));
                    let mut keys = WorkerKeys::default();
                    let frame = derivation::open_frame().unwrap();
                    let local = derivation::RECORDER.with(|r| {
                        keys.record(
                            r.current.borrow_mut().as_mut().unwrap(),
                            child.clone(),
                            &graph,
                        )
                    });
                    assert!(keys.entries[local as usize].is_tainted());
                    assert!(derivation::close_frame(frame, 0).is_none());
                    let frame = derivation::open_frame().unwrap();
                    derivation::RECORDER.with(|r| {
                        let mut current = r.current.borrow_mut();
                        let evaluation = current.as_mut().unwrap();
                        keys.log(evaluation, local, &graph);
                        assert_eq!(keys.record(evaluation, child.clone(), &graph), local);
                    });
                    assert!(derivation::close_frame(frame, 0).is_none());
                    assert_eq!(keys.entries.len(), 1);
                    assert!(keys.entries[local as usize].is_tainted());
                    let evaluation = derivation::suspend();
                    assert_eq!(evaluation.log, vec![local, local]);
                    derivation::take_keys();
                    let mut table = graph.lend_keys();
                    guard.finish(&mut table);
                    graph.restore_keys(table);
                }
            }
        }
        let graph = ReaderGraph::default();
        let mut evaluation = evaluation();
        let mut keys = WorkerKeys::default();
        let local = keys.record(&mut evaluation, key(1), &graph);
        keys.log(&mut evaluation, local, &graph);
        assert!(!keys.entries[local as usize].is_tainted());
        assert_eq!(evaluation.log, vec![local]);
    }

    #[test]
    fn parallel_transport_canonicalisation_preserves_nested_ranges_and_late_apply_reads() {
        let mut graph = ReaderGraph::default();
        graph.intern_read(key(99));
        let global = graph.intern_read(key(1));
        let guard = graph.quarantine_releases();
        derivation::lend_keys(KeyTable::default());
        let _recording = derivation::begin(DerivationId::workspace(DerivationKind::ValidGuards));
        let outer = derivation::open_frame().unwrap();
        let mut keys = WorkerKeys::default();
        let known = derivation::RECORDER
            .with(|r| keys.record(r.current.borrow_mut().as_mut().unwrap(), key(1), &graph));
        let inner = derivation::open_frame().unwrap();
        let new = derivation::RECORDER.with(|r| {
            let mut current = r.current.borrow_mut();
            let evaluation = current.as_mut().unwrap();
            keys.record_known(evaluation, global, &graph).unwrap();
            keys.record(evaluation, key(2), &graph)
        });
        let inner_proof = derivation::close_frame(inner, 0).unwrap();
        let outer_proof = derivation::close_frame(outer, 0).unwrap();
        let mut evaluation = derivation::suspend();
        assert_eq!(evaluation.log, vec![known, known, new]);
        evaluation.read_identities.insert((1, 7), known);
        evaluation.named_reads.insert_unique(
            0,
            derivation::NamedRead {
                tag: 1,
                owner: 7,
                name: None,
                slot: new,
            },
            |_| 0,
        );
        derivation::take_keys();
        let mut table = graph.lend_keys();
        let evaluation = keys.canonicalise(evaluation, &mut table).unwrap();
        let new_global = table.find(&key(2)).unwrap();
        assert_ne!(known, global);
        assert_eq!(evaluation.log, vec![global, global, new_global]);
        assert_eq!(evaluation.read_identities[&(1, 7)], global);
        assert_eq!(
            evaluation.named_reads.iter().next().unwrap().slot,
            new_global
        );
        derivation::lend_keys(table);
        let _recording = derivation::resume(evaluation);
        assert_eq!(
            derivation::reuse(&inner_proof, 0, &[], None),
            derivation::Reuse::Held
        );
        let late = derivation::open_frame().unwrap();
        derivation::note_read(|| key(3).key().clone());
        let late_proof = derivation::close_frame(late, 0).unwrap();
        derivation::end();
        let _recording = derivation::begin(DerivationId::workspace(DerivationKind::GmodLoad));
        assert_eq!(
            derivation::reuse(&outer_proof, 0, &[], None),
            derivation::Reuse::Held
        );
        assert_eq!(
            derivation::reuse(&late_proof, 0, &[], None),
            derivation::Reuse::Held
        );
        let reads = derivation::end().into_recorded().1;
        let mut table = derivation::take_keys();
        let late_global = table.find(&key(3)).unwrap();
        assert_eq!(reads, vec![global, new_global, late_global]);
        guard.finish(&mut table);
        graph.restore_keys(table);
    }

    #[test]
    fn remap_preserves_absent_read_sentinels() {
        let mut eval = evaluation();
        eval.read_identities.insert((2, 99), KeyIdx::MAX);
        eval.named_reads.insert_unique(
            0,
            derivation::NamedRead {
                tag: 2,
                owner: 99,
                name: None,
                slot: KeyIdx::MAX,
            },
            |_| 0,
        );
        remap(&mut eval, &[0, 1]);
        assert_eq!(eval.read_identities[&(2, 99)], KeyIdx::MAX);
        assert_eq!(eval.named_reads.iter().next().unwrap().slot, KeyIdx::MAX);
    }
}
