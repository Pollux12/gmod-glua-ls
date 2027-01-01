//! The derivation engine: evaluates dirty derivations until every stored
//! derived fact agrees with the facts its producer read.
//!
//! A derivation is evaluated together with its co-producers — every
//! derivation that stored a value under one of the same primary keys. Their
//! keys are reset to the source layer first and the group re-runs in canonical
//! order, so a key several derivations write always holds what a cold build's
//! canonical order would leave there. Each evaluation records what it read;
//! a reader whose recorded fingerprint of a touched key no longer matches is
//! queued, and re-checked when reached, so a key that moved and moved back (a
//! burst, a transient) costs nothing. Cold builds and incremental operations
//! both end here, so they cannot disagree about a fact.
//!
//! The worklist runs in rounds. A round takes ranks in order, so a producer
//! runs before the readers that rank after it, and within a rank runs every
//! changed derivation before re-checking any reader: statements read each
//! other in both directions, and a reader checked once after the rank's new
//! work has run is checked once, not after each writer. A reader that comes
//! before the derivation that queued it in the round's order (a back edge)
//! waits for the next round, which re-checks it once however many later
//! producers moved it.
//!
//! A re-analysis settles the re-analysed files first. Until their derivations
//! settle through every stage, a reader in another file only waits: what it
//! would re-check is still being rebuilt, and most of it comes back as it was.
//! Once they settle, the readers whose reads still moved run at the stage the
//! run reached, like any other work.
//!
//! A run can advance in slices: it stops between two evaluations and picks up
//! where it stopped, so readers can use the index in between.
//!
//! Statements on a loop read, through one another, what each writes. Settled
//! from nothing, a loop holds what the facts it reads from outside support.
//! Once it holds values, a member that runs again reads them back from the
//! others, so a value an outside fact stops supporting stays: a loop that
//! settled before some outside fact it read did, in a cold build as in an
//! update, keeps what that fact supported on the way. Before the run ends,
//! once no source layer is left to rebuild, each loop a fact from outside
//! moved under since it last settled is cleared and settles again from the
//! first stage, until none is: what a loop holds is a function of what it
//! reads, not of the order it read it in. A loop downstream of another
//! through the kinds loops close through waits for it to settle; loops
//! joined only through other kinds are cleared together, and one that a
//! loop cleared as late or later reaches through what moved since settled
//! on what that one held on the way, so it is cleared again once a fact
//! from outside moved under it. A loop among the work a settled focus or
//! loop leaves waiting is cleared before that work is released when no
//! other waiting work lies upstream of it: run first, its members would only
//! settle on what it held, and so would everything downstream of it, before
//! it is cleared.
//!
//! A run settles in stages (see [`derivation::AnalysisStage`]). Some reads
//! only have a final answer once nothing can add a fact any more: a field no
//! writer declared yet, a member slot one of whose writers is still untyped.
//! Until the stage that answers them they read as not landed, and the reader
//! records the rule it waited on. At quiescence the run moves to the next
//! stage and re-evaluates exactly the readers of the rules that stage starts
//! to hold, so what they conclude is no longer a question of which derivation
//! happened to run first.

use std::cell::LazyCell;
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Deref;
use std::sync::Arc;

use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

use crate::DbIndex;
use crate::db_index::cow_shards::drop_apart;
use crate::db_index::derivation::{
    self, AnalysisStage, DerivationId, DerivationKind, FactKey, HashedKey, OnDrop, StageRule,
};
use crate::par;
use crate::vfs::Standing;

/// Why a derivation is on the worklist.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Reason {
    /// Its site is new or its outputs were dropped: always evaluated.
    Changed,
    /// A fact it read may have changed: evaluated only if one did.
    Read,
}

/// The order a round takes files in within a rank. A file's derivations
/// always run in source order, and co-producers in canonical order; only
/// which file goes first varies. The settled result must not depend on it.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum Schedule {
    /// Files in file-id order.
    #[default]
    Canonical,
    /// Files in reverse file-id order.
    Reversed,
    /// Files in an order fixed by the seed.
    Shuffled(u64),
    /// Files in file-id order, and a reader queued by an evaluation waits for
    /// the next round instead of running again in this one.
    Deferred,
}

impl Schedule {
    fn file_key(self, file_id: crate::FileId) -> u64 {
        match self {
            Self::Canonical | Self::Deferred => u64::from(file_id.id),
            Self::Reversed => u64::MAX - u64::from(file_id.id),
            Self::Shuffled(seed) => {
                use std::hash::BuildHasher;
                rustc_hash::FxBuildHasher.hash_one((seed, file_id.id))
            }
        }
    }
}

/// How far one call of [`Engine::run`] goes before it stops, settled or not.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Slice {
    /// Until the run settles.
    Whole,
    /// Until this many more derivations were evaluated.
    Evaluations(usize),
    /// Until this instant.
    Until(std::time::Instant),
}

impl Slice {
    /// What is left of the slice after `evaluated` evaluations in it.
    pub(crate) fn remaining(self, evaluated: usize) -> Self {
        match self {
            Self::Evaluations(limit) => Self::Evaluations(limit.saturating_sub(evaluated)),
            _ => self,
        }
    }

    /// Whether the run hands back between slices.
    fn yields(self) -> bool {
        !matches!(self, Self::Whole)
    }

    /// Whether the slice is over after `evaluated` evaluations in it.
    fn over(self, evaluated: usize) -> bool {
        match self {
            Self::Whole => false,
            Self::Evaluations(limit) => evaluated >= limit,
            Self::Until(deadline) => std::time::Instant::now() >= deadline,
        }
    }
}

/// How many entries of a collection of derivations each file has.
#[derive(Default)]
struct FileCounts(FxHashMap<crate::FileId, usize>);

impl FileCounts {
    fn add(&mut self, file_id: crate::FileId) {
        self.add_n(file_id, 1);
    }

    fn add_n(&mut self, file_id: crate::FileId, n: usize) {
        *self.0.entry(file_id).or_default() += n;
    }

    fn sub(&mut self, file_id: crate::FileId) {
        self.sub_n(file_id, 1);
    }

    fn sub_n(&mut self, file_id: crate::FileId, n: usize) {
        if let std::collections::hash_map::Entry::Occupied(mut count) = self.0.entry(file_id) {
            *count.get_mut() -= n;
            if *count.get() == 0 {
                count.remove();
            }
        }
    }

    fn contains(&self, file_id: crate::FileId) -> bool {
        self.0.contains_key(&file_id)
    }
}

/// Derivations set aside with why each was queued, by id.
#[derive(Default)]
struct Parked {
    entries: BTreeMap<DerivationId, Reason>,
    files: FileCounts,
}

impl Parked {
    /// Parks `id`; a changed entry stays changed.
    fn park(&mut self, id: DerivationId, reason: Reason) {
        match self.entries.entry(id) {
            std::collections::btree_map::Entry::Vacant(entry) => {
                entry.insert(reason);
                self.files.add(id.file_id);
            }
            std::collections::btree_map::Entry::Occupied(mut entry) => {
                let parked = entry.get_mut();
                *parked = (*parked).min(reason);
            }
        }
    }

    fn remove(&mut self, id: &DerivationId) -> Option<Reason> {
        let reason = self.entries.remove(id)?;
        self.files.sub(id.file_id);
        Some(reason)
    }

    #[cfg(test)]
    fn get(&self, id: &DerivationId) -> Option<&Reason> {
        self.entries.get(id)
    }

    /// Takes out every entry `take` accepts, in id order.
    fn extract_if(
        &mut self,
        mut take: impl FnMut(&DerivationId) -> bool,
    ) -> Vec<(DerivationId, Reason)> {
        let taken = self
            .entries
            .extract_if(.., |id, _| take(id))
            .collect::<Vec<_>>();
        for (id, _) in &taken {
            self.files.sub(id.file_id);
        }
        taken
    }

    /// Takes out every entry, in id order.
    fn take(&mut self) -> BTreeMap<DerivationId, Reason> {
        self.files = FileCounts::default();
        std::mem::take(&mut self.entries)
    }

    fn holds_file(&self, file_id: crate::FileId) -> bool {
        self.files.contains(file_id)
    }
}

/// The entries of one file queued at one rank for one reason, by the place a
/// round takes them at.
type RunKey = (u8, Reason, u64, crate::FileId);

/// Queued derivations in the order a round takes them.
#[derive(Default)]
struct Queue {
    schedule: Schedule,
    file_tiers: Option<Arc<[u8]>>,
    /// No run is empty, and a derivation is in one run at most.
    runs: BTreeMap<RunKey, BTreeSet<DerivationId>>,
    files: FileCounts,
}

impl Queue {
    fn new(schedule: Schedule) -> Self {
        Self::with_tiers(schedule, None)
    }

    fn with_tiers(schedule: Schedule, file_tiers: Option<Arc<[u8]>>) -> Self {
        Self {
            schedule,
            file_tiers,
            ..Self::default()
        }
    }

    fn file_key(&self, file_id: crate::FileId) -> u64 {
        match self.schedule {
            Schedule::Canonical | Schedule::Deferred => {
                if let Some(tiers) = self.file_tiers.as_deref() {
                    let tier = tiers.get(file_id.id as usize).copied().unwrap_or(5);
                    ((tier as u64) << 56) | u64::from(file_id.id)
                } else {
                    u64::from(file_id.id)
                }
            }
            Schedule::Reversed | Schedule::Shuffled(_) => self.schedule.file_key(file_id),
        }
    }

    fn entry(&self, id: DerivationId, reason: Reason) -> (u8, Reason, u64, DerivationId) {
        (id.kind.rank(), reason, self.file_key(id.file_id), id)
    }

    fn run_key(&self, id: DerivationId, reason: Reason) -> RunKey {
        (
            id.kind.rank(),
            reason,
            self.file_key(id.file_id),
            id.file_id,
        )
    }

    /// Queues `id`; a changed entry stays changed.
    fn insert(&mut self, id: DerivationId, reason: Reason) {
        let changed = self.run_key(id, Reason::Changed);
        let read = self.run_key(id, Reason::Read);
        let queued = match reason {
            Reason::Changed => {
                self.runs.entry(changed).or_default().insert(id) && !self.take_from(read, id)
            }
            Reason::Read => {
                !self.runs.get(&changed).is_some_and(|run| run.contains(&id))
                    && self.runs.entry(read).or_default().insert(id)
            }
        };
        if queued {
            self.files.add(id.file_id);
        }
    }

    /// Takes `id` out of the run at `key`. Returns whether it held it.
    fn take_from(&mut self, key: RunKey, id: DerivationId) -> bool {
        let std::collections::btree_map::Entry::Occupied(mut run) = self.runs.entry(key) else {
            return false;
        };
        let held = run.get_mut().remove(&id);
        if run.get().is_empty() {
            run.remove();
        }
        held
    }

    /// [`Self::insert`] for each of `entries`, neighbours of one run added to
    /// it at once.
    fn insert_all(&mut self, entries: impl IntoIterator<Item = (DerivationId, Reason)>) {
        let mut gathering = None;
        let mut ids = Vec::new();
        for (id, reason) in entries {
            let key = self.run_key(id, reason);
            if let Some(gathered) = gathering.replace(key)
                && gathered != key
            {
                self.insert_run(gathered, &mut ids);
            }
            ids.push(id);
        }
        if let Some(gathered) = gathering {
            self.insert_run(gathered, &mut ids);
        }
    }

    /// Queues `ids`, which belong in the run at `key`, emptying it.
    fn insert_run(&mut self, key: RunKey, ids: &mut Vec<DerivationId>) {
        let (rank, reason, _, file_id) = key;
        if self.has_file_at(rank, file_id) {
            for id in ids.drain(..) {
                self.insert(id, reason);
            }
            return;
        }
        let run = ids.drain(..).collect::<BTreeSet<_>>();
        self.files.add_n(file_id, run.len());
        self.runs.insert(key, run);
    }

    fn remove(&mut self, id: DerivationId) {
        if !self.files.contains(id.file_id) {
            return;
        }
        if [Reason::Changed, Reason::Read]
            .into_iter()
            .any(|reason| self.take_from(self.run_key(id, reason), id))
        {
            self.files.sub(id.file_id);
        }
    }

    fn pop_first(&mut self) -> Option<(DerivationId, Reason)> {
        let mut run = self.runs.first_entry()?;
        let (_, reason, ..) = *run.key();
        let id = run.get_mut().pop_first()?;
        if run.get().is_empty() {
            run.remove();
        }
        self.files.sub(id.file_id);
        Some((id, reason))
    }

    /// Pops the first entry if it is of `kind`.
    fn pop_first_of(&mut self, kind: DerivationKind) -> Option<(DerivationId, Reason)> {
        let (_, run) = self.runs.first_key_value()?;
        if run.first()?.kind != kind {
            return None;
        }
        self.pop_first()
    }

    fn is_empty(&self) -> bool {
        self.runs.is_empty()
    }

    fn len(&self) -> usize {
        self.runs.values().map(BTreeSet::len).sum()
    }

    /// The rank of the first queued entry.
    fn first_rank(&self) -> Option<u8> {
        self.runs.first_key_value().map(|((rank, ..), _)| *rank)
    }

    /// Whether `file_id` has any queued entry at `rank`.
    fn has_file_at(&self, rank: u8, file_id: crate::FileId) -> bool {
        let file_key = self.file_key(file_id);
        [Reason::Changed, Reason::Read]
            .into_iter()
            .any(|reason| self.runs.contains_key(&(rank, reason, file_key, file_id)))
    }

    /// The rank and file of the first queued entry.
    fn peek_first_rank_and_file(&self) -> Option<(u8, crate::FileId)> {
        self.runs
            .first_key_value()
            .map(|(&(rank, _, _, file_id), _)| (rank, file_id))
    }

    /// Whether `rank` has a single real file with enough entries to shard
    /// across worker tasks.
    fn can_shard_single_file(&self, rank: u8, serial_files: &FxHashSet<crate::FileId>) -> bool {
        let Some((threshold, _)) = shard_min_for_rank(rank) else {
            return false;
        };
        let mut count_by_file: FxHashMap<crate::FileId, usize> = FxHashMap::default();
        for reason in [Reason::Changed, Reason::Read] {
            for ((.., file_id), ids) in self.runs_at(rank, reason) {
                if *file_id == crate::FileId::VIRTUAL || serial_files.contains(file_id) {
                    continue;
                }
                let total = count_by_file.entry(*file_id).or_default();
                *total += ids.len();
                if *total > threshold {
                    return true;
                }
            }
        }
        false
    }

    /// Whether the entries at `rank` belong to more than one file besides
    /// the workspace's.
    fn spans_files(&self, rank: u8) -> bool {
        let mut files = [Reason::Changed, Reason::Read]
            .into_iter()
            .flat_map(|reason| self.runs_at(rank, reason))
            .map(|((.., file_id), _)| *file_id)
            .filter(|file_id| *file_id != crate::FileId::VIRTUAL);
        files
            .next()
            .is_some_and(|first| files.any(|file_id| file_id != first))
    }

    /// The runs queued at `rank` for `reason`, in order.
    fn runs_at(
        &self,
        rank: u8,
        reason: Reason,
    ) -> impl Iterator<Item = (&RunKey, &BTreeSet<DerivationId>)> {
        self.runs
            .range((rank, reason, 0, crate::FileId::new(0))..)
            .take_while(move |((run_rank, run_reason, ..), _)| {
                *run_rank == rank && *run_reason == reason
            })
    }

    /// Takes out every entry at `rank`, file by file in the order a round
    /// takes the files, each file's as [`Self::take_file_at`] takes them.
    fn take_rank(&mut self, rank: u8) -> Vec<(crate::FileId, Vec<(DerivationId, Reason)>)> {
        use std::ops::Bound;
        let first = crate::FileId::new(0);
        let from = Bound::Included((rank, Reason::Changed, 0, first));
        let to = rank.checked_add(1).map_or(Bound::Unbounded, |next| {
            Bound::Excluded((next, Reason::Changed, 0, first))
        });
        let taken = self.runs.extract_if((from, to), |_, _| true).collect();
        self.by_file(taken)
    }

    /// [`Self::take_rank`] bounded to the files, in order, whose entries come
    /// to `entries`, with the file that reaches it whole; the workspace's
    /// entries stay queued until the rank's last files are taken. Also returns
    /// the exclusive `file_key` boundary taken (`None` when every real file at
    /// `rank` was taken).
    fn take_rank_bounded(
        &mut self,
        rank: u8,
        entries: usize,
        max_files: usize,
    ) -> (
        Vec<(crate::FileId, Vec<(DerivationId, Reason)>)>,
        Option<u64>,
    ) {
        let Some(cut) = self.rank_cut(rank, entries, max_files) else {
            return (self.take_rank(rank), None);
        };
        let first = crate::FileId::new(0);
        let mut taken = Vec::new();
        for reason in [Reason::Changed, Reason::Read] {
            let range = (rank, reason, 0, first)..(rank, reason, cut, first);
            taken.extend(
                self.runs
                    .extract_if(range, |(.., file_id), _| *file_id != crate::FileId::VIRTUAL),
            );
        }
        (self.by_file(taken), Some(cut))
    }

    /// The entries of the runs `taken` out, file by file in the order a round
    /// takes the files.
    fn by_file(
        &mut self,
        mut taken: Vec<(RunKey, BTreeSet<DerivationId>)>,
    ) -> Vec<(crate::FileId, Vec<(DerivationId, Reason)>)> {
        taken.sort_unstable_by_key(|((_, reason, file_key, file_id), _)| {
            (*file_key, *file_id, *reason)
        });
        let mut files = Vec::<(crate::FileId, Vec<(DerivationId, Reason)>)>::new();
        for ((_, reason, _, file_id), run) in taken {
            self.files.sub_n(file_id, run.len());
            let entries = run.into_iter().map(|id| (id, reason));
            match files.last_mut() {
                Some((last, taken)) if *last == file_id => taken.extend(entries),
                _ => files.push((file_id, entries.collect())),
            }
        }
        files
    }

    /// The file key [`Self::take_rank_bounded`] stops before: that of the
    /// first file after those, in order, whose entries come to `entries`.
    /// `None` when the rank's files come to no more.
    fn rank_cut(&self, rank: u8, entries: usize, max_files: usize) -> Option<u64> {
        let runs = |reason| {
            self.runs_at(rank, reason)
                .filter(|((.., file_id), _)| *file_id != crate::FileId::VIRTUAL)
                .map(|((_, _, file_key, _), run)| (*file_key, run.len()))
                .peekable()
        };
        let (mut changed, mut read) = (runs(Reason::Changed), runs(Reason::Read));
        let mut count = 0;
        let mut files = 0;
        let mut current = None;
        loop {
            let (file_key, len) = match (changed.peek(), read.peek()) {
                (Some((a, _)), Some((b, _))) if a <= b => changed.next(),
                (Some(_), Some(_)) | (None, Some(_)) => read.next(),
                (Some(_), None) => changed.next(),
                (None, None) => return None,
            }?;
            if current != Some(file_key) {
                if count >= entries || files >= max_files {
                    return Some(file_key);
                }
                current = Some(file_key);
                files += 1;
            }
            count += len;
        }
    }

    /// Takes out every entry of `file_id` at `rank`.
    fn take_file_at(&mut self, rank: u8, file_id: crate::FileId) -> Vec<(DerivationId, Reason)> {
        let file_key = self.file_key(file_id);
        let mut taken = Vec::new();
        for reason in [Reason::Changed, Reason::Read] {
            if let Some(run) = self.runs.remove(&(rank, reason, file_key, file_id)) {
                self.files.sub_n(file_id, run.len());
                taken.extend(run.into_iter().map(|id| (id, reason)));
            }
        }
        taken
    }

    /// Takes out every entry of the files `take` accepts.
    fn take_files(
        &mut self,
        mut take: impl FnMut(crate::FileId) -> bool,
    ) -> Vec<(DerivationId, Reason)> {
        let mut taken = Vec::new();
        for ((_, reason, _, file_id), run) in
            self.runs.extract_if(.., |(.., file_id), _| take(*file_id))
        {
            self.files.sub_n(file_id, run.len());
            taken.extend(run.into_iter().map(|id| (id, reason)));
        }
        taken
    }

    #[cfg(test)]
    fn files(&self) -> impl Iterator<Item = crate::FileId> + '_ {
        self.runs.values().flatten().map(|id| id.file_id)
    }

    fn holds_file(&self, file_id: crate::FileId) -> bool {
        self.files.contains(file_id)
    }
}

/// How the engine evaluates a derivation.
pub(crate) trait Recipe: Sync {
    fn evaluate(&self, db: &mut DbIndex, id: DerivationId);

    /// Whether a derivation of `kind` splits into a read-only [`Self::compute`]
    /// that reads nothing another derivation of `kind` writes, and an
    /// [`Self::apply`] of its result. Such derivations queued together compute
    /// concurrently.
    fn splits(&self, kind: DerivationKind) -> bool;

    fn compute(&self, db: &DbIndex, id: DerivationId) -> Box<dyn std::any::Any + Send>;

    fn apply(&self, db: &mut DbIndex, id: DerivationId, computed: Box<dyn std::any::Any + Send>);

    /// Finishes what the applies since the last call left to settle off the
    /// ordered publish.
    fn settle(&self) {}

    /// Drops a worker result [`Self::apply`] will not publish.
    fn discard(&self, _id: DerivationId, _computed: Box<dyn std::any::Any + Send>) {}

    /// Drops per-file caches for `files` that have finished `rank`.
    fn release_file_caches(&self, _rank: u8, _files: &[crate::FileId]) {}

    /// Drops all cached per-file memos at a stage transition.
    fn release_all_caches(&self) {}

    /// Runs `run` for a worker task operating on `file_id`, letting the recipe
    /// keep per-file scratch state warm across the task's derivations.
    fn in_file_task(&self, _file_id: crate::FileId, run: &mut dyn FnMut()) {
        run();
    }
}

#[derive(Default)]
pub(crate) struct Engine {
    /// The order the run takes files in.
    schedule: Schedule,
    /// This round's work.
    worklist: Queue,
    /// Back edges: readers that come before the derivation that queued them.
    next_round: Queue,
    /// The derivation this round evaluated or decided last, and, for one
    /// evaluated on the index, why it was queued.
    cursor: Option<(DerivationId, Option<Reason>)>,
    stats: EngineStats,
    /// Files whose source passes read a fact that moved. A file's source
    /// layer is only ever rebuilt whole, so the caller re-analyses them.
    stale_sources: BTreeSet<crate::FileId>,
    /// Files whose diagnostics read a fact that moved: checked once the run
    /// settles, since the fact can move back before then.
    diagnostics: BTreeSet<crate::FileId>,
    /// Every key whose value may have changed while the runs had edits, or
    /// since the first when it [`Self::notes_touched`]: a read of one may hold
    /// only with the edits mapped back.
    touched: Arc<FxHashSet<HashedKey>>,
    /// Whether `touched` has been kept since the first run, so that every
    /// recorded read whose value moved is a read of one of its keys.
    notes_touched: bool,
    /// The files whose signatures or inferred guards may have changed.
    payload_holders: BTreeSet<crate::FileId>,
    /// The files that settle first, until they do: the files being
    /// re-analysed, and any prioritised.
    focus: FxHashSet<crate::FileId>,
    /// Whether the run handed back once the focus settled, so the next
    /// quiescence releases the waiting work rather than handing back again.
    handed_back: bool,
    /// Whether the run handed back once a release queued work that has not
    /// run since: a focus put ahead again in between releases it again, and
    /// that release goes on into it.
    released_unrun: bool,
    /// Set from outside while an edit waits: a yielding slice stops between
    /// two evaluations.
    interrupt: Option<Arc<std::sync::atomic::AtomicBool>>,
    /// Work in other files queued while the focus settles, with why it was
    /// queued.
    waiting: Parked,
    /// Work queued before its kind's first stage, held until the run
    /// reaches it.
    held: Parked,
    /// The files whose derivations this engine evaluated.
    evaluated: FxHashSet<crate::FileId>,
    diagnostic_writes: FxHashSet<HashedKey>,
    /// Where the edits being re-analysed moved positions: a read of a fact
    /// whose value only moved still holds.
    edits: UnsettledEdits,
    /// The edits other files' references have yet to follow.
    to_follow: derivation::EditMaps,
    /// Stage rules that moved since the key table was last lent: memos that
    /// read them no longer hold.
    moved_rules: std::cell::RefCell<Vec<HashedKey>>,
    /// The outputs reset for the group about to run, with their fingerprints
    /// before: memos that read one hold again if it comes back unchanged.
    recomputing: std::cell::RefCell<FxHashMap<HashedKey, derivation::Fingerprint>>,
    /// Under `GLUALS_TRACE_EVALUATIONS`: the key that first queued each
    /// reader, and the derivation that moved it.
    queued_by: FxHashMap<DerivationId, (HashedKey, Option<DerivationId>)>,
    /// What tells the loops to clear at quiescence.
    loops: LoopChecks,
    /// The loops a search run outside the run found, with how many
    /// evaluations it had made by then: the next check of an unchanged run
    /// takes them.
    found_loops: Option<(usize, FoundLoops)>,
    /// Derivations loops close through, queued because facts they read moved,
    /// with what each had seen of them.
    moved_from: MovedReads,
    /// What the statements of the files being removed wrote on facts that
    /// moved since, before a loop check counted those.
    unchecked_outputs: FxHashSet<HashedKey>,
    /// The members of the loops this run cleared before the waiting work
    /// they belong to was released (see [`Self::clear_parked_loops`]), once
    /// each: should a fact from outside move under one after all, quiescence
    /// clears it once more.
    cleared_parked: FxHashSet<DerivationId>,
    /// The files whose derivations this run removed and builds again.
    rebuilt: FxHashSet<crate::FileId>,
    /// The derivations of those files that kept what they stored instead.
    standing_preserved: FxHashSet<DerivationId>,
    /// The derivations of the loops being cleared, which settle before any
    /// other work: a reader outside them waits, and runs only if what they
    /// settle to moved a fact it read.
    loop_focus: FxHashSet<DerivationId>,
    /// The files prioritised while the loops being cleared settle, put ahead
    /// once they have.
    after_loops: Vec<crate::FileId>,
    /// What the outputs of the loops being cleared held before: a memo that
    /// read one holds again once the loops settle if it settles back to it.
    loop_before: FxHashMap<HashedKey, derivation::Fingerprint>,
    /// How often each derivation ran since the run entered its stage.
    stage_runs: StageRunCounts,
    /// What each derivation that ran often since then produced; see
    /// [`Self::admit_run`].
    turns: FxHashMap<DerivationId, Turns>,
    /// Those that widen the types they store, and those left unsettled.
    widens: FxHashSet<DerivationId>,
    unsettled: FxHashSet<DerivationId>,
    /// Those that widened and ran without since, and of these the ones that ran
    /// once more as they only follow from others; see [`Self::narrow`].
    narrowed: FxHashSet<DerivationId>,
    followers: FxHashSet<DerivationId>,
    /// Whether a derivation that runs more often within a stage than settling
    /// can need panics rather than being left as its last run left it.
    unsettled_panics: bool,
    batch_slot_notifications: bool,
    /// How cold builds are driven; see [`superstep_mode`].
    superstep: SuperstepMode,
    pending_slot_notifications: FxHashSet<HashedKey>,
    /// While a superstep's root list runs, the derivations its groups ran:
    /// a co-member's own entry in the list is the same group's run.
    root_list_ran: Option<FxHashSet<DerivationId>>,
    /// Queries only a pending slot notification marked stale: the flush finds
    /// whether their reads moved after all, and those it does not queue hold.
    pending_stale_queries: FxHashSet<DerivationId>,
    /// In a superstep, the file whose superstep task is running:
    /// its batches take no other file's work.
    task: Option<crate::FileId>,
    /// In worker supersteps, the files whose work settles on the index, each
    /// to quiescence, since one of their derivations ran too often; and
    /// whether the stage settles on the serial loop instead.
    serial_files: FxHashSet<crate::FileId>,
    /// The members of a cycle whose outputs alternate: worker superstep
    /// tasks run them from one snapshot, and a round re-checks those it
    /// sent to the next round on what the others held in the last one, so
    /// each reads what the others held before and they can swap values every
    /// superstep or round. For the rest of the stage they run on the index,
    /// one after another as the serial loop runs them, each again in the
    /// round that moved it.
    cycle_members: FxHashSet<DerivationId>,
    /// The readers a round sent to the next one as back edges, until they run
    /// again: one whose outputs then alternate joins [`Self::cycle_members`].
    back_edges: FxHashSet<DerivationId>,
    /// For each member of a cycle a superstep closed, the fingerprints of
    /// its outputs after the last two supersteps that closed one through it.
    cycle_outputs: FxHashMap<DerivationId, [Option<derivation::Fingerprint>; 2]>,
    /// While a superstep's installed facts queue their readers: what the
    /// superstep ran, and each reader queued among it, with the key that
    /// queued it.
    queued_while_installing: Option<(FxHashSet<DerivationId>, Vec<(DerivationId, HashedKey)>)>,
    /// How often each group, by its first member, waited a superstep for
    /// the queries it read to be computed since the run entered its stage.
    query_deferrals: FxHashMap<DerivationId, u8>,
    serial_stage: bool,
    /// What superstep tasks took, to start the costliest first.
    task_costs: TaskCosts,
    /// Keys whose readers were checked during this run, up to a small cap so
    /// incremental consumers (e.g. `SharedDiagnosticComponentCache`) can skip
    /// re-fingerprinting untouched files; `None` once the cap is exceeded.
    touched_keys: Option<FxHashSet<HashedKey>>,
    /// The groups a worker superstep that stopped left unrun, by file: the
    /// next superstep runs them as they were decided before it takes another
    /// entry.
    carried: Vec<TaskPlan>,
    /// Whether a slice that ends with a worker superstep due leaves its tasks
    /// to [`Superstep::run_tasks`] outside the run while readers share the
    /// index, and installs them when the run goes on.
    detach: bool,
    /// The work left to run outside the run, and the files a worker superstep
    /// among it holds.
    detached: Option<Detached>,
    detached_files: Vec<crate::FileId>,
    /// The real-file sweep boundary worker supersteps have taken at the
    /// current rank in this round: `Some((rank, cut))` where `Some(file_key)`
    /// means real files with `file_key < cut` at `rank` were taken, and `None`
    /// means every real file at `rank` was taken. Persists across slice yields
    /// and detached installs, and resets at round, stage, focus and loop
    /// boundaries.
    superstep_sweep: Option<(u8, Option<u64>)>,
    /// The furthest stage and rank a whole run gave the heap back before.
    heap_given_back: Option<(AnalysisStage, u8)>,
    file_tiers: Option<Arc<[u8]>>,
    /// Sequence numbers of fresh single-member serial evaluations in the
    /// current stage/round, so newly widened co-producer groups that already
    /// ran in canonical order from the source layer do not re-run.
    serial_cold_seq: u64,
    serial_cold_pos: FxHashMap<DerivationId, u64>,
}

/// What a run had left to settle of the derivations of files about to be
/// rebuilt.
#[derive(Default)]
pub(super) struct InFlight {
    /// Those to evaluate again, whatever they read now.
    pub(super) unsettled: FxHashSet<DerivationId>,
    /// Those to evaluate again only if a fact they read moved.
    pub(super) unchecked: FxHashSet<DerivationId>,
}

/// The seconds a group of each file's superstep task took at each rank, by
/// its last task there, and their average at each rank: the estimates that
/// start a superstep's costliest tasks first.
#[derive(Default)]
struct TaskCosts {
    per_group: FxHashMap<(crate::FileId, u8), f64>,
    by_rank: FxHashMap<u8, (f64, usize)>,
}

impl TaskCosts {
    /// Notes that the task of `file_id` at `rank` ran `groups` groups in
    /// `elapsed`.
    fn observe(
        &mut self,
        rank: u8,
        file_id: crate::FileId,
        groups: usize,
        elapsed: std::time::Duration,
    ) {
        if groups == 0 {
            return;
        }
        let per_group = elapsed.as_secs_f64() / groups as f64;
        self.per_group.insert((file_id, rank), per_group);
        let (sum, count) = self.by_rank.entry(rank).or_default();
        *sum += per_group;
        *count += 1;
    }

    /// The estimated cost of each of `plans` at `rank`, a file with no task
    /// there yet taken at the average; before any task ran at `rank`, group
    /// count orders the heaviest files first.
    fn estimates(&self, rank: u8, plans: &[TaskPlan]) -> Option<Vec<f64>> {
        let Some((sum, count)) = self.by_rank.get(&rank) else {
            return Some(
                plans
                    .iter()
                    .map(|plan| plan.groups.len().max(1) as f64)
                    .collect(),
            );
        };
        let average = sum / *count as f64;
        Some(
            plans
                .iter()
                .map(|plan| {
                    let per_group = self
                        .per_group
                        .get(&(plan.file_id, rank))
                        .copied()
                        .unwrap_or(average);
                    per_group * plan.groups.len() as f64
                })
                .collect(),
        )
    }
}

/// What a run's checks at quiescence tell the loops to clear by.
#[derive(Default)]
struct LoopChecks {
    /// The derivations loops close through that this run evaluated, and of
    /// them those that had a record from before the run: what they hold, a
    /// run that settled before left.
    ran: FxHashSet<DerivationId>,
    from_before: FxHashSet<DerivationId>,
    /// The guesses this run filed that none was filed for before.
    new_guesses: FxHashSet<DerivationId>,
    /// The derivations loops close through evaluated since the last loop
    /// check, with the facts that moved under them and each value they had
    /// answered from of each.
    settled_on: FxHashMap<DerivationId, Vec<Moved>>,
    /// What the derivations of the files re-analysed wrote, as it stood
    /// before they were removed: what a reader settled on of it, whatever it
    /// saw while the files were rebuilt.
    removed_outputs: FxHashMap<FactKey, derivation::Fingerprint>,
    /// The members of the loops this run cleared at quiescence for good, at
    /// the first check after them that cleared none (see
    /// [`Self::settled_loop_members`]). Settled again from nothing once the
    /// loops that reach it settled, a loop holds nothing from before the
    /// run, and what moves under it later it follows as any reader does. A
    /// loop through a pass that runs from the first stage, which loops leave
    /// out, could otherwise be cleared without end, each time from what the
    /// pass made of the last.
    cleared: FxHashSet<DerivationId>,
    /// The loops cleared since the last loop check at quiescence that
    /// cleared none, each without the members of those cleared since.
    pending_loops: Vec<ClearedLoop>,
    /// The members of each loop cleared at quiescence since then.
    cleared_whole: FxHashSet<Arc<[DerivationId]>>,
    /// The members of each loop this run cleared before the waiting work it
    /// belongs to was released.
    cleared_ahead: FxHashSet<Arc<[DerivationId]>>,
    /// Since the first of `pending_loops` was cleared: every key whose
    /// readers were checked.
    pending_moved: FxHashSet<HashedKey>,
    /// The members of cleared loops that a loop cleared as late or later
    /// reaches: they settled on what it held on the way, so, as for a
    /// statement from before the run, every fact that moved under one counts.
    settled_early: FxHashSet<DerivationId>,
    /// Since the last loop check cleared loops. `None` has the next check
    /// search every statement that is new or settled on a moved fact.
    since_search: Option<SinceSearch>,
    before: ReadsBefore,
    split: Vec<SplitLoop>,
    /// [`derivation::ReaderGraph::clears`] before the run first cleared loops.
    clears_before: Option<u32>,
}

/// A loop cleared before the run that lost members as their files were
/// rebuilt. What the others hold rests on what these made of it.
struct SplitLoop {
    /// See [`derivation::ReaderGraph::loops_holding`].
    number: u32,
    /// Whether the run's edits removed one, or changed its rule.
    lost: bool,
    /// Those of statements the edits leave with their rules, by the ids the
    /// edits gave them.
    rebuilt: Vec<DerivationId>,
    others: Vec<DerivationId>,
}

impl SplitLoop {
    /// Whether every member that was removed is back as it was, given those
    /// that are (see [`ReadsBefore::holding`]).
    fn is_whole(&self, holding: &FxHashSet<DerivationId>) -> bool {
        !self.lost && self.rebuilt.iter().all(|id| holding.contains(id))
    }

    fn members(&self) -> impl Iterator<Item = DerivationId> {
        self.rebuilt.iter().chain(&self.others).copied()
    }
}

/// What happened since a loop check cleared loops, which the next one searches
/// from.
#[derive(Default)]
struct SinceSearch {
    /// Every key whose readers were checked.
    keys: FxHashSet<HashedKey>,
    /// Every derivation that settles loops that ran: a loop that formed since
    /// goes through one.
    ran: FxHashSet<DerivationId>,
    /// The members of the loops that check left to settle after the ones it
    /// cleared.
    left: Vec<DerivationId>,
}

/// What the derivations a run evaluates or rebuilds under the rules they had
/// (see [`Standing`]) read before it. One that would read the same now holds
/// what it held, whatever it saw on the way.
#[derive(Default)]
struct ReadsBefore {
    /// Whether anything is noted.
    notes: bool,
    /// Whether the run's edits only move code: the program is the one the index
    /// was built from, so what a loop held then is what it settles on.
    same_program: bool,
    /// Each fact read, with what was seen of it.
    facts: Vec<(HashedKey, derivation::Fingerprint)>,
    /// The places in `facts` of the reads of each slot.
    places: FxHashMap<(derivation::KeyIdx, derivation::Fingerprint), usize>,
    /// The places in `facts` of what each read, by the id the edit gave it.
    by_reader: FxHashMap<DerivationId, Vec<usize>>,
}

/// The id the edits gave `id`, if it is among what they leave `standing` of its
/// file.
fn rebuilt_as(standing: &Standing, id: DerivationId) -> Option<DerivationId> {
    let statements = match standing {
        Standing::Text => return Some(id),
        Standing::Code {
            map,
            old_chunk,
            new_chunk,
        } => {
            let is_chunk = id.syntax_id().get_kind() == glua_parser::LuaSyntaxKind::Chunk;
            return id.moved_by(|site| {
                if is_chunk && site == *old_chunk {
                    Some(*new_chunk)
                } else {
                    map.map_range(site)
                }
            });
        }
        Standing::Statements(statements) => statements,
    };
    let statement = standing_at(statements, id.syntax_id().get_range().start())?;
    id.moved_with(statement.old, statement.new)
}

/// [`rebuilt_as`] for a derivation whose stored facts stand with it: nothing it
/// reads of its file's syntax changed.
fn preserved_as(standing: &Standing, id: DerivationId) -> Option<DerivationId> {
    let site = id.syntax_id().get_range();
    let unchanged = match standing {
        Standing::Text => false,
        // A summary quotes the text of the body it describes.
        Standing::Code { map, .. } => {
            id.kind != DerivationKind::NetHelper || !map.changes_within(site)
        }
        Standing::Statements(statements) => {
            let statement = standing_at(statements, site.start());
            match id.kind {
                DerivationKind::CallTarget | DerivationKind::CallSiteParam => true,
                DerivationKind::DynamicFieldWrite
                | DerivationKind::NetCall
                | DerivationKind::NetHelper => statement.is_some_and(|it| it.isolated),
                _ => statement.is_some_and(|it| it.uncalled),
            }
        }
    };
    unchanged.then(|| rebuilt_as(standing, id)).flatten()
}

/// The last of `statements` to start by `position`, or the first after it.
fn standing_at(
    statements: &[crate::vfs::StandingStatement],
    position: rowan::TextSize,
) -> Option<&crate::vfs::StandingStatement> {
    let at = statements.partition_point(|statement| statement.old.end() <= position);
    statements.get(at)
}

/// What a file's own derivations read of it without a record that an edit of
/// some statements can change for the others, with its fingerprint. Only the
/// file's source layer writes it.
pub(super) fn unrecorded_reads(
    db: &DbIndex,
    file_id: crate::FileId,
) -> [(HashedKey, derivation::Fingerprint); 2] {
    [FactKey::TypeFile(file_id), FactKey::ModuleMeta(file_id)].map(|key| {
        let key = HashedKey::new(key);
        let held = db.fact_fingerprint(&key);
        (key, held)
    })
}

impl ReadsBefore {
    /// Notes what those of `ids`, of files about to be rebuilt of which the
    /// edits leave `standing`, read; the index stands as `edits` of those taken
    /// in left it.
    fn note_rebuilt(
        &mut self,
        db: &DbIndex,
        ids: impl IntoIterator<Item = DerivationId>,
        standing: &FxHashMap<crate::FileId, Standing>,
        edits: u32,
    ) {
        if !self.notes {
            return;
        }
        let mut own = FxHashMap::default();
        let settles = |id: &DerivationId| id.kind.closes_loops() || id.kind.settles_loops();
        for id in ids.into_iter().filter(settles) {
            let Some(standing) = standing.get(&id.file_id) else {
                continue;
            };
            let Some(moved) = rebuilt_as(standing, id) else {
                continue;
            };
            // What a file's own derivations read of these without a record;
            // code that only moves leaves them as they were.
            let own = own.entry(id.file_id).or_insert_with(|| {
                if matches!(standing, Standing::Code { .. }) {
                    return Vec::new();
                }
                let first = self.facts.len();
                let reads = unrecorded_reads(db, id.file_id);
                self.facts
                    .extend(reads.map(|(key, held)| (key, derivation::seen_after(edits, held))));
                (first..self.facts.len()).collect()
            });
            self.note(db, id, moved, own);
        }
    }

    /// Notes what `id` read, `own` holding the places of what it read without
    /// a record, for the id `moved`.
    fn note(&mut self, db: &DbIndex, id: DerivationId, moved: DerivationId, own: &[usize]) {
        let graph = db.reader_graph();
        let mut reads = own.to_vec();
        for (slot, seen) in graph.recorded_slots(id) {
            let Some(key) = graph.live_key(slot) else {
                return;
            };
            if key.is_stage_rule() {
                continue;
            }
            let place = self.places.entry((slot, seen)).or_insert(usize::MAX);
            if self.facts.get(*place).is_none_or(|(at, _)| at.key() != key) {
                self.facts.push((HashedKey::new(key.clone()), seen));
                *place = self.facts.len() - 1;
            }
            reads.push(*place);
        }
        self.by_reader.insert(moved, reads);
    }

    /// Carries the facts noted to where `edits` moved them. What an edit
    /// removed holds nothing seen before.
    fn follow(&mut self, edits: &derivation::EditMaps) {
        for (key, seen) in &mut self.facts {
            match edits.map_key(key) {
                Some(moved) if moved != *key.key() => *key = HashedKey::new(moved),
                Some(_) => {}
                None => *seen = derivation::UNSEEN,
            }
        }
        self.places.clear();
    }

    fn reads(&self, id: &DerivationId) -> impl Iterator<Item = &HashedKey> {
        let places = self.by_reader.get(id).into_iter().flatten();
        places.map(|place| &self.facts[*place].0)
    }

    /// Those that would read what they read.
    fn holding(&self, db: &DbIndex, edits: &UnsettledEdits) -> FxHashSet<DerivationId> {
        if self.by_reader.is_empty() {
            return FxHashSet::default();
        }
        let read_holds = |(key, seen): &(HashedKey, _)| holds(db, edits, key)(*seen);
        let facts = par::map_ref(&self.facts, KEYS_PER_JOB, |fact| {
            (!fact.0.is_query_output()).then(|| read_holds(fact))
        });
        let holds = facts
            .into_iter()
            .zip(&self.facts)
            .map(|(holds, fact)| holds.unwrap_or_else(|| read_holds(fact)))
            .collect::<Vec<_>>();
        self.by_reader
            .iter()
            .filter(|(_, reads)| reads.iter().all(|place| holds[*place]))
            .map(|(reader, _)| *reader)
            .collect()
    }
}

/// What [`LoopChecks::search`] finds.
#[derive(Default)]
struct FoundLoops {
    /// The members of cleared loops to add to [`LoopChecks::settled_early`].
    settled_early: FxHashSet<DerivationId>,
    /// The statements a fact net-moved under, which loops were searched from.
    roots: Vec<DerivationId>,
    /// The loops to clear.
    loops: Vec<Vec<DerivationId>>,
    /// The members of the loops to clear once those settled.
    left: Vec<DerivationId>,
    /// The members of every loop the search found.
    looped: FxHashSet<DerivationId>,
}

impl LoopChecks {
    fn net_moves<'a>(
        &'a self,
        edits: &'a UnsettledEdits,
        settled_early: Option<&'a FxHashSet<DerivationId>>,
        holding: Option<&'a FxHashSet<DerivationId>>,
    ) -> NetMoves<'a> {
        NetMoves {
            checks: self,
            settled_early,
            holding,
            edits,
        }
    }

    /// Finds, at quiescence, the loops [`Engine::clear_loops`] clears. What
    /// it finds once `stop` is requested is incomplete.
    fn search(&self, db: &DbIndex, edits: &UnsettledEdits, stop: &derivation::Stop) -> FoundLoops {
        let holding = crate::profile::phase("loops: holding", || self.before.holding(db, edits));
        if self.stand_as_before(&holding) {
            return FoundLoops::default();
        }
        let moved = LazyCell::new(|| db.reader_graph().key_slots(&self.pending_moved));
        let upstream = crate::profile::phase("loops: order", || {
            let loops = self
                .pending_loops
                .iter()
                .map(|lp| (lp.members.as_slice(), lp.wave))
                .collect::<Vec<_>>();
            latest_upstream(db, &loops, loops.len(), &moved, stop)
        });
        let (settled, settled_early) = self.settled_loop_members(upstream);
        let cleared_in = self
            .pending_loops
            .iter()
            .enumerate()
            .filter(|(_, lp)| lp.at_quiescence)
            .flat_map(|(at, lp)| lp.members.iter().map(move |member| (*member, at)))
            .collect::<FxHashMap<_, _>>();
        let split = self
            .split
            .iter()
            .filter(|lp| !lp.is_whole(&holding))
            .flat_map(SplitLoop::members)
            .collect::<FxHashSet<_>>();
        let moves = self.net_moves(edits, Some(&settled_early), Some(&holding));
        // A loop is cleared for a member that is new or read a fact that
        // net-moved, so only such members can be roots of one. What a check
        // that cleared loops found of a member stands until it runs again, a
        // fact it settled on moves, or it settled on what a cleared loop held
        // on the way.
        let unjudged = |member: &DerivationId, moved: &Moved| {
            self.since_search.as_ref().is_none_or(|since| {
                settled_early.contains(member)
                    || since.ran.contains(&member.evaluator())
                    || since.keys.contains(&HashedKey::new(moved.key.clone()))
            })
        };
        let mut roots = crate::profile::phase("loops: roots", || {
            net_moved_members(db, &moves, self.settled_on.iter(), unjudged)
        });
        roots.extend(split.iter().copied());
        let formed = crate::profile::phase("loops: formed", || self.maybe_formed(db, &holding));
        // A loop downstream of another that is cleared waits for it to
        // settle: cleared together, it would settle from what the other held
        // on the way, not from what the other settles to.
        let mut left = FxHashSet::default();
        let mut looped = FxHashSet::default();
        let loops = if (roots.is_empty() && formed.is_empty()) || stop.requested() {
            Vec::new()
        } else {
            crate::profile::phase("loops: search", || {
                db.reader_graph().read_loops(
                    with_co_producers(db, roots.iter().copied())
                        .into_iter()
                        .chain(formed),
                    DerivationKind::closes_loops,
                    |lp| {
                        looped.extend(lp.iter().copied());
                        let taken_apart = lp.iter().any(|member| split.contains(member));
                        let clears = (taken_apart || !self.loop_holds(db, lp, &holding))
                            && !self.settled_alone(lp, &settled)
                            && !self.settled_in_parts(db, lp, &cleared_in, &moved, stop)
                            && if self.cleared_whole.contains(lp) || self.cleared_ahead.contains(lp)
                            {
                                moves.loop_moved_from_outside(db, lp, |_| None)
                            } else {
                                taken_apart || moves.loop_changed(db, lp)
                            };
                        if clears {
                            left.extend(lp);
                        }
                        clears
                    },
                    stop,
                )
            })
        };
        for member in loops.iter().flatten() {
            left.remove(member);
        }
        FoundLoops {
            settled_early,
            roots,
            loops,
            left: left.into_iter().collect(),
            looped,
        }
    }

    /// Derivations that every loop goes through that this run formed, or
    /// changed the members of, and no check settled yet.
    fn maybe_formed(&self, db: &DbIndex, holding: &FxHashSet<DerivationId>) -> Vec<DerivationId> {
        let graph = db.reader_graph();
        let Some(since) = &self.since_search else {
            let new = self
                .ran
                .iter()
                .filter(|member| member.kind.closes_loops())
                .chain(&self.new_guesses)
                .filter(|member| {
                    self.is_new(member)
                        && !holding.contains(member)
                        && !self.cleared.contains(member)
                })
                .copied()
                .collect::<Vec<_>>();
            if new.is_empty() {
                return new;
            }
            // On a first load nearly all are: listing every one is cheaper than
            // looking for what shares a key with each.
            let recorded = || graph.recorded_of(DerivationKind::closes_loops);
            return if new.len() * 2 > recorded().count() {
                recorded().collect()
            } else {
                with_co_producers(db, new)
            };
        };
        let ran = since.ran.iter().flat_map(|member| settled_by(db, *member));
        let split = self
            .pending_loops
            .iter()
            .filter(|lp| {
                lp.members
                    .iter()
                    .any(|member| since.ran.contains(&member.evaluator()))
            })
            .flat_map(|lp| lp.members.iter().copied());
        let left = since.left.iter().copied();
        with_co_producers(db, ran.chain(split).chain(left))
    }

    /// Notes that `member` ran and returns whether it is its first time in
    /// this run.
    fn note_ran(&mut self, member: DerivationId) -> bool {
        if let Some(since) = &mut self.since_search {
            since.ran.insert(member);
        }
        self.ran.insert(member)
    }

    /// Whether `member` had no record when it first ran in this run. Of a
    /// file's local fallbacks, its guesses tell.
    fn is_new(&self, member: &DerivationId) -> bool {
        match member.kind {
            DerivationKind::LocalGuess => self.new_guesses.contains(member),
            DerivationKind::LocalFallbacks => false,
            _ => self.ran.contains(member) && !self.from_before.contains(member),
        }
    }

    /// Whether `member` holds what it held before the run, `holding` being what
    /// [`ReadsBefore::holding`] answers: one that did not run does.
    fn member_holds(&self, member: &DerivationId, holding: &FxHashSet<DerivationId>) -> bool {
        holding.contains(member) || !self.ran.contains(&member.evaluator())
    }

    /// Whether the loop `lp` holds what it held before the run: every member of
    /// it, and every derivation that shares a key one writes, does, and the
    /// program is the same. After any other edit it can settle on another of the
    /// values its members support.
    fn loop_holds(
        &self,
        db: &DbIndex,
        lp: &[DerivationId],
        holding: &FxHashSet<DerivationId>,
    ) -> bool {
        self.before.same_program
            && with_co_producers(db, lp.iter().copied())
                .iter()
                .all(|member| self.member_holds(member, holding))
    }

    /// Whether every loop holds what it held before the run.
    fn stand_as_before(&self, holding: &FxHashSet<DerivationId>) -> bool {
        self.before.same_program
            && self.ran.iter().all(|member| holding.contains(member))
            && self.split.iter().all(|lp| lp.is_whole(holding))
    }

    /// Of the loops cleared at quiescence since the last check that cleared
    /// none, the members of those no other loop cleared since, as late or
    /// later, reaches through what moved since, unless it reaches that one in
    /// turn, each with its loop's place in `pending_loops`. Each loop such a
    /// one reaches settled on what it held on the way, so every fact that
    /// moved under one of its members, the second answer, counts, and the
    /// check clears it again if one from outside did. `upstream` is what
    /// [`latest_upstream`] answers.
    fn settled_loop_members(
        &self,
        upstream: Vec<Option<usize>>,
    ) -> (FxHashMap<DerivationId, usize>, FxHashSet<DerivationId>) {
        let mut settled = FxHashMap::default();
        let mut settled_early = FxHashSet::default();
        for (at, (lp, upstream)) in self.pending_loops.iter().zip(upstream).enumerate() {
            if upstream.is_some_and(|wave| wave >= lp.wave) {
                settled_early.extend(lp.members.iter().copied());
            } else if lp.at_quiescence {
                settled.extend(lp.members.iter().map(|member| (*member, at)));
            }
        }
        (settled, settled_early)
    }

    /// Whether the loop `lp` settled from nothing as it stands, `settled`
    /// being what [`Self::settled_loop_members`] answers. What its members
    /// write decides what they read, so what was cleared as one loop can
    /// settle into smaller ones, each on what the others held on the way, and
    /// loops cleared apart into one. Each distinct loop counts once, and
    /// again only after a larger one that holds it, so loops that turn into
    /// one another are not cleared without end.
    fn settled_alone(&self, lp: &[DerivationId], settled: &FxHashMap<DerivationId, usize>) -> bool {
        let mut cleared_as = BTreeSet::new();
        for member in lp {
            match settled.get(member) {
                Some(at) => {
                    cleared_as.insert(*at);
                }
                None if self.cleared.contains(member) => {}
                None => return false,
            }
        }
        cleared_as.is_empty()
            || (self.cleared_whole.contains(lp)
                && cleared_as.iter().all(|at| {
                    let whole = &self.pending_loops[*at].whole;
                    whole.len() <= lp.len()
                        || lp.iter().any(|member| whole.binary_search(member).is_err())
                }))
    }

    /// Whether the loop `lp`, once cleared whole, settled from nothing in the
    /// loops it was cleared as since, `cleared_in` holding the place in
    /// `pending_loops` of each member's. Those reach one another, so each
    /// settled on what the others held on the way, as they would again: only
    /// what a loop with members outside `lp`, cleared as late or later than
    /// one of them, reaches of it settled too early.
    fn settled_in_parts(
        &self,
        db: &DbIndex,
        lp: &[DerivationId],
        cleared_in: &FxHashMap<DerivationId, usize>,
        moved: &impl Deref<Target = derivation::KeySlots>,
        stop: &derivation::Stop,
    ) -> bool {
        if !self.cleared_whole.contains(lp) || !self.settled_alone(lp, cleared_in) {
            return false;
        }
        let Some(wave) = lp
            .iter()
            .filter_map(|member| Some(self.pending_loops[*cleared_in.get(member)?].wave))
            .min()
        else {
            return true;
        };
        let others = self
            .pending_loops
            .iter()
            .filter(|other| other.wave >= wave)
            .filter_map(|other| {
                let outside = other
                    .members
                    .iter()
                    .filter(|member| lp.binary_search(member).is_err())
                    .copied()
                    .collect::<Vec<_>>();
                (!outside.is_empty()).then_some((outside, other.wave))
            })
            .collect::<Vec<_>>();
        let loops = std::iter::once((lp, wave))
            .chain(
                others
                    .iter()
                    .map(|(members, wave)| (members.as_slice(), *wave)),
            )
            .collect::<Vec<_>>();
        latest_upstream(db, &loops, 1, moved, stop)[0].is_none()
    }

    /// Drops the members `cleared` selects from the loops cleared before.
    fn split_pending(&mut self, cleared: impl Fn(&DerivationId) -> bool) {
        self.pending_loops.retain_mut(|lp| {
            lp.members.retain(|member| !cleared(member));
            !lp.members.is_empty()
        });
    }

    /// Clears for good the loops cleared at quiescence since the last check
    /// that cleared none.
    fn commit_cleared(&mut self) {
        for lp in std::mem::take(&mut self.pending_loops) {
            if lp.at_quiescence {
                self.cleared.extend(lp.members);
            }
        }
        self.pending_moved.clear();
        self.cleared_whole.clear();
    }
}

/// Work a slice leaves to run outside the run while readers share the index.
pub(crate) enum Detached {
    /// The tasks of a worker superstep.
    Superstep(Box<Superstep>),
    /// The search for loops to clear at quiescence.
    LoopSearch(Box<LoopSearch>),
}

impl Detached {
    /// Runs it; `db` is the index as the slice left it.
    pub(crate) fn run(&mut self, db: &DbIndex, recipe: &dyn Recipe) {
        match self {
            Self::Superstep(superstep) => superstep.run_tasks(db, recipe),
            Self::LoopSearch(search) => search.run(db),
        }
    }
}

/// [`LoopChecks::search`] with the engine's state it reads, which nothing else
/// needs meanwhile.
pub(crate) struct LoopSearch {
    checks: LoopChecks,
    edits: UnsettledEdits,
    interrupt: Option<Arc<std::sync::atomic::AtomicBool>>,
    /// What it found, unless it has not run or was stopped.
    found: Option<FoundLoops>,
}

impl LoopSearch {
    fn run(&mut self, db: &DbIndex) {
        let stop = derivation::Stop::on(self.interrupt.as_deref());
        let found = crate::profile::phase("engine: loops", || {
            self.checks.search(db, &self.edits, &stop)
        });
        self.found = (!stop.requested()).then_some(found);
    }
}

/// A loop the run cleared, as it was cleared last.
#[derive(Debug)]
struct ClearedLoop {
    /// Its members, sorted, without those of a loop cleared since.
    members: Vec<DerivationId>,
    /// Every member it was cleared with, sorted.
    whole: Arc<[DerivationId]>,
    /// Whether it was cleared at quiescence rather than before the waiting
    /// work it belongs to was released.
    at_quiescence: bool,
    /// The wave it was cleared in, counted over the engine's runs.
    wave: usize,
}

/// What a derivation that runs often within a stage produced.
#[derive(Default)]
struct Turns {
    /// One entry per change.
    produced: Vec<derivation::Fingerprint>,
    /// The changes and the runs since a derivation last widened.
    changes: usize,
    runs: u16,
}

/// A fact that moved under a derivation loops close through, and what the
/// derivation had seen of it.
#[derive(Debug, Clone)]
struct Moved {
    key: FactKey,
    /// [`LANDED_LATE`] for an absent fact that moved at the last stage.
    seen: derivation::Fingerprint,
}

/// No value fingerprints to it.
const LANDED_LATE: derivation::Fingerprint = derivation::UNSEEN - 1;

const _: () = assert!(std::mem::size_of::<Moved>() == 24);

impl Moved {
    /// `settled`: `key` moved once the run was settled, at the last stage.
    fn new(key: FactKey, seen: derivation::Fingerprint, settled: bool) -> Self {
        Self {
            key,
            seen: if settled && seen == derivation::ABSENT {
                LANDED_LATE
            } else {
                seen
            },
        }
    }

    fn seen(&self) -> derivation::Fingerprint {
        if self.landed_late() {
            derivation::ABSENT
        } else {
            self.seen
        }
    }

    /// Whether the fact was absent when the reader read it and landed at the
    /// last stage.
    fn landed_late(&self) -> bool {
        self.seen == LANDED_LATE
    }

    /// Whether the reader found the fact absent and waited for it: before the
    /// last stage it answers nothing from a fact that has not landed.
    fn waited(&self) -> bool {
        self.seen == derivation::ABSENT
    }

    /// Adds this sight of the fact to `sights`, which keep one of each value a
    /// reader saw, and one it waited on only if it saw nothing else.
    fn note_in(self, sights: &mut Vec<Self>) {
        let noted = sights
            .iter()
            .any(|sight| sight.key == self.key && (sight.seen == self.seen || self.waited()));
        if noted {
            return;
        }
        if sights.is_empty() {
            sights.reserve_exact(1);
        }
        sights.push(self);
    }
}

/// The facts that moved under derivations since each last ran, by
/// derivation; a file's local fallbacks run for what moved under any of their
/// guesses.
#[derive(Default)]
struct MovedReads {
    by_reader: FxHashMap<DerivationId, Vec<Moved>>,
    /// The guesses among them, by file.
    guesses: FxHashMap<crate::FileId, Vec<DerivationId>>,
}

impl MovedReads {
    fn is_empty(&self) -> bool {
        self.by_reader.is_empty()
    }

    fn get(&self, reader: DerivationId) -> Option<&Vec<Moved>> {
        self.by_reader.get(&reader)
    }

    /// What moved under `reader`, to add to.
    fn of(&mut self, reader: DerivationId) -> &mut Vec<Moved> {
        self.by_reader.entry(reader).or_insert_with(|| {
            if reader.kind == DerivationKind::LocalGuess {
                self.guesses.entry(reader.file_id).or_default().push(reader);
            }
            Vec::new()
        })
    }

    /// Those among what running `ran` settles that something moved under.
    fn settled_by(&self, ran: DerivationId) -> Vec<DerivationId> {
        match ran.kind {
            DerivationKind::LocalFallbacks => {
                self.guesses.get(&ran.file_id).cloned().unwrap_or_default()
            }
            _ if self.by_reader.contains_key(&ran) => vec![ran],
            _ => Vec::new(),
        }
    }

    /// Takes what moved under each derivation running `ran` settles.
    fn take_settled_by(&mut self, ran: DerivationId) -> Vec<(DerivationId, Vec<Moved>)> {
        if self.by_reader.is_empty() {
            return Vec::new();
        }
        let settled = match ran.kind {
            DerivationKind::LocalFallbacks => self.guesses.remove(&ran.file_id).unwrap_or_default(),
            _ => {
                let moved = self.by_reader.remove(&ran);
                return moved.map(|moved| (ran, moved)).into_iter().collect();
            }
        };
        settled
            .into_iter()
            .filter_map(|guess| self.by_reader.remove_entry(&guess))
            .collect()
    }

    fn forget(&mut self, reader: DerivationId) {
        if self.by_reader.remove(&reader).is_some()
            && let Some(guesses) = self.guesses.get_mut(&reader.file_id)
        {
            guesses.retain(|guess| *guess != reader);
        }
    }

    fn forget_files(&mut self, files: &FxHashSet<crate::FileId>) {
        self.by_reader.retain(|id, _| !files.contains(&id.file_id));
        self.guesses.retain(|file_id, _| !files.contains(file_id));
    }
}

#[cfg(test)]
thread_local! {
    static TEST_SLOT_BATCH: std::cell::Cell<Option<bool>> = const { std::cell::Cell::new(None) };
    static TEST_SUPERSTEP: std::cell::Cell<Option<SuperstepMode>> = const { std::cell::Cell::new(None) };
    static TEST_SUPERSTEP_ENTRIES: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
}

/// Until the guard drops, engines this thread creates run the serial engine.
#[cfg(test)]
pub(crate) fn serial_engine() -> impl Drop {
    TEST_SUPERSTEP.with(|mode| mode.set(Some(SuperstepMode::Off)));
    OnDrop(|| TEST_SUPERSTEP.with(|mode| mode.set(None)))
}

impl Engine {
    #[cfg(test)]
    pub(crate) fn new(edits: derivation::EditMaps, schedule: Schedule) -> Self {
        Self::with_file_tiers(edits, schedule, None)
    }

    pub(crate) fn with_file_tiers(
        edits: derivation::EditMaps,
        schedule: Schedule,
        file_tiers: Option<Arc<[u8]>>,
    ) -> Self {
        let batch_slot_notifications = true;
        #[cfg(test)]
        let batch_slot_notifications =
            TEST_SLOT_BATCH.with(|value| value.get().unwrap_or(batch_slot_notifications));
        let superstep = superstep_mode();
        #[cfg(test)]
        let superstep = TEST_SUPERSTEP.with(|mode| mode.get().unwrap_or(superstep));
        Self {
            schedule,
            batch_slot_notifications,
            superstep,
            worklist: Queue::with_tiers(schedule, file_tiers.clone()),
            next_round: Queue::with_tiers(schedule, file_tiers.clone()),
            file_tiers,
            to_follow: edits.clone(),
            notes_touched: !edits.is_empty(),
            edits: UnsettledEdits::new(edits),
            touched_keys: Some(FxHashSet::default()),
            unsettled_panics: cfg!(debug_assertions) || check_convergence(),
            ..Self::default()
        }
    }

    /// Has the loop checks compare with what derivations read before the run,
    /// whose edits leave `standing` with the rules it had, under the config the
    /// index was built under.
    pub(crate) fn compare_with_before(&mut self, standing: &FxHashMap<crate::FileId, Standing>) {
        self.loops.before.same_program = standing
            .values()
            .all(|standing| !matches!(standing, Standing::Statements(_)));
        self.loops.before.notes = true;
    }

    /// The id the edits about to be followed give `id`, if they leave it and
    /// what it stored `standing`.
    pub(crate) fn standing_image(
        &self,
        standing: &FxHashMap<crate::FileId, Standing>,
        id: DerivationId,
    ) -> Option<DerivationId> {
        if !self.edits_text_of(id.file_id) {
            return None;
        }
        preserved_as(standing.get(&id.file_id)?, id)
    }

    /// Notes that `ids`, of rebuilt files, kept what they stored.
    pub(crate) fn note_standing_preserved(&mut self, ids: impl IntoIterator<Item = DerivationId>) {
        self.standing_preserved.extend(ids);
    }

    /// Notes that `ids`, of rebuilt files, by the ids the edits gave them, are
    /// about to lose what they stored after all: what read it, and the loops
    /// that hold them, settle again.
    pub(crate) fn note_standing_lost(&mut self, db: &DbIndex, ids: &[DerivationId]) {
        let graph = db.reader_graph();
        for key in ids.iter().flat_map(|id| graph.outputs_of(*id)) {
            self.loops
                .removed_outputs
                .insert(key.clone(), derivation::UNSEEN);
        }
        for (number, rebuilt, others) in graph.loops_holding(ids.iter().copied()) {
            self.loops.split.push(SplitLoop {
                number,
                lost: true,
                rebuilt,
                others,
            });
        }
    }

    /// Whether `member` was removed and built again.
    fn is_rebuilt(&self, member: &DerivationId) -> bool {
        self.rebuilt.contains(&member.file_id) && !self.standing_preserved.contains(member)
    }

    /// Under `GLUALS_CHECK_STANDING`, panics if a derivation that kept what it
    /// stored would store something else were it evaluated now.
    fn check_standing(&self, db: &DbIndex, recipe: &dyn Recipe) {
        let graph = db.reader_graph();
        let mut kept = self
            .standing_preserved
            .iter()
            .copied()
            .filter(|id| graph.contains(*id))
            .collect::<Vec<_>>();
        if kept.is_empty() {
            return;
        }
        kept.sort_unstable();
        let mut fork = db.fork_independent();
        let mut checked = FxHashSet::default();
        for id in kept {
            if checked.contains(&id) {
                continue;
            }
            let group = co_producers(db, id);
            self.evaluate_group(&mut fork, &group, recipe);
            for id in &group {
                let fresh = fork.reader_graph();
                // A primary fact it did not store and another does joins the
                // two: the order they run in settles what both store.
                let joins_others = fresh
                    .outputs_of(*id)
                    .filter(|key| key.is_primary())
                    .flat_map(|key| graph.producers_of_fact(key))
                    .any(|producer| {
                        producer.kind != DerivationKind::Source && !group.contains(&producer)
                    });
                let added = fresh.outputs_of(*id).filter(|_| !joins_others);
                for key in graph.outputs_of(*id).chain(added) {
                    let (stands, fresh) = (db.fact_fingerprint(key), fork.fact_fingerprint(key));
                    assert!(
                        stands == fresh,
                        "{id:?} kept {key:?} as {stands:x}, evaluates to {fresh:x}"
                    );
                }
            }
            checked.extend(group);
        }
    }

    /// The run changes more than the text of files.
    pub(crate) fn forget_before(&mut self) {
        self.loops.before = ReadsBefore::default();
    }

    /// Notes what those of `ids` that keep their rules read before the run,
    /// before it removes them.
    pub(crate) fn note_reads_of_rebuilt(
        &mut self,
        db: &DbIndex,
        ids: impl IntoIterator<Item = DerivationId>,
        standing: &FxHashMap<crate::FileId, Standing>,
    ) {
        let edits = self.edits_followed();
        self.loops.before.note_rebuilt(db, ids, standing, edits);
    }

    /// Notes what `ids`, about to run, read before a run that only moves code,
    /// unless they ran in it already.
    fn note_reads_before(&mut self, db: &DbIndex, ids: impl IntoIterator<Item = DerivationId>) {
        if !self.loops.before.same_program {
            return;
        }
        for id in ids {
            if !id.kind.settles_loops()
                || self.loops.ran.contains(&id)
                || !db.reader_graph().contains(id)
            {
                continue;
            }
            self.loops.before.note(db, id, id, &[]);
            if id.kind == DerivationKind::LocalFallbacks {
                for guess in settled_by(db, id) {
                    self.loops.before.note(db, guess, guess, &[]);
                }
            }
        }
    }

    /// How many of the edits taken in the index has followed.
    fn edits_followed(&self) -> u32 {
        self.edits.taken - u32::from(!self.to_follow.is_empty())
    }

    /// Notes the loops that hold any of `ids`, of files of which the edits leave
    /// `standing`, before the run removes them.
    pub(crate) fn note_split_loops(
        &mut self,
        db: &DbIndex,
        ids: impl IntoIterator<Item = DerivationId>,
        standing: &FxHashMap<crate::FileId, Standing>,
    ) {
        let standing = self.loops.before.notes.then_some(standing);
        for (number, removed, others) in db.reader_graph().loops_holding(ids) {
            let rebuilt = removed
                .iter()
                .filter_map(|id| rebuilt_as(standing?.get(&id.file_id)?, *id))
                .collect::<Vec<_>>();
            self.loops.split.push(SplitLoop {
                number,
                lost: rebuilt.len() < removed.len(),
                rebuilt,
                others,
            });
        }
    }

    /// Files the members of loops cleared before the run that it built again as
    /// they were back into them, with what else their records had kept.
    fn rejoin_split_loops(&mut self, db: &mut DbIndex) {
        let split = std::mem::take(&mut self.loops.split);
        if split.is_empty() {
            return;
        }
        let holding = self.loops.before.holding(db, &self.edits);
        for lp in split.iter().filter(|lp| lp.is_whole(&holding)) {
            for id in &lp.rebuilt {
                let made = db.reader_graph().reads_of(*id).collect::<FxHashSet<_>>();
                let kept = self
                    .loops
                    .before
                    .reads(id)
                    .filter(|key| !made.contains(key.key()))
                    .map(|key| (key.clone(), db.fact_fingerprint(key)))
                    .collect();
                db.reader_graph_mut().rejoin_loop(id, lp.number, kept);
            }
        }
    }

    /// Notes every key the runs touch, from the first, edits or not.
    pub(crate) fn note_touched(&mut self) {
        self.notes_touched = true;
    }

    /// Has `db` tell what is read from here on from what was read before the
    /// edits this starts from.
    pub(crate) fn note_edits(&self, db: &mut DbIndex) {
        db.reader_graph_mut().forget_edits();
        for _ in 0..self.edits.taken {
            db.reader_graph_mut().note_edit();
        }
    }

    pub(crate) fn take_touched_keys(&mut self) -> Option<FxHashSet<HashedKey>> {
        self.touched_keys.take()
    }

    pub(crate) fn overflow_touched_keys(&mut self) {
        self.touched_keys = None;
    }

    pub(crate) fn has_edits_to_apply(&self) -> bool {
        !self.to_follow.is_empty()
    }

    /// Stops a yielding slice between two evaluations while `interrupt` is set.
    pub(crate) fn interrupt_with(&mut self, interrupt: Arc<std::sync::atomic::AtomicBool>) {
        self.interrupt = Some(interrupt);
    }

    /// Has a slice that ends with a worker superstep due leave its tasks to
    /// run outside the run; see [`Self::take_detached`].
    pub(crate) fn detach_supersteps(&mut self) {
        self.detach = true;
    }

    /// The work the last slice left to run outside it, to run it on the index
    /// while readers share it and hand it back with [`Self::restore_detached`].
    /// The next slice installs it, run or not.
    pub(crate) fn take_detached(&mut self) -> Option<Detached> {
        self.detached.take()
    }

    pub(crate) fn restore_detached(&mut self, detached: Detached) {
        self.detached = Some(detached);
    }

    pub(crate) fn has_detached(&self) -> bool {
        self.detached.is_some()
    }

    /// Whether installing the detached work writes the index.
    pub(crate) fn has_detached_superstep(&self) -> bool {
        matches!(self.detached, Some(Detached::Superstep(_)))
    }

    fn interrupted(&self) -> bool {
        self.interrupt
            .as_ref()
            .is_some_and(|interrupt| interrupt.load(std::sync::atomic::Ordering::Acquire))
    }

    /// Whether the edits other files' references have yet to follow change
    /// `file_id`'s text.
    pub(crate) fn edits_text_of(&self, file_id: crate::FileId) -> bool {
        self.to_follow.edits(file_id)
    }

    /// The edits other files' references have yet to follow, once.
    pub(crate) fn edits_to_apply(&mut self) -> Option<derivation::EditMaps> {
        (!self.to_follow.is_empty()).then(|| std::mem::take(&mut self.to_follow))
    }

    /// Takes in `later`, edits of the text the edits so far produced: a read
    /// holds if it saw a value from before any of them, and what other files
    /// reference follows `later` alone.
    pub(crate) fn take_edits(&mut self, db: &mut DbIndex, later: derivation::EditMaps) {
        if self.edits.take(&later) {
            db.reader_graph_mut().note_edit();
        }
        // Each key, and where `later` moved it.
        let followed = |keys: FxHashSet<HashedKey>| {
            keys.into_iter()
                .flat_map(|key| {
                    let moved = later
                        .map_key(&key)
                        .filter(|moved| moved != key.key())
                        .map(HashedKey::new);
                    std::iter::once(key).chain(moved)
                })
                .collect::<FxHashSet<_>>()
        };
        self.touched = Arc::new(followed(Arc::unwrap_or_clone(std::mem::take(
            &mut self.touched,
        ))));
        self.pending_slot_notifications =
            followed(std::mem::take(&mut self.pending_slot_notifications));
        self.loops.pending_moved = followed(std::mem::take(&mut self.loops.pending_moved));
        self.to_follow = later;
        self.loops.since_search = None;
        self.loop_before.clear();
        self.forget_before();
    }

    /// Whether reads of `key` that saw a fingerprint still hold: the value is
    /// the same, or the same once the edits' moves are undone.
    fn key_holds<'a>(
        &'a self,
        db: &'a DbIndex,
        key: &'a HashedKey,
    ) -> impl Fn(derivation::Fingerprint) -> bool + 'a {
        holds(db, &self.edits, key)
    }

    /// `key`'s current fingerprint, taken once per value. Every write inside
    /// an evaluation is one of its outputs, so a group's touched keys are the
    /// only ones it can move; writes outside `run` forget every fingerprint.
    fn fingerprint(&self, db: &DbIndex, key: &HashedKey) -> derivation::Fingerprint {
        current_fingerprint(db, key)
    }

    /// Under `GLUALS_CHECK_FINGERPRINTS`, panics if a cached key other than
    /// `except` no longer holds its cached fingerprint.
    fn verify_fingerprints(
        &self,
        db: &DbIndex,
        except: &FxHashSet<HashedKey>,
        step: impl Fn() -> String,
    ) {
        if !check_fingerprints() {
            return;
        }
        for (key, cached) in db.reader_graph().cached_fingerprints() {
            let excepted = except.contains(&HashedKey::new(key.clone()))
                || key
                    .base()
                    .is_some_and(|base| except.contains(&HashedKey::new(base)));
            assert!(
                excepted || cached == db.fact_fingerprint(key),
                "{key:?} moved without being written while {}",
                step()
            );
        }
    }

    /// Before `file_ids`' derivations are removed: notes what their
    /// statements wrote after a fact moved under them that no loop check
    /// counted yet. A loop through another file can hold on to it.
    pub(crate) fn note_unchecked_outputs(&mut self, db: &DbIndex, file_ids: &[crate::FileId]) {
        let files = file_ids.iter().copied().collect::<FxHashSet<_>>();
        let unchecked = net_moved_members(
            db,
            &self.loops.net_moves(&self.edits, None, None),
            self.loops.settled_on.iter().filter(|(member, _)| {
                files.contains(&member.file_id) && !self.loops.cleared.contains(*member)
            }),
            |_, _| true,
        );
        self.unchecked_outputs = unchecked
            .iter()
            .flat_map(|member| db.reader_graph().outputs_of(*member))
            .cloned()
            .map(HashedKey::new)
            .collect();
    }

    /// Notes what each key of `outputs` held before the derivation that wrote
    /// it was removed, unless an earlier removal in this run noted it. An
    /// unchecked output (see [`Self::note_unchecked_outputs`]) counts as moved
    /// whatever the key comes to hold, so a loop check clears the loops that
    /// read it.
    pub(crate) fn note_removed_outputs(
        &mut self,
        outputs: impl IntoIterator<Item = (HashedKey, derivation::Fingerprint)>,
    ) {
        let unchecked = std::mem::take(&mut self.unchecked_outputs);
        let is_unchecked = |key: &HashedKey| {
            !unchecked.is_empty()
                && (unchecked.contains(key)
                    || key
                        .base()
                        .is_some_and(|base| unchecked.contains(&HashedKey::new(base))))
        };
        let edits = self.edits_followed();
        for (key, held) in outputs {
            let settled = if is_unchecked(&key) {
                derivation::UNSEEN
            } else {
                derivation::seen_after(edits, held)
            };
            self.loops
                .removed_outputs
                .entry(key.into_key())
                .or_insert(settled);
        }
    }

    /// Carries the removed outputs, and the reads from before the run, noted
    /// so far to where `edits` moved them.
    pub(crate) fn follow_removed_outputs(&mut self, edits: &derivation::EditMaps) {
        self.loops.removed_outputs = std::mem::take(&mut self.loops.removed_outputs)
            .into_iter()
            .map(|(key, fingerprint)| (edits.map_key(&key).unwrap_or(key), fingerprint))
            .collect();
        self.loops.before.follow(edits);
    }

    /// Queues `id` as changed, or parks it while the focus settles if it
    /// lies outside the focus.
    pub(crate) fn changed(&mut self, id: DerivationId) {
        self.stats
            .requeue_cause(id, "changed: its file re-analysed or a producer removed");
        if self.waits(id) {
            self.wait(id, Reason::Changed);
        } else {
            self.queue(id, Reason::Changed);
        }
    }

    /// [`Self::changed`] for each of `ids`, queued together.
    pub(crate) fn changed_all(&mut self, ids: Vec<DerivationId>) {
        if self.cursor.is_some() {
            for id in ids {
                self.changed(id);
            }
            return;
        }
        let mut queued = Vec::with_capacity(ids.len());
        for id in ids {
            self.stats
                .requeue_cause(id, "changed: its file re-analysed or a producer removed");
            if self.waits(id) {
                self.wait(id, Reason::Changed);
            } else {
                queued.push(id);
            }
        }
        let worklist = &self.worklist;
        queued.par_sort_unstable_by_key(|id| (worklist.run_key(*id, Reason::Changed), *id));
        self.worklist
            .insert_all(queued.into_iter().map(|id| (id, Reason::Changed)));
    }

    /// Queues `id` in this round unless it comes before the derivation being
    /// evaluated on the index in the round's order, or ranks before the one a
    /// superstep decided last, else in the next. A changed entry stays changed.
    fn queue(&mut self, id: DerivationId, reason: Reason) {
        if reason == Reason::Read
            && id.file_id != crate::FileId::VIRTUAL
            && self.task != Some(id.file_id)
            && !self.cycle_members.contains(&id)
            && self.superstep_sweep.is_some_and(|(rank, cut)| {
                id.kind.rank() < rank
                    || (id.kind.rank() == rank
                        && cut.is_none_or(|cut| self.worklist.file_key(id.file_id) < cut))
            })
        {
            self.next_round.insert(id, reason);
            return;
        }
        let Some((cursor, cursor_reason)) = self.cursor else {
            self.worklist.insert(id, reason);
            return;
        };
        if self.worklist.schedule == Schedule::Deferred || id.kind.rank() < cursor.kind.rank() {
            self.next_round.insert(id, reason);
        } else if cursor_reason.is_some_and(|cursor_reason| {
            !self.cycle_members.contains(&id)
                && self.worklist.entry(id, reason) < self.worklist.entry(cursor, cursor_reason)
        }) {
            self.back_edges.insert(id);
            self.next_round.insert(id, reason);
        } else {
            self.worklist.insert(id, reason);
        }
    }

    fn unqueue(&mut self, id: DerivationId) {
        self.worklist.remove(id);
        self.next_round.remove(id);
        self.held.remove(&id);
    }

    pub(crate) fn stats(&self) -> &EngineStats {
        &self.stats
    }

    pub(super) fn index_before_diagnostic_writes(db: &DbIndex) -> Option<DbIndex> {
        if !db.reader_graph().has_diagnostics() {
            return None;
        }
        let mut before = db.fork();
        before.release_reader_graph();
        Some(before)
    }

    pub(super) fn finish_diagnostic_writes(&mut self, db: &mut DbIndex, before: Option<DbIndex>) {
        let written = std::mem::take(&mut self.diagnostic_writes);
        if let Some(before) = before {
            self.compare_diagnostic_writes(db, &before, &written, None);
            drop_apart(before);
        }
    }

    pub(super) fn compare_diagnostic_writes<'a>(
        &mut self,
        db: &mut DbIndex,
        before: &DbIndex,
        keys: impl IntoIterator<Item = &'a HashedKey>,
        edits: Option<&derivation::EditMaps>,
    ) {
        let mut written: BTreeMap<crate::FileId, Vec<&HashedKey>> = BTreeMap::new();
        for key in keys {
            let Some(owner) = key.owning_file() else {
                continue;
            };
            if !db.reader_graph().has_file_diagnostics(owner) {
                continue;
            }
            if key.is_query_output() {
                // Query filing already compared the old and new memo.
                self.check_diagnostics(owner);
            } else {
                written.entry(owner).or_default().push(key);
            }
        }
        let inverse = edits.map(derivation::EditMaps::inverse);
        let moved = |key: &HashedKey| {
            let old = before.fact_fingerprint(key);
            let new = db.fact_fingerprint(key);
            if old == new && edits.is_none() {
                return false;
            }
            if let (Some(edits), Some(inverse)) = (edits, &inverse) {
                let mapped = |key: &FactKey| {
                    derivation::fingerprint_before_edits(edits, || db.fact_fingerprint(key))
                };
                let old_holds = old == derivation::ABSENT
                    || edits.map_key(key).is_some_and(|key| old == mapped(&key));
                let new_holds = new == derivation::ABSENT
                    || inverse
                        .map_key(key)
                        .is_some_and(|old| before.fact_fingerprint(&old) == mapped(key));
                if old_holds && new_holds {
                    return false;
                }
            }
            if crate::profile::tracing_evaluations() {
                let owner = key.owning_file();
                eprintln!("[trace] diagnostics revision of {owner:?} moved by {key:?}");
            }
            true
        };
        let written = written.into_iter().collect();
        let graph = db.reader_graph();
        let changed = par::map(written, |(owner, keys): (_, Vec<&HashedKey>)| {
            let mut stale = derivation::Parts::NONE;
            for key in keys {
                let readers = graph.parts_reading_own(owner, key);
                if !readers.without(stale).is_empty() && moved(key) {
                    stale |= readers;
                }
            }
            (owner, stale)
        });
        for (owner, stale) in changed {
            if !stale.is_empty() {
                db.reader_graph_mut().own_facts_moved(owner, stale);
                self.check_diagnostics(owner);
            }
        }
    }

    pub(super) fn file_facts_changed(&mut self, db: &mut DbIndex, file_id: crate::FileId) {
        let graph = db.reader_graph_mut();
        graph.own_facts_moved(file_id, derivation::Parts::ALL);
        if graph.has_file_diagnostics(file_id) {
            self.check_diagnostics(file_id);
        }
    }

    /// Queues the readers of `keys`, and of every key read out of them, whose
    /// recorded fingerprint differs from the current value.
    pub(crate) fn readers_of<'a>(
        &mut self,
        db: &DbIndex,
        keys: impl IntoIterator<Item = &'a HashedKey>,
    ) {
        let keys = keys.into_iter().collect::<Vec<_>>();
        if db.reader_graph().has_diagnostics() {
            self.diagnostic_writes.extend(keys.iter().filter_map(|key| {
                key.owning_file()
                    .filter(|owner| db.reader_graph().has_file_diagnostics(*owner))
                    .map(|_| (*key).clone())
            }));
        }
        let graph = db.reader_graph();
        let resolved = resolve_slots(graph, &keys);
        self.readers_of_resolved(db, &keys, &resolved);
    }

    fn readers_of_resolved(
        &mut self,
        db: &DbIndex,
        all_keys: &[&HashedKey],
        resolved: &[(&HashedKey, derivation::KeyIdx)],
    ) {
        const MAX_TRACKED_TOUCHED_KEYS: usize = 32_768;
        let found = self.stale_readers_of_slots(db, resolved);
        let derived = self.derived_keys_to_check_slots(db, resolved);
        if let Some(tracked) = &mut self.touched_keys {
            if tracked
                .len()
                .saturating_add(all_keys.len())
                .saturating_add(derived.len())
                > MAX_TRACKED_TOUCHED_KEYS
            {
                self.touched_keys = None;
            } else {
                tracked.extend(all_keys.iter().map(|key| (*key).clone()));
                tracked.extend(derived.iter().cloned());
            }
        }
        for ((key, _), readers) in resolved.iter().zip(found) {
            self.queue_readers(db, key, readers);
        }
        if !derived.is_empty() {
            let graph = db.reader_graph();
            let derived_resolved = resolve_slots(graph, &derived.iter().collect::<Vec<_>>());
            let found = self.stale_readers_of_slots(db, &derived_resolved);
            for ((key, _), readers) in derived_resolved.into_iter().zip(found) {
                self.queue_readers(db, key, readers);
            }
        }
    }

    /// The keys read out of each base among `resolved` whose readers have to be
    /// checked at the base's current fingerprint, taken on worker threads
    /// while nothing is being recorded.
    fn derived_keys_to_check_slots(
        &self,
        db: &DbIndex,
        resolved: &[(&HashedKey, derivation::KeyIdx)],
    ) -> Vec<HashedKey> {
        let graph = db.reader_graph();
        let bases = resolved
            .iter()
            .copied()
            .filter(|(key, slot)| key.is_base() && graph.has_derived_keys_slot(*slot))
            .collect::<Vec<_>>();
        if bases.is_empty() {
            return Vec::new();
        }
        let now = if derivation::recording() {
            bases
                .iter()
                .map(|(key, _)| current_fingerprint(db, key))
                .collect::<Vec<_>>()
        } else {
            super::parallel::at_barrier_if(bases.len() > KEYS_PER_JOB, || {
                par::map_ref(&bases, KEYS_PER_JOB, |(key, _)| {
                    current_fingerprint(db, key)
                })
            })
        };
        bases
            .into_iter()
            .zip(now)
            .flat_map(|((_, slot), now)| graph.derived_keys_to_check_slot(slot, now))
            .collect()
    }

    /// The readers of each of `keys` whose recorded fingerprint holds neither
    /// as the key stands nor with the edits mapped back, found on worker
    /// threads while nothing is being recorded; `None` for a query output,
    /// whose fingerprint may compute it.
    fn stale_readers_of(
        &self,
        db: &DbIndex,
        keys: &[&HashedKey],
    ) -> Vec<Option<Vec<(DerivationId, derivation::Fingerprint)>>> {
        if derivation::recording() {
            return vec![None; keys.len()];
        }
        if !self.edits.is_empty() {
            let mut memo = lock(&self.edits.before);
            for key in keys {
                memo.remove(*key);
            }
        }
        let graph = db.reader_graph();
        let edits = &self.edits;
        par::map_ref(keys, KEYS_PER_JOB, |key| {
            (!key.key().is_query_output()).then(|| {
                graph
                    .stale_readers_seen(key, holds(db, edits, key))
                    .collect()
            })
        })
    }

    /// Slot-indexed counterpart of [`Self::stale_readers_of`].
    fn stale_readers_of_slots(
        &self,
        db: &DbIndex,
        resolved: &[(&HashedKey, derivation::KeyIdx)],
    ) -> Vec<Option<Vec<(DerivationId, derivation::Fingerprint)>>> {
        if derivation::recording() {
            return vec![None; resolved.len()];
        }
        if !self.edits.is_empty() {
            // A key that moved fingerprints anew with the edits undone.
            let mut memo = lock(&self.edits.before);
            for (key, _) in resolved {
                memo.remove(*key);
            }
        }
        let graph = db.reader_graph();
        let edits = &self.edits;
        super::parallel::at_barrier_if(resolved.len() > KEYS_PER_JOB, || {
            par::map_ref(resolved, KEYS_PER_JOB, |(key, slot)| {
                (!key.key().is_query_output()).then(|| {
                    let current = || graph.slot_fingerprint(*slot, |key| db.fact_fingerprint(key));
                    graph
                        .stale_readers_seen_slot(*slot, holds_current(db, edits, key, current))
                        .collect()
                })
            })
        })
    }

    /// Queues the readers of `key` whose recorded fingerprint differs from its
    /// current value: `readers`, when they were found already.
    fn queue_readers(
        &mut self,
        db: &DbIndex,
        key: &HashedKey,
        readers: Option<Vec<(DerivationId, derivation::Fingerprint)>>,
    ) {
        if self.batch_slot_notifications
            && self.loop_focus.is_empty()
            && matches!(
                key.key(),
                FactKey::MemberSlot(..)
                    | FactKey::MemberSlotHistory(..)
                    | FactKey::MemberOwnerMap(_)
                    | FactKey::MemberOwnerHistory(_)
            )
        {
            self.note_checked(key);
            let readers = readers.unwrap_or_else(|| self.stale_readers(db, key));
            for (reader, seen) in readers {
                self.remember_moved_read(db, key, reader, seen);
                if reader.kind.is_query() && !db.queries().is_stale(reader) {
                    db.queries().set_stale(reader, true);
                    self.pending_stale_queries.insert(reader);
                }
            }
            self.pending_slot_notifications.insert(key.clone());
            return;
        }
        self.queue_readers_now(db, key, readers);
    }

    /// Notes that `key` may have moved and its readers are checked.
    fn note_checked(&mut self, key: &HashedKey) {
        if !self.edits.is_empty() {
            self.edits.before_mut().remove(key);
        }
        if (self.notes_touched || !self.edits.is_empty()) && !self.touched.contains(key) {
            Arc::make_mut(&mut self.touched).insert(key.clone());
        }
        if let Some(since) = &mut self.loops.since_search {
            since.keys.insert(key.clone());
        }
        if !self.loops.pending_loops.is_empty() {
            self.loops.pending_moved.insert(key.clone());
        }
    }

    fn stale_readers(
        &self,
        db: &DbIndex,
        key: &HashedKey,
    ) -> Vec<(DerivationId, derivation::Fingerprint)> {
        db.reader_graph()
            .stale_readers_seen(key, self.key_holds(db, key))
            .collect()
    }

    pub(crate) fn flush_slot_notifications(&mut self, db: &DbIndex) {
        let pending = std::mem::take(&mut self.pending_slot_notifications)
            .into_iter()
            .collect::<Vec<_>>();
        let found = self.stale_readers_of(db, &pending.iter().collect::<Vec<_>>());
        // Only the order of the keys that queue something shows.
        let (idle, queueing) = pending
            .into_iter()
            .zip(found)
            .partition::<Vec<_>, _>(|(_, readers)| readers.as_ref().is_some_and(Vec::is_empty));
        for (key, readers) in idle {
            self.queue_readers_now(db, &key, readers);
        }
        let queueing = crate::profile::phase("engine: sort slot notifications", || {
            let mut named = par::map(queueing, |(key, readers)| {
                (format!("{:?}", key.key()), key, readers)
            });
            named.sort_by(|(left, ..), (right, ..)| left.cmp(right));
            named
        });
        for (_, key, readers) in queueing {
            self.queue_readers_now(db, &key, readers);
        }
        // What the flush did not queue read what it read before.
        for query in std::mem::take(&mut self.pending_stale_queries) {
            db.queries().set_stale(query, false);
        }
    }

    fn remember_moved_read(
        &mut self,
        db: &DbIndex,
        key: &HashedKey,
        reader: DerivationId,
        seen: derivation::Fingerprint,
    ) {
        if reader.kind.closes_loops() {
            let settled = db.analysis_stage() == AnalysisStage::Closed;
            Moved::new(key.key().clone(), seen, settled).note_in(self.moved_from.of(reader));
        }
    }

    fn queue_readers_now(
        &mut self,
        db: &DbIndex,
        key: &HashedKey,
        readers: Option<Vec<(DerivationId, derivation::Fingerprint)>>,
    ) {
        self.note_checked(key);
        if let FactKey::Signature(signature_id) | FactKey::InferredGuard(signature_id) = key.key() {
            self.payload_holders.insert(signature_id.get_file_id());
        }
        let readers = readers.unwrap_or_else(|| self.stale_readers(db, key));
        let cursor = self.cursor.map(|(id, _)| id);
        for (reader, seen) in readers {
            if let Some((ran, queued)) = &mut self.queued_while_installing
                && ran.contains(&reader)
            {
                queued.push((reader, key.clone()));
            }
            self.remember_moved_read(db, key, reader, seen);
            // What evaluates a guess read what it did and is queued for that.
            if reader.kind == DerivationKind::LocalGuess {
                continue;
            }
            self.stats
                .requeued(key, cursor, reader, seen == derivation::ABSENT);
            if reader.kind.is_query() {
                db.queries().set_stale(reader, true);
                self.pending_stale_queries.remove(&reader);
            }
            if crate::profile::tracing_evaluations() {
                self.queued_by
                    .entry(reader)
                    .or_insert_with(|| (key.clone(), cursor));
            }
            match reader.kind {
                DerivationKind::Diagnostics => {
                    self.diagnostics.insert(reader.file_id);
                }
                _ if self.waits(reader) => {
                    self.wait(reader, Reason::Read);
                }
                DerivationKind::Source => {
                    if crate::profile::tracing_evaluations() {
                        self.trace(db, reader, "source stale", &[]);
                    }
                    self.stale_sources.insert(reader.file_id);
                }
                _ => self.queue(reader, Reason::Read),
            }
        }
    }

    /// Adds `file_ids` to what settles first, starting a focus if none is
    /// settling: their waiting work is queued again, other files' queued work
    /// waits, and so does every reader in another file queued until the focus
    /// settles. While cleared loops settle, which comes before any other work,
    /// they are put ahead once the loops have settled.
    pub(crate) fn prioritise(&mut self, file_ids: &[crate::FileId]) {
        if !self.loop_focus.is_empty() {
            self.after_loops.extend_from_slice(file_ids);
            return;
        }
        let added = file_ids
            .iter()
            .filter(|file_id| **file_id != crate::FileId::VIRTUAL)
            .filter(|file_id| self.focus.insert(**file_id))
            .count();
        if added == 0 {
            return;
        }
        self.requeue_carried();
        self.superstep_sweep = None;
        let resumed = self
            .waiting
            .extract_if(|id| self.focus.contains(&id.file_id));
        for (id, reason) in resumed {
            self.queue(id, reason);
        }
        self.park_outside_focus();
    }

    /// Moves queued work outside the focus to the waiting set.
    fn park_outside_focus(&mut self) {
        if self.focus.is_empty() {
            return;
        }
        let focus = &self.focus;
        let mut parked = Vec::new();
        for queue in [&mut self.worklist, &mut self.next_round] {
            parked.extend(queue.take_files(|file_id| {
                file_id != crate::FileId::VIRTUAL && !focus.contains(&file_id)
            }));
        }
        for (id, reason) in parked {
            self.wait(id, reason);
        }
    }

    /// Parks `id` until the focus settles; a changed entry stays changed.
    fn wait(&mut self, id: DerivationId, reason: Reason) {
        self.waiting.park(id, reason);
    }

    /// Forgets the queued work of `file_ids`, whose derivations are about to
    /// be replaced and queued again. Returns what was left to settle of them.
    pub(crate) fn replacing(&mut self, db: &DbIndex, file_ids: &[crate::FileId]) -> InFlight {
        self.loops.since_search = None;
        self.found_loops = None;
        // An edit's focus hands the run back once it settles.
        self.handed_back = false;
        self.requeue_carried();
        let files = file_ids.iter().copied().collect::<FxHashSet<_>>();
        let replaced = |id: DerivationId| files.contains(&id.file_id);
        let queued = [&mut self.worklist, &mut self.next_round]
            .into_iter()
            .flat_map(|queue| queue.take_files(|file_id| files.contains(&file_id)));
        let parked = [&mut self.waiting, &mut self.held]
            .into_iter()
            .flat_map(|parked| parked.extract_if(|id| replaced(*id)));
        let mut in_flight = InFlight::default();
        for (id, reason) in queued.chain(parked) {
            match reason {
                Reason::Changed => in_flight.unsettled.insert(id),
                Reason::Read => in_flight.unchecked.insert(id),
            };
        }
        let split = self.loops.split.iter().flat_map(SplitLoop::members);
        in_flight.unsettled.extend(split.filter(|id| replaced(*id)));
        for file_id in &files {
            if self.stale_sources.remove(file_id) {
                in_flight
                    .unsettled
                    .extend(db.reader_graph().derivations_of_file(*file_id));
            }
        }
        // A rebuilt file's derivations start over, even those whose id an
        // edit after them leaves as it was.
        for derivations in [
            &mut self.loops.ran,
            &mut self.loops.from_before,
            &mut self.loops.new_guesses,
            &mut self.loops.cleared,
            &mut self.cleared_parked,
            &mut self.standing_preserved,
            &mut self.loops.settled_early,
        ] {
            derivations.retain(|id| !replaced(*id));
        }
        for cleared in [&mut self.loops.cleared_whole, &mut self.loops.cleared_ahead] {
            cleared.retain(|members| !members.iter().any(|id| replaced(*id)));
        }
        self.loops.split_pending(|id| replaced(*id));
        self.moved_from.forget_files(&files);
        self.loops.before.by_reader.retain(|id, _| !replaced(*id));
        self.loops.settled_on.retain(|id, _| !replaced(*id));
        self.serial_cold_pos.retain(|id, _| !replaced(*id));
        in_flight
    }

    /// Whether the value of `key` may have changed in the runs so far.
    pub(crate) fn may_have_touched(&self, key: &HashedKey) -> bool {
        !self.notes_touched || self.touched.contains(key)
    }

    /// Notes that `file_id`'s derivations are removed and built again.
    pub(crate) fn rebuilding(&mut self, file_id: crate::FileId) {
        self.rebuilt.insert(file_id);
    }

    /// Whether `file_id` has work still to settle: queued, waiting, in the
    /// focus or a source layer to rebuild.
    pub(crate) fn is_settling(&self, file_id: crate::FileId) -> bool {
        self.focus.contains(&file_id) || self.has_work(file_id)
    }

    /// Whether `file_id` has work queued, waiting, held or on a worker, or a
    /// source layer to rebuild.
    fn has_work(&self, file_id: crate::FileId) -> bool {
        self.stale_sources.contains(&file_id)
            || self.worklist.holds_file(file_id)
            || self.next_round.holds_file(file_id)
            || self.waiting.holds_file(file_id)
            || self.held.holds_file(file_id)
            || self.detached_files.contains(&file_id)
            || self.carried.iter().any(|plan| plan.touches_file(file_id))
    }

    /// Whether `file_id` is in the focus that is still settling and has work
    /// left in it: one whose own work settled answers while the rest of the
    /// focus settles.
    pub(crate) fn in_focus(&self, file_id: crate::FileId) -> bool {
        self.focus.contains(&file_id) && self.has_work(file_id)
    }

    /// Whether `reader` waits for the focus to settle.
    fn waits(&self, reader: DerivationId) -> bool {
        if !self.loop_focus.is_empty() {
            return !self.loop_focus.contains(&reader);
        }
        !self.focus.is_empty()
            && reader.file_id != crate::FileId::VIRTUAL
            && !self.focus.contains(&reader.file_id)
    }

    /// Marks `file_id`'s source layer as needing a rebuild.
    pub(crate) fn source_stale(&mut self, file_id: crate::FileId) {
        self.stale_sources.insert(file_id);
    }

    /// Checks `file_id`'s diagnostics once the run settles.
    pub(crate) fn check_diagnostics(&mut self, file_id: crate::FileId) {
        self.diagnostics.insert(file_id);
    }

    /// The files whose diagnostics read a fact that moved and holds neither
    /// as it is nor with the edits mapped back, sorted, with the parts that
    /// did.
    pub(crate) fn stale_diagnostics(
        &self,
        db: &DbIndex,
        reported: &FxHashSet<crate::FileId>,
    ) -> Vec<(crate::FileId, derivation::Parts)> {
        let stale = self.stale_check().run(db, reported);
        self.note_stale_diagnostics(db, &stale);
        stale
    }

    /// The check of which diagnostics the settled run left stale.
    pub(crate) fn stale_check(&self) -> StaleCheck {
        StaleCheck {
            files: self.diagnostics.iter().copied().collect(),
            touched: self.notes_touched.then(|| Arc::clone(&self.touched)),
        }
    }

    /// Under `GLUALS_TRACE_EVALUATIONS`, reports what made `stale` stale.
    pub(crate) fn note_stale_diagnostics(
        &self,
        db: &DbIndex,
        stale: &[(crate::FileId, derivation::Parts)],
    ) {
        if crate::profile::tracing_evaluations() && !stale.is_empty() {
            let files = stale.iter().map(|(file_id, _)| *file_id);
            self.report_stale_diagnostics(db, &files.collect::<Vec<_>>());
        }
    }

    /// Under `GLUALS_TRACE_EVALUATIONS`, prints which kinds of moved facts made
    /// `stale` files' diagnostics stale, most common first.
    fn report_stale_diagnostics(&self, db: &DbIndex, stale: &[crate::FileId]) {
        let mut kinds = FxHashMap::<String, usize>::default();
        for file_id in stale {
            let moved = self.moved_reads(db, DerivationId::diagnostics(*file_id));
            let file_kinds = moved
                .iter()
                .map(|key| key.split(['(', ' ']).next().unwrap_or_default().to_string())
                .collect::<FxHashSet<_>>();
            for kind in file_kinds {
                *kinds.entry(kind).or_default() += 1;
            }
        }
        let mut kinds = kinds.into_iter().collect::<Vec<_>>();
        kinds.sort_unstable_by(|left, right| {
            right.1.cmp(&left.1).then_with(|| left.0.cmp(&right.0))
        });
        kinds.truncate(12);
        eprintln!(
            "[engine] {} stale diagnostics, by moved fact kind (files): {kinds:?}",
            stale.len()
        );
    }

    /// The files whose signatures or inferred guards may have changed so far.
    pub(crate) fn payload_holders(&self) -> impl Iterator<Item = crate::FileId> + '_ {
        self.payload_holders.iter().copied()
    }

    /// Notes that `file_ids`' source layers were rebuilt.
    pub(crate) fn note_rebuilt(&mut self, file_ids: &[crate::FileId]) {
        self.evaluated.extend(file_ids.iter().copied());
        self.payload_holders.extend(file_ids.iter().copied());
    }

    /// The files whose derivations were evaluated, sorted.
    pub(crate) fn evaluated_files(&self) -> Vec<crate::FileId> {
        let mut files = self.evaluated.iter().copied().collect::<Vec<_>>();
        files.sort_unstable();
        files
    }

    /// The files whose source layer must be rebuilt, emptied.
    pub(crate) fn take_stale_sources(&mut self) -> BTreeSet<crate::FileId> {
        self.stats.rebuilt_sources += self.stale_sources.len();
        std::mem::take(&mut self.stale_sources)
    }

    /// Starts the run over from the first stage.
    pub(crate) fn open(&mut self, db: &mut DbIndex) {
        self.enter_stage(db, AnalysisStage::Open);
    }

    /// Evaluates the worklist stage by stage until it settles or `slice` is
    /// over. Returns whether it settled; one that did not stopped between two
    /// evaluations and goes on from there.
    #[cfg(test)]
    pub(crate) fn run(&mut self, db: &mut DbIndex, recipe: &dyn Recipe, slice: Slice) -> bool {
        self.run_tracking_diagnostic_writes(db, recipe, slice, None)
    }

    /// [`Self::run`], finalizing `before`'s diagnostic-write comparison before
    /// any detached superstep snapshots the reader graph so `bump_file_fact_revision`
    /// mutates the graph in place instead of cloning it via CoW.
    pub(crate) fn run_tracking_diagnostic_writes(
        &mut self,
        db: &mut DbIndex,
        recipe: &dyn Recipe,
        slice: Slice,
        mut before_diagnostic_writes: Option<DbIndex>,
    ) -> bool {
        let started = self.stats.total_evaluations();
        match self.detached.take() {
            Some(Detached::Superstep(mut superstep)) => {
                self.detached_files.clear();
                superstep.stop = self.stop_signal(slice);
                self.finish_superstep(db, recipe, slice, *superstep);
            }
            Some(Detached::LoopSearch(search)) => self.restore_loop_search(*search),
            None => {}
        }
        loop {
            self.file_queries(db);
            self.rebase_kept_reads(db);
            let interrupted = slice.yields() && self.interrupted();
            let on_workers = self.superstep == SuperstepMode::Workers && !self.serial_stage;
            if !on_workers {
                self.requeue_carried();
            }
            let superstep_due = on_workers
                && (!self.carried.is_empty()
                    || self.worklist.first_rank().is_some_and(|rank| {
                        !self.loop_focus.is_empty()
                            || self.worklist.spans_files(rank)
                            || self
                                .worklist
                                .can_shard_single_file(rank, &self.serial_files)
                    }));
            if interrupted || slice.over(self.stats.total_evaluations() - started) {
                self.flush_slot_notifications(db);
                self.finish_diagnostic_writes(db, before_diagnostic_writes.take());
                // The superstep due next runs while readers share the index,
                // and the next slice installs it.
                if superstep_due && !interrupted && self.detach && matches!(slice, Slice::Until(_))
                {
                    self.detach_superstep(db, slice);
                }
                self.cursor = None;
                return false;
            }
            if self.focus.is_empty() && (!self.worklist.is_empty() || !self.carried.is_empty()) {
                self.released_unrun = false;
            }
            if superstep_due {
                self.superstep_on_workers(db, recipe, slice);
                continue;
            }
            let Some((id, reason)) = self.worklist.pop_first() else {
                self.flush_slot_notifications(db);
                if !self.worklist.is_empty() {
                    continue;
                }
                if self.next_round.is_empty() {
                    if self.narrow(db) {
                        continue;
                    }
                    let before = db.analysis_stage();
                    let advanced =
                        crate::profile::phase("engine: stage", || self.advance_stage(db));
                    if self.loop_focus.is_empty() {
                        if before != AnalysisStage::Closed
                            && db.analysis_stage() == AnalysisStage::Closed
                            && self.evaluated.len() >= 64
                        {
                            recipe.release_all_caches();
                            crate::purge_analysis_heap();
                        } else if advanced {
                            recipe.release_all_caches();
                            crate::release_analysis_caches_with(|| {});
                        }
                    }
                    if advanced {
                        continue;
                    }
                    if slice.yields()
                        && !self.handed_back
                        && self.loop_focus.is_empty()
                        && !self.focus.is_empty()
                    {
                        // The focus's files answer before the work waiting on it is checked.
                        self.focus.clear();
                        self.handed_back = true;
                        crate::profile::phase_report("focus");
                        self.finish_diagnostic_writes(db, before_diagnostic_writes.take());
                        self.cursor = None;
                        return false;
                    }
                    if crate::profile::phase("engine: release", || self.release_waiting(db)) {
                        // What the settled focus released runs in slices sized
                        // for it; loops cleared ahead of it settle first.
                        if slice.yields()
                            && !self.released_unrun
                            && self.loop_focus.is_empty()
                            && self.focus.is_empty()
                        {
                            self.released_unrun = true;
                            self.finish_diagnostic_writes(db, before_diagnostic_writes.take());
                            self.cursor = None;
                            return false;
                        }
                        continue;
                    }
                    // A source layer left to rebuild moves what loops read.
                    if self.stale_sources.is_empty() {
                        if self.detach
                            && matches!(slice, Slice::Until(_))
                            && self.found_loops.is_none()
                        {
                            self.finish_diagnostic_writes(db, before_diagnostic_writes.take());
                            self.cursor = None;
                            self.detach_loop_search();
                            return false;
                        }
                        if self.clear_loops(db) {
                            continue;
                        }
                    }
                    break;
                }
                let schedule = self.next_round.schedule;
                let tiers = self.next_round.file_tiers.clone();
                self.worklist =
                    std::mem::replace(&mut self.next_round, Queue::with_tiers(schedule, tiers));
                self.cursor = None;
                self.superstep_sweep = None;
                self.serial_cold_pos.clear();
                self.stats.rounds += 1;
                self.stats.round_started(self.worklist.len());
                continue;
            };
            let name = if !self.loop_focus.is_empty() {
                "serial: loop focus"
            } else if self.serial_stage {
                "serial: serial stage"
            } else if id.file_id == crate::FileId::VIRTUAL {
                "serial: workspace"
            } else {
                "serial: one file"
            };
            if id.file_id == crate::FileId::VIRTUAL || recipe.splits(id.kind) {
                let _serial = crate::profile::PhaseGuard::new(name);
                self.step(db, recipe, id, reason);
            } else {
                let file_id = id.file_id;
                let mut current = Some((id, reason));
                recipe.in_file_task(file_id, &mut || {
                    while let Some((step_id, step_reason)) = current.take() {
                        {
                            let _serial = crate::profile::PhaseGuard::new(name);
                            self.step(db, recipe, step_id, step_reason);
                        }
                        self.file_queries(db);
                        self.rebase_kept_reads(db);
                        if (slice.yields() && self.interrupted())
                            || slice.over(self.stats.total_evaluations() - started)
                        {
                            break;
                        }
                        let Some((next_rank, next_file)) = self.worklist.peek_first_rank_and_file()
                        else {
                            break;
                        };
                        if next_file != file_id {
                            break;
                        }
                        if on_workers
                            && (!self.carried.is_empty()
                                || !self.loop_focus.is_empty()
                                || self.worklist.spans_files(next_rank)
                                || self
                                    .worklist
                                    .can_shard_single_file(next_rank, &self.serial_files))
                        {
                            break;
                        }
                        if let Some((next_id, next_reason)) = self.worklist.pop_first() {
                            if recipe.splits(next_id.kind) {
                                self.worklist.insert(next_id, next_reason);
                                break;
                            }
                            current = Some((next_id, next_reason));
                        }
                    }
                });
            }
        }
        self.cursor = None;
        self.superstep_sweep = None;
        crate::profile::phase("engine: rebase moved reads", || self.rebase_moved_reads(db));
        if check_settled() {
            self.report_unsettled(db);
        }
        if check_standing() {
            self.check_standing(db, recipe);
        }
        self.finish_diagnostic_writes(db, before_diagnostic_writes.take());
        true
    }

    /// Under `GLUALS_CHECK_SETTLED`, prints every derivation a settled run
    /// left with a read that no longer holds: a reader the run failed to
    /// queue.
    fn report_unsettled(&mut self, db: &mut DbIndex) {
        db.reader_graph_mut().forget_fingerprints();
        for id in db.reader_graph().recorded_derivations() {
            if matches!(
                id.kind,
                DerivationKind::Source | DerivationKind::Diagnostics
            ) {
                continue;
            }
            let moved = self.moved_reads(db, id);
            if !moved.is_empty() {
                eprintln!("[unsettled] {id:?} moved={moved:?}");
            }
        }
    }

    /// Files the queries filed since the last call and queues the readers of
    /// those that moved.
    fn file_queries(&mut self, db: &mut DbIndex) {
        let moved = file_queries(db);
        if !moved.is_empty() {
            self.readers_of(db, moved.iter());
        }
    }

    /// In worker supersteps: evaluates every entry queued at the first rank,
    /// each file's task on a worker thread on its own fork of the index as
    /// the superstep found it; work an evaluation queues for another file at
    /// the same rank waits for the next superstep. The root decides what each task runs, as
    /// [`Self::step`] does before it evaluates a group; a group that spans
    /// files runs in the task of the first file that queued one of its
    /// members. A group with a member in a serial file or the workspace, a
    /// query and workspace derivations run on the index after the barrier,
    /// the queries computed concurrently when the run is whole. A task
    /// evaluates its groups in order on its own fork of
    /// the index, recording against the reader graph as the superstep found
    /// it, and runs nothing more: what its writes move is found at the
    /// barrier, which installs the forks and files the records in file
    /// order before checking the readers of everything the tasks touched.
    ///
    /// Once a group ran, the superstep stops between two groups when
    /// [`StopSignal::reached`] says so. The groups it left unrun are carried:
    /// the next superstep runs them as decided, on the index as the groups
    /// that ran left it, before it takes the rank again, so a rank stopped
    /// often is decided once rather than once per stop. Deciding again could
    /// only drop a member decided stale whose reads moved back, which then
    /// runs once more than it had to and moves nothing, or add a co-producer
    /// a group gained, which the widened check after the group queues as for
    /// any group: the superstep is split, an order the run settles the same
    /// in. Entries queued meanwhile wait for the carried groups; a carried
    /// file that settles on the index since, and every carried group once the
    /// stage settles on the serial loop, is queued again instead.
    fn superstep_on_workers(&mut self, db: &mut DbIndex, recipe: &dyn Recipe, slice: Slice) {
        self.serial_cold_pos.clear();
        self.give_heap_back(db, slice);
        let Some(mut superstep) = self.plan_superstep(db, slice) else {
            return;
        };
        if !superstep.plans.is_empty() {
            self.start_tasks(db, &mut superstep, false);
            superstep.run_tasks(db, recipe);
        }
        self.finish_superstep(db, recipe, slice, superstep);
    }

    /// In a whole run over many files: gives back what the ranks before held
    /// when the run first reaches a later one, whose supersteps would
    /// otherwise start with it still taken.
    fn give_heap_back(&mut self, db: &DbIndex, slice: Slice) {
        if slice.yields() || self.evaluated.len() < 64 {
            return;
        }
        let Some(rank) = self.worklist.first_rank() else {
            return;
        };
        let reached = Some((db.analysis_stage(), rank));
        if reached > self.heap_given_back {
            self.heap_given_back = reached;
            crate::profile::phase("engine: give heap back", crate::purge_analysis_heap);
        }
    }

    /// Plans the superstep due next and leaves it to run outside the run
    /// while readers share the index ([`Self::take_detached`]): its tasks,
    /// then, once the next slice installs them, the entries it left to the
    /// root list.
    fn detach_superstep(&mut self, db: &mut DbIndex, slice: Slice) {
        let Some(mut superstep) = self.plan_superstep(db, slice) else {
            return;
        };
        if !superstep.plans.is_empty() {
            self.start_tasks(db, &mut superstep, true);
        }
        self.detached_files = superstep
            .plans
            .iter()
            .flat_map(TaskPlan::files)
            .chain(superstep.on_root.iter().map(|(file_id, _)| *file_id))
            .chain(superstep.root.iter().map(|(id, _)| id.file_id))
            .collect();
        self.detached = Some(Detached::Superstep(Box::new(superstep)));
    }

    /// What stops the superstep `slice` runs: nothing while cleared loops
    /// settle (see [`Self::plan_superstep`]).
    fn stop_signal(&self, slice: Slice) -> StopSignal {
        if self.loop_focus.is_empty() {
            StopSignal::new(slice, self.interrupt.as_ref())
        } else {
            StopSignal::new(Slice::Whole, None)
        }
    }

    /// Plans the next worker superstep: the groups the last one carried, or
    /// what each entry queued at the first rank comes to. `None` when there
    /// is nothing to run.
    ///
    /// Cleared loops settle on what each file's task saw of the others, so
    /// what one settles on must not follow from what else is queued or from
    /// when the run is stopped: each file's entries make one task, all in one
    /// superstep that runs whole.
    fn plan_superstep(&mut self, db: &mut DbIndex, slice: Slice) -> Option<Superstep> {
        let stop = self.stop_signal(slice);
        let settles_loops = !self.loop_focus.is_empty();
        if !self.carried.is_empty() {
            let carried = std::mem::take(&mut self.carried);
            let (plans, serial) = carried.into_iter().partition::<Vec<_>, _>(|plan| {
                !plan
                    .files()
                    .iter()
                    .any(|file_id| self.serial_files.contains(file_id))
            });
            self.requeue(serial);
            let rank = plans
                .first()
                .map(|plan| plan.groups[0].members[0].kind.rank())?;
            self.stats.supersteps += 1;
            return Some(Superstep {
                rank,
                plans,
                on_root: Vec::new(),
                root: Vec::new(),
                stop,
                tasks: None,
            });
        }
        let rank = self.worklist.first_rank()?;
        self.stats.supersteps += 1;
        let dispatching = crate::profile::PhaseGuard::new("superstep: dispatch");
        let mut plans = Vec::<TaskPlan>::new();
        let mut root = Vec::new();
        let mut on_root = Vec::new();
        let mut workspace = Vec::new();
        // Each member of a planned group, with the plan and position of its
        // group: the files of a group that spans several share one.
        let mut grouped = FxHashMap::<DerivationId, (usize, usize)>::default();
        let entries_limit = {
            #[cfg(test)]
            {
                TEST_SUPERSTEP_ENTRIES.with(|limit| limit.get().unwrap_or(SUPERSTEP_ENTRIES))
            }
            #[cfg(not(test))]
            {
                SUPERSTEP_ENTRIES
            }
        };
        let entries_limit = entries_limit.div_ceil(entry_weight(rank));
        let (taken, cut) = crate::profile::phase("dispatch: take rank", || {
            if settles_loops {
                return (self.worklist.take_rank(rank), None);
            }
            self.worklist
                .take_rank_bounded(rank, entries_limit, SUPERSTEP_MAX_FILES)
        });
        self.superstep_sweep = Some(match self.superstep_sweep {
            Some((prev_rank, None)) if prev_rank == rank => (rank, None),
            Some((prev_rank, Some(prev_cut))) if prev_rank == rank => {
                (rank, cut.map(|next| prev_cut.max(next)))
            }
            _ => (rank, cut),
        });
        let checked = crate::profile::phase("dispatch: check", || self.check_dispatch(db, &taken));
        for ((file_id, entries), checked) in taken.into_iter().zip(checked) {
            if file_id == crate::FileId::VIRTUAL {
                workspace = entries;
                continue;
            }
            if self.serial_files.contains(&file_id) {
                on_root.push((file_id, entries));
                continue;
            }
            let mut groups = Vec::<PlannedGroup>::new();
            let plan = plans.len();
            for ((id, reason), checked) in entries.into_iter().zip(checked) {
                if let Some(&(at_plan, at)) = grouped.get(&id) {
                    let planned = if at_plan == plan {
                        &mut groups[at]
                    } else {
                        &mut plans[at_plan].groups[at]
                    };
                    planned.entries.push((id, reason));
                    continue;
                }
                match self.decide(db, id, reason, checked) {
                    Dispatched::Settled => {}
                    Dispatched::Root => root.push((id, reason)),
                    Dispatched::Task(members, rerun) => {
                        // A group of one is its own entry, queued once.
                        if members.len() > 1 {
                            grouped.extend(
                                members.iter().map(|member| (*member, (plan, groups.len()))),
                            );
                        }
                        groups.push(PlannedGroup {
                            members,
                            rerun,
                            entries: vec![(id, reason)],
                        });
                    }
                }
            }
            if !groups.is_empty() {
                let shard_min = shard_min_for_rank(rank);
                if let Some((threshold, min_chunk)) = shard_min
                    && !settles_loops
                    && groups.len() > threshold
                    && groups
                        .iter()
                        .all(|g| g.members.len() == 1 && g.members[0].file_id == file_id)
                {
                    let chunk_size = groups.len().div_ceil(8).max(min_chunk);
                    let mut rest = groups;
                    while rest.len() > chunk_size {
                        let tail = rest.split_off(chunk_size);
                        plans.push(TaskPlan {
                            file_id,
                            groups: rest,
                        });
                        rest = tail;
                    }
                    if !rest.is_empty() {
                        plans.push(TaskPlan {
                            file_id,
                            groups: rest,
                        });
                    }
                } else {
                    plans.push(TaskPlan { file_id, groups });
                }
            }
        }
        drop(dispatching);
        root.extend(workspace);
        Some(Superstep {
            rank,
            plans,
            on_root,
            root,
            stop,
            tasks: None,
        })
    }

    /// Installs what `superstep`'s tasks ran, then runs the entries it left
    /// to the root list until its stop signal is reached.
    fn finish_superstep(
        &mut self,
        db: &mut DbIndex,
        recipe: &dyn Recipe,
        slice: Slice,
        superstep: Superstep,
    ) {
        let Superstep {
            rank,
            plans,
            on_root,
            root,
            stop,
            tasks,
        } = superstep;
        self.serial_cold_pos.clear();
        let mut touched_files = Vec::with_capacity(plans.len() + on_root.len());
        for plan in &plans {
            touched_files.extend(plan.files());
        }
        for (file_id, _) in &on_root {
            touched_files.push(*file_id);
        }
        if let Some(tasks) = tasks {
            if releases_before_install(rank) && self.releases_finished_files() {
                recipe.release_file_caches(rank, &self.finished_files(rank, &plans, &tasks));
            }
            self.install_tasks(db, recipe, slice, rank, plans, tasks);
        }
        let _root = crate::profile::PhaseGuard::new("superstep: root list");
        self.root_list_ran = Some(FxHashSet::default());
        for (file_id, entries) in on_root {
            if stop.reached() {
                for (id, reason) in entries {
                    self.worklist.insert(id, reason);
                }
                continue;
            }
            stop.progress();
            let deferred = self.worklist.take_file_at(rank, file_id);
            self.run_task(db, recipe, rank, file_id, entries);
            for (id, reason) in deferred {
                self.worklist.insert(id, reason);
            }
        }
        let mut root = root.into_iter().peekable();
        while let Some((id, reason)) = root.next() {
            if id.kind.is_query() {
                let mut queries = vec![(id, reason)];
                while let Some(query) = root.next_if(|(id, _)| id.kind.is_query()) {
                    queries.push(query);
                }
                let left = self.run_recorded_queries(db, recipe, slice, queries);
                self.run_root(db, recipe, &stop, left);
                continue;
            }
            self.run_root(db, recipe, &stop, vec![(id, reason)]);
        }
        self.root_list_ran = None;
        if !touched_files.is_empty() && self.releases_finished_files() {
            touched_files.sort_unstable();
            touched_files.dedup();
            let carried_files: FxHashSet<crate::FileId> =
                self.carried.iter().flat_map(TaskPlan::files).collect();
            touched_files.retain(|&file_id| {
                !carried_files.contains(&file_id)
                    && !self.worklist.has_file_at(rank, file_id)
                    && !self.next_round.has_file_at(rank, file_id)
            });
            if !touched_files.is_empty() {
                recipe.release_file_caches(rank, &touched_files);
            }
        }
    }

    /// Whether a superstep lets go of the memos of the files it finished: not
    /// while cleared loops settle, whose files run again until they do.
    fn releases_finished_files(&self) -> bool {
        self.loop_focus.is_empty()
    }

    /// The files every group of whose plans ran, with nothing queued at `rank`.
    fn finished_files(
        &self,
        rank: u8,
        plans: &[TaskPlan],
        tasks: &StartedTasks,
    ) -> Vec<crate::FileId> {
        let ran_all = |at: usize, plan: &TaskPlan| {
            let outcome = tasks.outcomes.as_ref().and_then(|ran| ran[at].0.as_ref());
            outcome.is_some_and(|outcome| outcome.groups.len() == plan.groups.len())
        };
        let (finished, cut) = plans
            .iter()
            .enumerate()
            .partition::<Vec<_>, _>(|(at, plan)| ran_all(*at, plan));
        let cut = cut
            .into_iter()
            .flat_map(|(_, plan)| plan.files())
            .collect::<FxHashSet<_>>();
        let mut files = finished
            .into_iter()
            .flat_map(|(_, plan)| plan.files())
            .filter(|file_id| !cut.contains(file_id) && !self.worklist.has_file_at(rank, *file_id))
            .collect::<Vec<_>>();
        files.sort_unstable();
        files.dedup();
        files
    }

    /// Whether `id`'s group already ran in the root list running now.
    fn ran_in_root_list(&self, id: DerivationId) -> bool {
        self.root_list_ran
            .as_ref()
            .is_some_and(|ran| ran.contains(&id))
    }

    /// Evaluates `entries` of the root list one at a time on the index, until
    /// `stop` is reached; the rest wait for the next superstep.
    fn run_root(
        &mut self,
        db: &mut DbIndex,
        recipe: &dyn Recipe,
        stop: &StopSignal,
        entries: Vec<(DerivationId, Reason)>,
    ) {
        for (id, reason) in entries {
            if self.ran_in_root_list(id) {
                continue;
            }
            if stop.reached() {
                self.worklist.insert(id, reason);
                continue;
            }
            stop.progress();
            self.file_queries(db);
            self.step(db, recipe, id, reason);
        }
    }

    /// Holds `id` until its kind's first stage when the run has not reached
    /// it. Returns whether it did.
    fn hold_for_stage(&mut self, db: &DbIndex, id: DerivationId, reason: Reason) -> bool {
        if db.analysis_stage() >= id.kind.first_stage() {
            return false;
        }
        self.held.park(id, reason);
        true
    }

    /// Decides what queued `id` comes to in a worker superstep: for a group
    /// a task runs, [`Self::commit_group`] does the rest
    /// of what [`Self::step`] does before it evaluates one once the task ran
    /// it. Deciding that a group runs changes nothing but the cursor, so an
    /// entry queued again is decided afresh.
    fn decide(
        &mut self,
        db: &mut DbIndex,
        id: DerivationId,
        reason: Reason,
        checked: Option<Checked>,
    ) -> Dispatched {
        if self.hold_for_stage(db, id, reason) {
            return Dispatched::Settled;
        }
        self.cursor = Some((id, None));
        if id.kind.is_query() {
            return Dispatched::Root;
        }
        let group = match checked {
            Some(Checked::Settled(staleness)) => {
                self.settle_staleness(db, id, staleness);
                None
            }
            Some(Checked::Stale(group)) => Some(group),
            None => self
                .needs_evaluation(db, id, reason)
                .then(|| co_producers(db, id)),
        };
        let Some(group) = group else {
            self.moved_from.take_settled_by(id);
            return Dispatched::Settled;
        };
        if group.iter().any(|member| {
            member.file_id == crate::FileId::VIRTUAL
                || self.serial_files.contains(&member.file_id)
                || self.cycle_members.contains(member)
        }) {
            return Dispatched::Root;
        }
        let rerun = self.stats.profiling()
            && group
                .iter()
                .all(|member| self.stats.distinct.contains(member));
        Dispatched::Task(group, rerun)
    }

    /// Commits the groups of `plans` that ran, the first of each plan's, as
    /// many as `committed` says. Returns the plans of the groups left.
    fn commit_plans(
        &mut self,
        settled: bool,
        plans: Vec<TaskPlan>,
        committed: Vec<(usize, CommittedRuns)>,
    ) -> Vec<TaskPlan> {
        let mut carried = Vec::new();
        for (plan, (ran, runs)) in plans.into_iter().zip(committed) {
            let TaskPlan {
                file_id,
                mut groups,
            } = plan;
            let unrun = groups.split_off(ran);
            let mut recorded = runs.recorded.into_iter().enumerate();
            let mut moved = runs.moved.into_iter().peekable();
            for group in &groups {
                self.commit_group(settled, group, &mut recorded, &mut moved);
            }
            if !unrun.is_empty() {
                carried.push(TaskPlan {
                    file_id,
                    groups: unrun,
                });
            }
        }
        carried
    }

    /// Does for `group`, which a task ran, what [`Self::step`] does before it
    /// evaluates one, in the order the groups were decided.
    fn commit_group(
        &mut self,
        settled: bool,
        group: &PlannedGroup,
        recorded: &mut impl Iterator<Item = (usize, bool)>,
        task_moved: &mut std::iter::Peekable<
            impl Iterator<Item = (usize, HashedKey, derivation::Fingerprint)>,
        >,
    ) {
        let (id, _) = group.entries[0];
        let group = &group.members;
        let has_moved_from = !self.moved_from.is_empty();
        for (member, (place, recorded)) in group.iter().zip(recorded) {
            if *member != id {
                self.stats
                    .requeue_cause(*member, "run with a queued co-producer");
            }
            self.unqueue(*member);
            self.stats.evaluated(*member);
            if member.kind.settles_loops() && self.loops.note_ran(*member) && recorded {
                self.loops.from_before.insert(*member);
            }
            if has_moved_from {
                self.settled_on_moved(*member);
            }
            let closes_loops = member.kind.closes_loops();
            let mut moved = Vec::new();
            while let Some((_, key, seen)) = task_moved.next_if(|(at, ..)| *at == place) {
                if closes_loops {
                    Moved::new(key.into_key(), seen, settled).note_in(&mut moved);
                }
            }
            self.settled_on(*member, moved);
        }
        let first_file = group[0].file_id;
        self.evaluated.insert(first_file);
        let mut cross_file = false;
        for member in &group[1..] {
            if member.file_id != first_file {
                cross_file = true;
                self.evaluated.insert(member.file_id);
            }
        }
        if cross_file {
            self.stats.cross_file_groups += 1;
        }
    }

    /// Counts a run in a superstep task of `member`, filed in `slot`.
    fn count_task_run(&mut self, member: DerivationId, slot: Option<u32>) {
        let runs = &mut self.stage_runs.of(member, slot).in_tasks;
        *runs = runs.saturating_add(1);
        self.stats.note_runs(member, *runs);
        // A loop that keeps moving under supersteps, where a task runs
        // only what was queued before it began, settles as the serial
        // loop settles it: its file's work runs to quiescence on the
        // index, and if that does not settle it, the stage's work does.
        // While cleared loops settle, others in the file keep to their task.
        if *runs > SUPERSTEP_RUN_LIMIT {
            if !self.loop_focus.is_empty() {
                self.cycle_members.insert(member);
            } else if self.serial_files.insert(member.file_id) {
                self.stats.serial_files += 1;
            }
        }
        if *runs > 4 * SUPERSTEP_RUN_LIMIT && !self.serial_stage {
            self.serial_stage = true;
            self.stats.serial_stages += 1;
        }
    }

    /// Whether each of the entries `taken` from files at a rank needs
    /// evaluating, and the group it runs with if it does, found on worker
    /// threads while nothing is being edited or recorded: [`Self::decide`]
    /// asks the same of the index as it stands, which deciding leaves as it
    /// is. `None` for an entry `decide` decides otherwise.
    fn check_dispatch(
        &self,
        db: &DbIndex,
        taken: &[(crate::FileId, Vec<(DerivationId, Reason)>)],
    ) -> Vec<Vec<Option<Checked>>> {
        if derivation::recording() {
            return taken
                .iter()
                .map(|(_, entries)| entries.iter().map(|_| None).collect())
                .collect();
        }
        let stage = db.analysis_stage();
        let edits = &self.edits;
        super::parallel::at_barrier(|| {
            par::map_ref(taken, 1, |(_, entries)| {
                par::map_ref(entries, KEYS_PER_JOB, |(id, reason)| {
                    if stage < id.kind.first_stage() || id.kind.is_query() {
                        return None;
                    }
                    Some(match staleness(db, edits, *id, *reason) {
                        Staleness::Stale => Checked::Stale(co_producers(db, *id)),
                        settled => Checked::Settled(settled),
                    })
                })
            })
        })
    }

    /// Snapshots the index and the reader graph for `superstep`'s tasks. Tasks
    /// that run detached do so while readers share the index; they stop only
    /// for an interrupt.
    fn start_tasks(&mut self, db: &mut DbIndex, superstep: &mut Superstep, detaching: bool) {
        let _snapshotting = crate::profile::PhaseGuard::new("superstep: snapshot");
        // Tasks lend no table, so stage rules that moved are marked here.
        let moved_rules = std::mem::take(self.moved_rules.get_mut());
        db.reader_graph_mut().mark_written(&moved_rules);
        self.note_reads_before(
            db,
            superstep
                .plans
                .iter()
                .flat_map(|plan| &plan.groups)
                .flat_map(|group| group.members.iter().copied()),
        );
        if detaching && self.loop_focus.is_empty() {
            superstep.stop = StopSignal::new(Slice::Whole, None);
            superstep.stop.interrupt = self.interrupt.clone();
        }
        let quarantine = db.reader_graph_mut().quarantine_releases();
        let snapshot = derivation::RecordingSnapshot::new(
            db.reader_graph_shared(),
            quarantine.started(),
            db.queries().ready_outputs(),
        );
        superstep.tasks = Some(StartedTasks {
            finishing: self.finishing_tasks(superstep.rank, &superstep.plans),
            frozen: db.fork(),
            snapshot: Some(snapshot),
            quarantine,
            cost: self.task_costs.estimates(superstep.rank, &superstep.plans),
            profiling: self.stats.profiling(),
            outcomes: None,
        });
    }

    /// For each of `plans`, whether running all of it finishes its file at
    /// `rank`: no other plan touches the file, and nothing of it is queued.
    fn finishing_tasks(&self, rank: u8, plans: &[TaskPlan]) -> Vec<bool> {
        if !releases_before_install(rank) || !self.releases_finished_files() {
            return vec![false; plans.len()];
        }
        let mut tasks_of = FxHashMap::<crate::FileId, usize>::default();
        for file_id in plans.iter().flat_map(TaskPlan::files) {
            *tasks_of.entry(file_id).or_default() += 1;
        }
        plans
            .iter()
            .map(|plan| {
                tasks_of[&plan.file_id] == 1 && !self.worklist.has_file_at(rank, plan.file_id)
            })
            .collect()
    }

    /// Installs the forks of the tasks that ran and files what they
    /// recorded, in file order. The groups left unrun are carried to the
    /// next superstep.
    fn install_tasks(
        &mut self,
        db: &mut DbIndex,
        recipe: &dyn Recipe,
        slice: Slice,
        rank: u8,
        plans: Vec<TaskPlan>,
        tasks: StartedTasks,
    ) {
        let StartedTasks {
            mut frozen,
            snapshot,
            quarantine,
            profiling,
            outcomes,
            ..
        } = tasks;
        drop(snapshot);
        let outcomes = outcomes.unwrap_or_else(|| {
            plans
                .iter()
                .map(|_| (None, std::time::Duration::ZERO))
                .collect()
        });
        let outcomes = plans
            .iter()
            .zip(outcomes)
            .map(|(plan, (outcome, elapsed))| {
                if let Some(outcome) = &outcome {
                    self.task_costs
                        .observe(rank, plan.file_id, outcome.groups.len(), elapsed);
                }
                outcome
            })
            .collect::<Vec<_>>();
        if crate::profile::tracing_evaluations() {
            for (plan, outcome) in plans.iter().zip(&outcomes) {
                let ran = outcome.as_ref().map_or(0, |outcome| outcome.groups.len());
                for group in &plan.groups[..ran] {
                    let (id, reason) = group.entries[0];
                    self.trace_evaluation(db, id, reason);
                }
            }
        }
        let mut committed = Vec::with_capacity(plans.len());
        let mut forks = Vec::with_capacity(outcomes.len());
        let mut recorded = Vec::with_capacity(outcomes.len());
        let mut ran_in = Vec::with_capacity(outcomes.len());
        for (plan, outcome) in plans.iter().zip(outcomes) {
            let Some(outcome) = outcome else {
                committed.push((0, CommittedRuns::default()));
                continue;
            };
            let TaskOutcome {
                mut fork,
                recording,
                groups,
                committed: runs,
                touched,
                reruns,
            } = outcome;
            committed.push((groups.len(), runs));
            fork.release_reader_graph();
            forks.push(fork);
            recorded.push(RecordedTask {
                recording,
                groups,
                touched,
            });
            ran_in.push((plan.file_id, reruns));
        }
        self.stats.superstep_tasks += ran_in.len();
        let settled = db.analysis_stage() == AnalysisStage::Closed;
        // Three parts, none of which reads what another writes: the forks
        // install into the index, what the tasks recorded is filed in the
        // reader graph, held out of the index meanwhile, and the engine notes
        // what ran.
        frozen.release_reader_graph();
        let graph = std::mem::take(db.reader_graph_mut());
        let commit = || {
            let _committing = crate::profile::PhaseGuard::new("superstep: commit");
            self.commit_plans(settled, plans, committed)
        };
        let install = || {
            let _installing = crate::profile::PhaseGuard::new("superstep: install");
            let installed =
                crate::profile::phase("install: tasks", || db.install_tasks(&frozen, forks));
            drop(frozen);
            crate::profile::phase("install: flatten", || db.flatten_installs());
            installed
        };
        let file = || {
            let _filing = crate::profile::PhaseGuard::new("superstep: file records");
            file_recorded(graph, quarantine, recorded)
        };
        let mut installed = None;
        let mut filed = None;
        let barrier = crate::profile::PhaseGuard::new("superstep: barrier");
        let carried = super::parallel::barrier_scope(|scope| {
            scope.spawn(|_| installed = Some(install()));
            scope.spawn(|_| filed = Some(file()));
            commit()
        });
        drop(barrier);
        let installed = installed.expect("the install ran");
        let FiledTasks {
            graph,
            tasks: filed,
            on_root,
            mut unowned,
            written_slots,
            dropped_producers,
            ran,
            resolved,
            new_guesses,
        } = filed.expect("the filing ran");
        self.loops.new_guesses.extend(new_guesses);
        *db.reader_graph_mut() = graph;
        let tasks = ran_in
            .into_iter()
            .zip(filed)
            .zip(installed)
            .map(|(((file_id, reruns), (groups, touched)), conflicts)| {
                if !conflicts.is_empty() {
                    self.stats.conflicting_tasks += 1;
                }
                for field in &conflicts {
                    *self.stats.task_conflicts.entry(field).or_default() += 1;
                }
                (file_id, groups, touched, reruns, !conflicts.is_empty())
            })
            .collect::<Vec<_>>();
        let graph = db.reader_graph();
        let members = super::parallel::at_barrier(|| {
            par::map_ref(&tasks, 1, |(_, groups, ..)| {
                groups
                    .iter()
                    .flat_map(|group| &group.members)
                    .map(|member| (*member, graph.deriv_slot(member)))
                    .collect::<Vec<_>>()
            })
        });
        for (member, slot) in members.into_iter().flatten() {
            self.count_task_run(member, slot);
        }
        if !self.loops.removed_outputs.is_empty() {
            for member in tasks
                .iter()
                .flat_map(|(_, groups, ..)| groups.iter().flat_map(|group| &group.members))
            {
                if member.kind.settles_loops() && self.is_rebuilt(member) {
                    self.settled_on_removed(db, *member);
                }
            }
        }
        for (_, groups, ..) in &tasks {
            for group in groups {
                if let Some(started) = group.elapsed.filter(|_| profiling) {
                    for member in &group.members {
                        self.stats
                            .timed_evaluation(*member, started / group.members.len() as u32);
                    }
                    self.stats
                        .timed(group.members[0].kind, started, usize::from(group.rerun), 1);
                }
            }
        }
        let checking = crate::profile::PhaseGuard::new("superstep: readers of");
        let resolved = resolved
            .into_iter()
            .map(|(slot, task, at)| (&tasks[task as usize].2[at as usize], slot))
            .collect::<Vec<_>>();
        let touched = || tasks.iter().flat_map(|(_, _, touched, ..)| touched);
        derivation::advance_write_generation();
        if !self.edits.before_mut().is_empty() {
            let graph = db.reader_graph();
            let before_edits = self.edits.before_mut();
            for key in touched() {
                forget_before_edits(before_edits, graph, key);
            }
            for &slot in &written_slots {
                if let Some(key) = graph.live_key(slot) {
                    forget_before_edits(before_edits, graph, &HashedKey::new(key.clone()));
                }
            }
        }
        self.queued_while_installing = Some((ran, Vec::new()));
        crate::profile::phase("readers: touched", || {
            if db.reader_graph().has_diagnostics() {
                self.diagnostic_writes.extend(touched().filter_map(|key| {
                    key.owning_file()
                        .filter(|owner| db.reader_graph().has_file_diagnostics(*owner))
                        .map(|_| key.clone())
                }));
            }
            let touched_refs = if self.touched_keys.is_some() {
                let mut keys = touched().collect::<Vec<_>>();
                keys.sort_unstable_by_key(|key| key.hash());
                keys.dedup();
                keys
            } else {
                Vec::new()
            };
            self.readers_of_resolved(db, &touched_refs, &resolved);
        });
        let (ran, queued) = self.queued_while_installing.take().unwrap_or_default();
        crate::profile::phase("readers: note cycles", || {
            self.note_cycles(db, &ran, &dropped_producers, queued)
        });
        drop(checking);
        let _after = crate::profile::PhaseGuard::new("superstep: after");
        let mut cold_pos = FxHashMap::<DerivationId, (usize, usize, usize)>::default();
        for (task_idx, (_, groups, _, _, conflicted)) in tasks.iter().enumerate() {
            if *conflicted {
                continue;
            }
            for group in groups {
                if group.reran_in_task || !group.all_fresh {
                    continue;
                }
                for (member_idx, &member) in group.members.iter().enumerate() {
                    cold_pos.insert(member, (task_idx, group.exec_seq, member_idx));
                }
            }
        }
        let widened = super::parallel::at_barrier(|| {
            par::map_indices(tasks.len(), 1, |task_idx| {
                let (_, groups, _, _, conflicted) = &tasks[task_idx];
                groups
                    .iter()
                    .filter(|group| {
                        widened(db, &group.members)
                            && !(!*conflicted
                                && cold_group_already_canonical(
                                    db,
                                    task_idx,
                                    &group.members,
                                    &cold_pos,
                                    &dropped_producers,
                                ))
                    })
                    .map(|group| group.members[0])
                    .collect::<Vec<_>>()
            })
        });
        for ((_, _, _, reruns, _), widened) in tasks.iter().zip(widened) {
            for id in widened {
                self.stats.requeue_cause(id, "group widened");
                self.worklist.insert(id, Reason::Changed);
            }
            for id in reruns {
                self.stats
                    .requeue_cause(*id, "wrote a type under a fallback it may have read");
                self.worklist.insert(*id, Reason::Changed);
            }
        }
        // What a group sent to the root list wrote went in with its task but
        // no record owns it, so no reset would take it back: it starts over
        // from the source layer, computed again by the group and every other
        // producer of it.
        if !unowned.is_empty() {
            derivation::dedup_keys(&mut unowned);
            let rerun = on_root
                .iter()
                .flat_map(|(members, _)| members)
                .collect::<FxHashSet<_>>();
            let producers = unowned
                .iter()
                .flat_map(|key| db.reader_graph().producers(key))
                .filter(|producer| {
                    producer.kind != DerivationKind::Source && !rerun.contains(producer)
                })
                .collect::<BTreeSet<_>>();
            let reset = derivation::capture_writes(|| {
                for key in &unowned {
                    db.reset_fact(key);
                }
            })
            .into_iter()
            .collect::<Vec<_>>();
            // `reset_fact` moves values without marking them written, so their
            // cached fingerprints are forgotten here; a superstep's written
            // keys were forgotten when it marked them.
            for key in &reset {
                db.reader_graph().forget_fingerprint(key);
            }
            self.forget_installed(db, &unowned, &reset);
            self.readers_of(db, unowned.iter().chain(reset.iter()));
            for producer in producers {
                self.stats
                    .requeue_cause(producer, "produces a key a root-list group wrote");
                self.worklist.insert(producer, Reason::Changed);
            }
        }
        // A group that read a query the snapshot had no answer for runs again
        // in the next superstep, once the queries it read are computed here,
        // together; one still lacking an answer after that runs here, where
        // queries are computed as they are read.
        let mut unanswered = Vec::new();
        let mut on_root_runs = Vec::new();
        for (members, queries) in on_root {
            let deferrals = self.query_deferrals.entry(members[0]).or_default();
            if !queries.is_empty() && *deferrals < QUERY_DEFERRALS {
                *deferrals += 1;
                unanswered.extend(
                    queries
                        .iter()
                        .filter(|key| db.queries().ready_fingerprint(key.key()).is_none())
                        .map(|key| db.queries().id_of(key.key())),
                );
                self.stats
                    .requeue_cause(members[0], "read a query the snapshot had no answer for");
                self.worklist.insert(members[0], Reason::Changed);
                continue;
            }
            on_root_runs.push(members);
        }
        unanswered.sort_unstable();
        unanswered.dedup();
        let unanswered = unanswered
            .into_iter()
            .map(|query| (query, Reason::Changed))
            .collect();
        for (query, reason) in self.run_recorded_queries(db, recipe, slice, unanswered) {
            self.file_queries(db);
            self.step(db, recipe, query, reason);
        }
        for id in on_root_runs.into_iter().flatten() {
            self.file_queries(db);
            self.step(db, recipe, id, Reason::Changed);
        }
        // A task installed over an earlier task's change left a value that
        // lacks what one of them wrote: every producer of a primary key both
        // touched runs again here, which resets the key and computes it from
        // all its producers.
        let _repairing = crate::profile::PhaseGuard::new("superstep: conflict repair");
        let mut touched_before = FxHashSet::<&HashedKey>::default();
        let mut again = BTreeSet::new();
        let last_conflicted = tasks
            .iter()
            .rposition(|(.., conflicted)| *conflicted)
            .map_or(0, |at| at + 1);
        for (_, _, touched, _, conflicted) in &tasks[..last_conflicted] {
            if *conflicted {
                for key in touched
                    .iter()
                    .filter(|key| key.is_primary() && touched_before.contains(*key))
                {
                    again.extend(
                        db.reader_graph()
                            .producers(key)
                            .filter(|producer| producer.kind != DerivationKind::Source),
                    );
                }
            }
            touched_before.extend(touched);
        }
        let mut ran = FxHashSet::default();
        for id in again {
            if ran.contains(&id) {
                continue;
            }
            ran.extend(co_producers(db, id));
            self.file_queries(db);
            self.step(db, recipe, id, Reason::Changed);
        }
        self.carried = carried;
    }

    /// Queues again every entry the carried groups took.
    fn requeue_carried(&mut self) {
        let carried = std::mem::take(&mut self.carried);
        self.requeue(carried);
    }

    /// Queues again every entry `plans`' groups took.
    fn requeue(&mut self, plans: Vec<TaskPlan>) {
        for (id, reason) in plans
            .into_iter()
            .flat_map(|plan| plan.groups)
            .flat_map(|group| group.entries)
        {
            self.worklist.insert(id, reason);
        }
    }

    /// Notes the cycles among the derivations a superstep `ran`: one of them
    /// `queued` by a key one of them produces, or `produced_before` the
    /// superstep, reaches that producer. The members of a loop of reaches
    /// whose outputs alternate run on the index from then on (see
    /// [`Self::cycle_members`]).
    fn note_cycles(
        &mut self,
        db: &DbIndex,
        ran: &FxHashSet<DerivationId>,
        produced_before: &FxHashMap<derivation::KeyIdx, Vec<DerivationId>>,
        queued: Vec<(DerivationId, HashedKey)>,
    ) {
        let graph = db.reader_graph();
        let mut reaches = FxHashMap::<DerivationId, Vec<DerivationId>>::default();
        for (reader, key) in queued {
            let before = std::iter::once(key.clone())
                .chain(key.base().map(HashedKey::new))
                .filter_map(|key| graph.find_slot(&key))
                .filter_map(|slot| produced_before.get(&slot))
                .flatten()
                .copied();
            let suppliers = graph.suppliers_of_fact(&key).chain(before);
            for producer in suppliers.map(DerivationId::evaluator) {
                if producer != reader && ran.contains(&producer) {
                    reaches.entry(reader).or_default().push(producer);
                }
            }
        }
        for component in loops_of(&reaches) {
            // Every member's history advances, whichever alternates first.
            let alternates = component.iter().fold(false, |any, member| {
                self.outputs_alternate(db, *member) | any
            });
            if alternates {
                self.stats.cycle_members += component
                    .into_iter()
                    .filter(|member| self.cycle_members.insert(*member))
                    .count();
            }
        }
    }

    /// Records the fingerprint of what `member` produces now, and returns
    /// whether it is what it produced two cycles back but not one: its
    /// outputs alternate. A cycle that only grows its facts never returns to
    /// an earlier state.
    fn outputs_alternate(&mut self, db: &DbIndex, member: DerivationId) -> bool {
        let now = outputs_fingerprint(db, member);
        let history = self.cycle_outputs.entry(member).or_default();
        let alternates = history[0] == Some(now) && history[1] != Some(now);
        *history = [history[1], Some(now)];
        alternates
    }

    /// Forgets inference and pre-edit fingerprints of facts moved by the
    /// installed tasks. A written key's current fingerprint was forgotten
    /// when it was marked, or, when it was written without a mark, by the
    /// caller before it queues the key's readers.
    fn forget_installed(&mut self, db: &DbIndex, touched: &[HashedKey], written: &[HashedKey]) {
        let graph = db.reader_graph();
        touched
            .par_iter()
            .for_each(|key| graph.forget_fingerprint(key));
        derivation::advance_write_generation();
        let before_edits = self.edits.before_mut();
        if !before_edits.is_empty() {
            for key in touched.iter().chain(written) {
                forget_before_edits(before_edits, graph, key);
            }
        }
    }

    /// Evaluates `entries` of `file_id` and what they queue in the file at
    /// `rank`, to quiescence. Returns every derivation it took.
    fn run_task(
        &mut self,
        db: &mut DbIndex,
        recipe: &dyn Recipe,
        rank: u8,
        file_id: crate::FileId,
        entries: Vec<(DerivationId, Reason)>,
    ) -> Vec<DerivationId> {
        let mut local = Queue::new(self.worklist.schedule);
        for (id, reason) in entries {
            if !self.ran_in_root_list(id) {
                local.insert(id, reason);
            }
        }
        let mut ran = Vec::new();
        self.task = Some(file_id);
        super::parallel::in_task(&[file_id], || {
            while let Some((id, reason)) = local.pop_first() {
                ran.push(id);
                self.file_queries(db);
                self.step(db, recipe, id, reason);
                for (id, reason) in self.worklist.take_file_at(rank, file_id) {
                    local.insert(id, reason);
                }
            }
        });
        self.task = None;
        ran
    }

    /// Evaluates the queued `id` if it is due and stale: the work of one pop of
    /// [`Self::run`].
    fn step(&mut self, db: &mut DbIndex, recipe: &dyn Recipe, id: DerivationId, reason: Reason) {
        if self.hold_for_stage(db, id, reason) {
            return;
        }
        self.cursor = Some((id, Some(reason)));
        let stale = crate::profile::phase("engine: stale check", || {
            self.needs_evaluation(db, id, reason)
        });
        if !stale || !self.admit_run(db, id) {
            self.moved_from.take_settled_by(id);
            if id.kind.is_query() {
                db.queries().set_stale(id, false);
            }
            return;
        }
        self.trace_evaluation(db, id, reason);
        let group = crate::profile::phase("engine: co-producers", || co_producers(db, id));
        self.note_reads_before(db, group.iter().copied());
        if group.len() == 1 && self.task.is_none() && recipe.splits(id.kind) {
            crate::profile::phase("engine: batch", || self.run_batch(db, id, recipe));
            self.queue_reruns();
            return;
        }
        let rerun = self.stats.profiling()
            && group
                .iter()
                .all(|member| self.stats.distinct.contains(member));
        for member in &group {
            if *member != id {
                self.stats
                    .requeue_cause(*member, "run with a queued co-producer");
            }
            self.unqueue(*member);
            if let Some(ran) = &mut self.root_list_ran {
                ran.insert(*member);
            }
            self.stats.evaluated(*member);
            if member.kind.settles_loops()
                && self.loops.note_ran(*member)
                && db.reader_graph().contains(*member)
            {
                self.loops.from_before.insert(*member);
            }
            self.settled_on_moved(*member);
        }
        self.evaluated.extend(
            group
                .iter()
                .map(|member| member.file_id)
                .filter(|file_id| *file_id != crate::FileId::VIRTUAL),
        );
        let rebuilt = group
            .iter()
            .copied()
            .filter(|member| member.kind.settles_loops() && self.is_rebuilt(member))
            .collect::<Vec<_>>();
        let guesses = |db: &DbIndex| {
            group
                .iter()
                .filter(|member| member.kind == DerivationKind::LocalFallbacks)
                .flat_map(|member| settled_by(db, *member))
                .collect::<Vec<_>>()
        };
        let guessed_before = guesses(db);
        let all_fresh = group.len() == 1 && !db.reader_graph().contains(id);
        let started = self.stats.profiling().then(std::time::Instant::now);
        let touched = crate::profile::phase("engine: evaluate", || {
            self.evaluate_group(db, &group, recipe)
        });
        if all_fresh {
            self.serial_cold_seq += 1;
            self.serial_cold_pos.insert(id, self.serial_cold_seq);
        } else {
            for member in &group {
                self.serial_cold_pos.remove(member);
            }
        }
        let new_guesses = guesses(db)
            .into_iter()
            .filter(|guess| !guessed_before.contains(guess));
        self.loops.new_guesses.extend(new_guesses);
        for member in &group {
            if self.back_edges.remove(member)
                && self.outputs_alternate(db, *member)
                && self.cycle_members.insert(*member)
            {
                self.stats.cycle_members += 1;
            }
        }
        if let Some(started) = started {
            let elapsed = started.elapsed();
            for member in &group {
                self.stats
                    .timed_evaluation(*member, elapsed / group.len() as u32);
            }
            self.stats.timed(id.kind, elapsed, usize::from(rerun), 1);
            for member in &group {
                for key in db.reader_graph().reads_of(*member) {
                    *self.stats.reads.entry(variant_name(key)).or_default() += 1;
                }
            }
        }
        self.queue_reruns();
        // A member that now shares a key with a derivation outside the
        // group ran without it; the next evaluation takes both, unless every
        // member of the full group already ran fresh in canonical order.
        if widened(db, &group)
            && !(all_fresh && serial_cold_group_already_canonical(db, id, &self.serial_cold_pos))
        {
            // Again in this round: nothing ran after it yet.
            self.stats.requeue_cause(id, "group widened");
            self.worklist.insert(id, Reason::Changed);
        }
        crate::profile::phase("engine: readers of", || self.readers_of(db, touched.iter()));
        for member in rebuilt {
            self.settled_on_removed(db, member);
        }
    }

    /// Notes that what `ran`, of a rebuilt file, settled, settled before the
    /// run on what the removed derivations it reads wrote, unless its loop
    /// was cleared before release since: settled from nothing after the
    /// removal, it holds nothing the removed derivations supplied.
    fn settled_on_removed(&mut self, db: &DbIndex, ran: DerivationId) {
        if self.loops.removed_outputs.is_empty() {
            return;
        }
        for member in settled_by(db, ran) {
            if self.cleared_parked.contains(&member) {
                continue;
            }
            let removed = db
                .reader_graph()
                .reads_of(member)
                .filter_map(|key| {
                    let seen = *self.loops.removed_outputs.get(key)?;
                    Some(Moved::new(key.clone(), seen, true))
                })
                .collect::<Vec<_>>();
            self.settled_on(member, removed);
        }
    }

    /// Notes that what `ran` settled, about to run, settles on what moved
    /// under it since it last did.
    fn settled_on_moved(&mut self, ran: DerivationId) {
        for (member, moved) in self.moved_from.take_settled_by(ran) {
            self.settled_on(member, moved);
        }
    }

    /// Has the reads loop members made on the way and no more see what stands
    /// (see [`derivation::ReaderGraph::restart_loops`]), noting each
    /// that moved as settled on.
    fn rebase_kept_reads(&mut self, db: &mut DbIndex) {
        if !db.reader_graph().has_kept_reads() {
            return;
        }
        let kept = db.reader_graph_mut().take_kept_reads();
        for &(reader, slot) in &kept {
            let stands = db
                .reader_graph()
                .slot_fingerprint(slot, |key| db.fact_fingerprint(key));
            let moved = db.reader_graph_mut().rebase_kept_read(reader, slot, stands);
            if let Some((key, seen)) = moved {
                self.settled_on(reader, vec![Moved::new(key, seen, false)]);
            }
        }
        db.reader_graph_mut()
            .note_kept_reads_rebased(kept.into_iter().map(|(reader, _)| reader));
    }

    /// Notes that `member` settled on what it saw of each fact in `moved`.
    fn settled_on(&mut self, member: DerivationId, moved: Vec<Moved>) {
        if moved.is_empty() {
            return;
        }
        let settled_on = self.loops.settled_on.entry(member).or_default();
        if settled_on.is_empty() {
            *settled_on = moved;
            return;
        }
        for moved in moved {
            moved.note_in(settled_on);
        }
    }

    /// At quiescence, once no source layer is left to rebuild, clears every
    /// loop of statements, closed directly or through the passes that run
    /// once statements settle (see [`DerivationKind::closes_loops`]), that the
    /// run changed (see [`NetMoves::loop_changed`]) and that is not cleared
    /// already (see [`LoopChecks::settled_alone`]): each member's primary
    /// outputs go back to the source layer, they run again with whatever
    /// shares one, and the run starts over from the first stage. A first load
    /// clears every loop it finds, so what a loop holds follows from what its
    /// members read from outside it alone, whatever ran before. Returns
    /// whether it cleared any; one that cleared none clears for good the loops
    /// cleared at quiescence since the last that did not.
    fn clear_loops(&mut self, db: &mut DbIndex) -> bool {
        let found = self.take_found_loops().unwrap_or_else(|| {
            crate::profile::phase("engine: loops", || {
                self.loops
                    .search(db, &self.edits, &derivation::Stop::never())
            })
        });
        self.loops.since_search = None;
        self.loops.settled_early.extend(found.settled_early);
        if crate::profile::tracing_evaluations() {
            let moves = self.loops.net_moves(&self.edits, None, None);
            for root in &found.roots {
                let moved = self
                    .loops
                    .settled_on
                    .get(root)
                    .into_iter()
                    .flatten()
                    .filter(|moved| moves.moved(db, *root, moved))
                    .map(|moved| {
                        format!(
                            "{:?} seen={} landed_late={} removed={:?} from_before={}",
                            moved.key,
                            moved.seen(),
                            moved.landed_late(),
                            self.loops.removed_outputs.get(&moved.key),
                            self.loops.from_before.contains(root)
                        )
                    })
                    .collect::<Vec<_>>();
                self.trace(db, *root, "loop root", &moved);
            }
        }
        if found.loops.is_empty() {
            db.reader_graph_mut().leave_read_loops();
            self.loops.commit_cleared();
            self.loops.settled_on.clear();
            self.rejoin_split_loops(db);
            return false;
        }
        self.loops.since_search = Some(SinceSearch {
            left: found.left,
            ..SinceSearch::default()
        });
        self.clear(db, found.loops, &found.looped, true);
        true
    }

    /// What a search run outside the run found, if the run has evaluated
    /// nothing since.
    fn take_found_loops(&mut self) -> Option<FoundLoops> {
        let (evaluated, found) = self.found_loops.take()?;
        (evaluated == self.stats.total_evaluations()).then_some(found)
    }

    /// Leaves the search for loops to clear to run outside the run while
    /// readers share the index ([`Self::take_detached`]).
    fn detach_loop_search(&mut self) {
        self.detached = Some(Detached::LoopSearch(Box::new(LoopSearch {
            checks: std::mem::take(&mut self.loops),
            edits: std::mem::take(&mut self.edits),
            interrupt: self.interrupt.clone(),
            found: None,
        })));
    }

    fn restore_loop_search(&mut self, search: LoopSearch) {
        self.loops = search.checks;
        self.edits = search.edits;
        self.found_loops = search
            .found
            .map(|found| (self.stats.total_evaluations(), found));
    }

    /// Once a focus or a loop settled, before the waiting work `released` is
    /// queued: clears the loops [`Self::clear_loops`] would clear once that
    /// work ran that have a member among it, if none of that work, nor a
    /// source layer still to rebuild, lies upstream of them. Run first, their
    /// members would settle on what the loops held, and so would whatever
    /// reads them, all to run again once the loops are cleared. A loop cleared
    /// here that a fact from outside moves under after all is cleared once
    /// more at quiescence, so what it holds never rests on how far that work
    /// had settled. Returns whether it cleared any.
    fn clear_parked_loops(&mut self, db: &mut DbIndex, released: &[DerivationId]) -> bool {
        if released.is_empty() {
            return false;
        }
        let parked_roots = released
            .iter()
            .flat_map(|reader| settled_by(db, *reader))
            .filter(|reader| {
                reader.kind.closes_loops() && db.reader_graph().outputs_of(*reader).next().is_some()
            })
            .collect::<Vec<_>>();
        if parked_roots.is_empty() {
            return false;
        }
        let parked = released
            .iter()
            .flat_map(|reader| settled_by(db, *reader))
            .collect::<FxHashSet<_>>();
        // A loop cleared since the last check that cleared none settles at
        // quiescence.
        let pending = self
            .loops
            .pending_loops
            .iter()
            .flat_map(|lp| &lp.members)
            .copied()
            .collect::<FxHashSet<_>>();
        let moves = self.loops.net_moves(&self.edits, None, None);
        let moved_since = |member: DerivationId| {
            let parked = parked.contains(&member);
            parked.then(|| self.moved_from.get(member)).flatten()
        };
        let clears = |lp: &[DerivationId]| {
            lp.iter().any(|member| {
                !self.loops.cleared.contains(member)
                    && !self.cleared_parked.contains(member)
                    && !pending.contains(member)
            }) && moves.loop_moved_from_outside(db, lp, moved_since)
                && !with_co_producers(db, lp.iter().copied())
                    .into_iter()
                    .all(|member| self.reads_as_before(db, member))
        };
        let stop = derivation::Stop::never();
        // The search below clears only loops with a member among
        // `parked_roots`, so it runs only if one of theirs is to be cleared.
        let candidates = {
            let _pre = crate::profile::PhaseGuard::new("release: loops precheck");
            db.reader_graph()
                .read_loops(
                    with_co_producers(db, parked_roots),
                    DerivationKind::closes_loops,
                    clears,
                    &stop,
                )
                .into_iter()
                .filter(|lp| lp.iter().any(|member| parked.contains(member)))
                .collect::<Vec<_>>()
        };
        if self
            .loops_ahead_of_waiting(db, released, candidates)
            .is_empty()
        {
            return false;
        }
        // Statements that settled on a moved fact root loops too, so a loop
        // downstream of one of theirs waits for it.
        let roots = {
            let _roots = crate::profile::PhaseGuard::new("release: loops roots");
            net_moved_members(
                db,
                &moves,
                parked
                    .iter()
                    .filter_map(|reader| Some((reader, self.moved_from.get(*reader)?)))
                    .chain(&self.loops.settled_on),
                |_, _| true,
            )
        };
        if roots.is_empty() {
            return false;
        }
        let mut looped = FxHashSet::default();
        let loops = {
            let _search = crate::profile::PhaseGuard::new("release: loops search");
            db.reader_graph().read_loops(
                with_co_producers(db, roots),
                DerivationKind::closes_loops,
                |lp| {
                    looped.extend(lp.iter().copied());
                    clears(lp)
                },
                &stop,
            )
        };
        let loops = loops
            .into_iter()
            .filter(|lp| lp.iter().any(|member| parked.contains(member)))
            .collect::<Vec<_>>();
        let loops = self.loops_ahead_of_waiting(db, released, loops);
        if loops.is_empty() {
            return false;
        }
        self.stats.loops_cleared_parked += loops.len();
        self.cleared_parked.extend(loops.iter().flatten().copied());
        self.clear(db, loops, &looped, false);
        true
    }

    /// Whether `member`, run or not, would read what it read before a run that
    /// only moves code.
    fn reads_as_before(&self, db: &DbIndex, member: DerivationId) -> bool {
        let before = &self.loops.before;
        if !before.same_program {
            return false;
        }
        if let Some(places) = before.by_reader.get(&member) {
            return places.iter().all(|place| {
                let (key, seen) = &before.facts[*place];
                holds(db, &self.edits, key)(*seen)
            });
        }
        let graph = db.reader_graph();
        !self.loops.ran.contains(&member.evaluator())
            && graph
                .recorded_slots(member)
                .into_iter()
                .all(|(slot, seen)| {
                    graph.live_key(slot).is_some_and(|key| {
                        key.is_stage_rule()
                            || holds(db, &self.edits, &HashedKey::new(key.clone()))(seen)
                    })
                })
    }

    /// Those of `loops` that neither the work `released` outside them nor a
    /// source layer still to rebuild lies upstream of: it moves what they read
    /// when it runs, through derivations of any kind.
    fn loops_ahead_of_waiting(
        &self,
        db: &DbIndex,
        released: &[DerivationId],
        loops: Vec<Vec<DerivationId>>,
    ) -> Vec<Vec<DerivationId>> {
        if loops.is_empty() {
            return loops;
        }
        let _filter = crate::profile::PhaseGuard::new("release: loops filter");
        let graph = db.reader_graph();
        let members = graph
            .co_producers_of(loops.iter().flatten().copied())
            .into_iter()
            .collect::<FxHashSet<_>>();
        let sources = self.stale_sources.iter().flat_map(|file_id| {
            graph
                .derivations_of_file(*file_id)
                .filter(|id| id.kind == DerivationKind::Source)
        });
        // Of the guesses of local fallbacks, those run to guess again what
        // moved under them.
        let upstream = released
            .iter()
            .flat_map(|reader| match self.moved_from.settled_by(*reader) {
                moved if moved.is_empty() => settled_by(db, *reader),
                moved => moved,
            })
            .filter(|reader| !members.contains(reader))
            .chain(sources);
        graph.filter_loops_not_downstream_of_derivs(upstream, loops, |_| true)
    }

    /// Clears `loops`, at quiescence or before waiting work is released:
    /// each member's primary outputs go back to the source layer, they and
    /// whatever shares one run again before any other work, and the run
    /// starts over from the first stage. Checks at quiescence clear
    /// them again or leave them (see [`LoopChecks::settled_loop_members`]).
    ///
    /// The statements that write to where what a loop holds leads are cleared
    /// and settle with it, as do those they read from that read the loop (see
    /// [`derivation::ReaderGraph::settling_beside`]): by what the loop held on
    /// the way, one may write back onto it and be among its members, or not.
    /// Those of `looped`, the members of every loop found, are left out, as are
    /// those that settled with a loop cleared before the run and not parted
    /// since: they settle with theirs.
    fn clear(
        &mut self,
        db: &mut DbIndex,
        loops: Vec<Vec<DerivationId>>,
        looped: &FxHashSet<DerivationId>,
        at_quiescence: bool,
    ) {
        let _clear = crate::profile::PhaseGuard::new("loops: clear");
        if crate::profile::tracing_evaluations() {
            self.trace_loop_edges(db, &loops);
        }
        self.stats.loop_waves += 1;
        let wave = self.stats.loop_waves;
        self.stats.loops_cleared += loops.len();
        let clears_before = *self
            .loops
            .clears_before
            .get_or_insert_with(|| db.reader_graph().clears());
        let mut parted = db.reader_graph().members_left_behind(&loops);
        parted.retain(|member| !looped.contains(member));
        db.reader_graph_mut().leave_loops(&parted);
        let cleared = loops.iter().flatten().copied().collect::<FxHashSet<_>>();
        self.loops.split_pending(|member| cleared.contains(member));
        let graph = db.reader_graph();
        let mut beside = graph.settling_beside(loops.iter().flatten());
        beside.retain(|reader| {
            !looped.contains(reader) && !graph.settled_with_loop_at(reader, clears_before)
        });
        let looped = cleared
            .into_iter()
            .chain(beside.iter().copied())
            .collect::<FxHashSet<_>>();
        let members = with_co_producers(db, looped.iter().copied());
        if crate::profile::tracing_evaluations() {
            for member in &members {
                self.trace(db, *member, "loop cleared", &[]);
            }
        }
        self.stats.loop_members_cleared += members.len();
        let mut touched = FxHashSet::default();
        for member in &looped {
            touched.extend(
                db.reader_graph()
                    .outputs_of(*member)
                    .cloned()
                    .map(HashedKey::new),
            );
        }
        db.reader_graph_mut().restart_loops(&loops, &beside);
        for members in loops {
            let whole = Arc::<[DerivationId]>::from(members.as_slice());
            let cleared = if at_quiescence {
                &mut self.loops.cleared_whole
            } else {
                &mut self.loops.cleared_ahead
            };
            cleared.insert(whole.clone());
            self.loops.pending_loops.push(ClearedLoop {
                members,
                whole,
                at_quiescence,
                wave,
            });
        }
        self.loop_before = touched
            .iter()
            .map(|key| (key.clone(), self.fingerprint(db, key)))
            .collect();
        let reset = derivation::capture_writes(|| {
            for key in touched.iter().filter(|key| key.is_primary()) {
                db.reset_fact(key);
            }
        });
        touched.extend(reset);
        // Held until the loops settle: what reads them meanwhile is not
        // shared, and a memo that read them before holds again if they settle
        // back to what they were.
        db.reader_graph_mut().hold_windows(touched.iter());
        for key in &touched {
            db.reader_graph().forget_fingerprint(key);
            forget_before_edits(self.edits.before_mut(), db.reader_graph(), key);
        }
        self.loop_focus = members.iter().copied().collect();
        // Settled from nothing, a loop whose rules leave it more than one
        // fixed point lands on the one the order it runs in reaches, so it
        // settles in file-id order whatever order the run takes files in.
        debug_assert!(self.worklist.is_empty() && self.next_round.is_empty());
        self.worklist = Queue::new(Schedule::Canonical);
        self.next_round = Queue::new(Schedule::Canonical);
        self.cursor = None;
        self.superstep_sweep = None;
        self.serial_cold_pos.clear();
        self.readers_of(db, touched.iter());
        for member in members {
            if looped.contains(&member) {
                // The loop's own reset is not a fact from outside it.
                self.moved_from.forget(member);
                self.loops.settled_on.remove(&member);
            }
            if member.kind == DerivationKind::LocalGuess {
                continue;
            }
            self.stats.requeue_cause(member, "loop cleared");
            self.queue(member, Reason::Changed);
        }
        self.enter_stage(db, AnalysisStage::Open);
    }

    /// Under `GLUALS_TRACE_EVALUATIONS`, prints each loop about to be cleared:
    /// its members by kind, its files, and the kinds of the facts that close
    /// it, read by one member and written by another.
    fn trace_loop_edges(&self, db: &DbIndex, loops: &[Vec<DerivationId>]) {
        let graph = db.reader_graph();
        for lp in loops {
            let members = lp.iter().copied().collect::<FxHashSet<_>>();
            let mut kinds = BTreeMap::<String, usize>::new();
            for member in lp {
                *kinds.entry(format!("{:?}", member.kind)).or_default() += 1;
            }
            let files = lp
                .iter()
                .map(|member| member.file_id)
                .collect::<FxHashSet<_>>()
                .len();
            let mut edges = FxHashMap::<String, usize>::default();
            for member in lp {
                for key in graph.reads_of(*member) {
                    let closes = graph
                        .suppliers_of_fact(key)
                        .any(|producer| producer != *member && members.contains(&producer));
                    if closes {
                        *edges.entry(variant_name(key)).or_default() += 1;
                    }
                }
            }
            let mut edges = edges.into_iter().collect::<Vec<_>>();
            edges.sort_unstable_by(|left, right| {
                right.1.cmp(&left.1).then_with(|| left.0.cmp(&right.0))
            });
            eprintln!(
                "[trace] loop of {} members in {files} files {kinds:?}, closed by {edges:?}",
                lp.len()
            );
        }
    }

    /// Queues again, in this round, the evaluations that asked to run again
    /// (see [`derivation::rerun_current`]).
    fn queue_reruns(&mut self) {
        for id in derivation::take_reruns() {
            self.serial_cold_pos.remove(&id);
            self.stats
                .requeue_cause(id, "wrote a type under a fallback it may have read");
            self.worklist.insert(id, Reason::Changed);
        }
    }

    /// Re-records every read of what the edits moved as a read of the value as
    /// it stands now, so the next edit of the same file compares against it
    /// rather than against the text before this one.
    fn rebase_moved_reads(&self, db: &mut DbIndex) {
        if self.edits.is_empty() {
            return;
        }
        let graph = db.reader_graph();
        let edits = &self.edits;
        let moved_value = |key: &&HashedKey| {
            if !graph.is_read(key) {
                return None;
            }
            let current = current_fingerprint(db, key);
            let held = edits.held(db, key, current);
            (held.iter().any(|held| *held != current)).then(|| ((*key).clone(), held, current))
        };
        // Fingerprinting a query's output may compute it.
        let (queries, facts) = self
            .touched
            .iter()
            .partition::<Vec<_>, _>(|key| key.is_query_output());
        let mut moved = par::map_ref(&facts, 1, |key| moved_value(key));
        moved.extend(queries.iter().map(moved_value));
        db.reader_graph_mut()
            .follow_edits(moved.into_iter().flatten().collect());
    }

    /// Counts a run of `id` on the index and returns whether it may run.
    ///
    /// Rules that disagree about a fact they compute from one another take
    /// turns at it for good. Once what `id` produces changed more than
    /// [`WIDENS_AFTER`] times past its first runs in a stage and went back to
    /// what it was, `id` therefore keeps the types it stored before as
    /// alternatives of those it stores next, and the dynamic fields it filed
    /// before besides those it files next, which settles any such loop these
    /// close. What only grows never goes back. From the first time it goes
    /// back, its record keeps every read it makes, as those of a cleared loop
    /// do (see [`derivation::ReaderGraph::restart_loops`]).
    ///
    /// Past [`MAX_TURNS`] changes with nothing new widening some rule among
    /// those `id` follows from does not converge: it panics under
    /// `GLUALS_CHECK_CONVERGENCE` or debug
    /// assertions, and otherwise warns once and leaves `id` as its last run
    /// left it.
    fn admit_run(&mut self, db: &mut DbIndex, id: DerivationId) -> bool {
        let slot = db.reader_graph().deriv_slot(&id);
        let runs = &mut self.stage_runs.of(id, slot).on_index;
        *runs = runs.saturating_add(1);
        let runs = *runs;
        self.stats.note_runs(id, runs);
        if runs <= WIDENS_AFTER {
            return true;
        }
        let produced = outputs_fingerprint(db, id);
        let turns = self.turns.entry(id).or_default();
        turns.runs = turns.runs.saturating_add(1);
        let mut widens = false;
        if turns.produced.last() != Some(&produced) {
            if turns.produced.contains(&produced) {
                db.reader_graph_mut().join_loop(&id);
                widens = turns.produced.len() > WIDENS_AFTER.into();
            }
            turns.produced.push(produced);
            turns.changes += 1;
        }
        if widens && self.widens.insert(id) {
            for turns in self.turns.values_mut() {
                (turns.changes, turns.runs) = (0, 0);
            }
            return true;
        }
        if turns.changes <= MAX_TURNS && turns.runs <= MAX_INDEX_RUNS {
            return true;
        }
        assert!(
            !self.unsettled_panics,
            "{id:?} evaluated {runs} times without the run moving to another stage"
        );
        if self.unsettled.insert(id) {
            log::warn!("{id:?} ran {runs} times without settling; it keeps what its last run left");
        }
        false
    }

    /// At quiescence, queues each derivation that widens to run once more
    /// without: once the others hold still, what it writes may be less than
    /// what it held on the way, which depends on how the loop was reached.
    /// One that takes turns again widens for good, unless it only follows from
    /// those that do: it then runs once more on what they settled on. Returns
    /// whether it queued any.
    fn narrow(&mut self, db: &DbIndex) -> bool {
        let mut narrows = self
            .widens
            .difference(&self.narrowed)
            .filter(|id| !self.unsettled.contains(id))
            .copied()
            .collect::<Vec<_>>();
        if narrows.is_empty() {
            narrows = self.widened_followers(db);
            self.followers.extend(narrows.iter().copied());
        }
        if narrows.is_empty() {
            return false;
        }
        narrows.sort_unstable();
        self.cursor = None;
        for id in &narrows {
            self.widens.remove(id);
            self.turns.remove(id);
            let slot = db.reader_graph().deriv_slot(id);
            self.stage_runs.of(*id, slot).on_index = 0;
            if self.waits(*id) {
                self.wait(*id, Reason::Changed);
            } else {
                self.worklist.insert(*id, Reason::Changed);
            }
        }
        self.narrowed.extend(narrows);
        true
    }

    /// The derivations that widen though they read, through what they read,
    /// nothing they write, and did not run without since.
    fn widened_followers(&self, db: &DbIndex) -> Vec<DerivationId> {
        let widens = self
            .widens
            .difference(&self.followers)
            .filter(|id| !self.unsettled.contains(id))
            .copied()
            .collect::<Vec<_>>();
        if widens.is_empty() {
            return widens;
        }
        let mut looped = FxHashSet::default();
        db.reader_graph().read_loops(
            with_co_producers(db, widens.iter().copied()),
            |_| true,
            |members| {
                looped.extend(members.iter().copied());
                false
            },
            &derivation::Stop::never(),
        );
        widens
            .into_iter()
            .filter(|id| !co_producers(db, *id).iter().any(|id| looped.contains(id)))
            .collect()
    }

    /// Takes back a run [`Self::admit_run`] counted that did not happen.
    fn unadmit_run(&mut self, db: &DbIndex, id: DerivationId) {
        let slot = db.reader_graph().deriv_slot(&id);
        let runs = &mut self.stage_runs.of(id, slot).on_index;
        *runs = runs.saturating_sub(1);
    }

    /// Moves the run to `stage`. Returns the keys of the rules that moved.
    fn enter_stage(&mut self, db: &mut DbIndex, stage: AnalysisStage) -> Vec<HashedKey> {
        self.stage_runs = StageRunCounts::default();
        self.turns.clear();
        self.widens.clear();
        self.unsettled.clear();
        self.narrowed.clear();
        self.followers.clear();
        self.serial_files.clear();
        self.cycle_members.clear();
        self.cycle_outputs.clear();
        self.back_edges.clear();
        self.query_deferrals.clear();
        self.serial_stage = false;
        self.superstep_sweep = None;
        self.serial_cold_pos.clear();
        let before = db.analysis_stage();
        db.set_analysis_stage(stage);
        let moved = StageRule::ALL
            .into_iter()
            .filter(|rule| rule.holds_at(before) != rule.holds_at(stage))
            .map(|rule| HashedKey::new(FactKey::StageRule(rule)))
            .collect::<Vec<_>>();
        self.moved_rules.get_mut().extend(moved.iter().cloned());
        moved
    }

    /// At quiescence, moves the run to its next stage and queues every
    /// derivation that waited on a rule the stage starts to hold, and the work
    /// held until its kind's first stage. Returns whether it queued any;
    /// `false` once the run is closed.
    fn advance_stage(&mut self, db: &mut DbIndex) -> bool {
        while let Some(stage) = db.analysis_stage().next() {
            let moved = self.enter_stage(db, stage);
            let mut waited = BTreeSet::new();
            for key in &moved {
                waited.extend(self.stale_readers(db, key).into_iter().map(|(id, _)| id));
            }
            let mut reached = self.held.extract_if(|id| id.kind.first_stage() <= stage);
            // Work outside a settling focus waits for it, as it would queued
            // any other way.
            reached.retain(|&(id, reason)| {
                let waits = self.waits(id);
                if waits {
                    self.wait(id, reason);
                }
                !waits
            });
            let mut queued = reached.len();
            self.worklist.insert_all(reached);
            for reader in waited {
                self.stats.stage_requeued(reader);
                if crate::profile::tracing_evaluations() {
                    self.trace(db, reader, "stage barrier queues", &[]);
                }
                match reader.kind {
                    DerivationKind::Diagnostics => {
                        self.diagnostics.insert(reader.file_id);
                    }
                    DerivationKind::Source => {
                        self.stale_sources.insert(reader.file_id);
                    }
                    _ if self.waits(reader) => self.wait(reader, Reason::Changed),
                    _ => {
                        self.worklist.insert(reader, Reason::Changed);
                        queued += 1;
                    }
                }
            }
            self.stats.stage_started(stage, queued);
            if queued > 0 {
                self.cursor = None;
                return true;
            }
        }
        false
    }

    /// Once the focus settled, queues the waiting readers whose reads still
    /// moved at the stage the run reached, and marks the source layers that
    /// still read a moved fact; or, when it can clear loops among them first
    /// ([`Self::clear_parked_loops`]), leaves the rest waiting for those. Files
    /// prioritised while loops settled become the focus first, and the rest
    /// waits for them unchecked. Returns whether it queued any or left some
    /// waiting for these.
    fn release_waiting(&mut self, db: &mut DbIndex) -> bool {
        self.focus.clear();
        self.handed_back = false;
        if !self.loop_focus.is_empty() {
            let _held = crate::profile::PhaseGuard::new("release: held");
            self.loop_focus.clear();
            let unchanged = std::mem::take(&mut self.loop_before)
                .into_iter()
                .filter(|(key, before)| db.fact_fingerprint(key) == *before)
                .map(|(key, _)| key)
                .collect::<FxHashSet<_>>();
            db.reader_graph_mut()
                .release_held(|key| unchanged.contains(key));
            debug_assert!(self.worklist.is_empty() && self.next_round.is_empty());
            self.worklist = Queue::with_tiers(self.schedule, self.file_tiers.clone());
            self.next_round = Queue::with_tiers(self.schedule, self.file_tiers.clone());
        }
        let after_loops = std::mem::take(&mut self.after_loops);
        if !after_loops.is_empty() {
            self.cursor = None;
            self.prioritise(&after_loops);
            return true;
        }
        let waiting = self.waiting.take().into_iter().collect::<Vec<_>>();
        let _staleness = crate::profile::PhaseGuard::new("release: staleness");
        let checked = self.staleness_of_waiting(db, &waiting);
        drop(_staleness);
        let _settle = crate::profile::PhaseGuard::new("release: settle");
        let mut released = Vec::new();
        for ((reader, reason), staleness) in waiting.into_iter().zip(checked) {
            if reason == Reason::Changed {
                released.push((reader, reason));
                continue;
            }
            let moved = if crate::profile::tracing_evaluations() {
                self.moved_reads(db, reader)
            } else {
                Vec::new()
            };
            if !self.settle_staleness(db, reader, staleness) {
                self.moved_from.take_settled_by(reader);
                continue;
            }
            if crate::profile::tracing_evaluations() {
                self.trace(db, reader, "released", &moved);
            }
            if reader.kind == DerivationKind::Source {
                self.stale_sources.insert(reader.file_id);
            } else {
                released.push((reader, reason));
            }
        }
        drop(_settle);
        let readers = released
            .iter()
            .map(|(reader, _)| *reader)
            .collect::<Vec<_>>();
        if crate::profile::phase("release: loops", || self.clear_parked_loops(db, &readers)) {
            // The rest waits for the loops, then is checked again.
            for (reader, reason) in released {
                if !self.loop_focus.contains(&reader) {
                    self.wait(reader, reason);
                }
            }
            return true;
        }
        for reader in &readers {
            self.stats
                .requeue_cause(*reader, "released after the focus");
        }
        let queued = readers.len();
        // Found to need evaluating, they are queued as changed rather than
        // checked again.
        self.worklist
            .insert_all(readers.into_iter().map(|reader| (reader, Reason::Changed)));
        self.stats.focus_settled(queued);
        self.cursor = None;
        self.superstep_sweep = None;
        self.serial_cold_pos.clear();
        queued > 0
    }

    /// [`staleness`] of each of `waiting`. Only a key the runs touched can
    /// have moved under a reader, so the readers are looked up from those that
    /// did rather than every read of every reader checked.
    fn staleness_of_waiting(
        &self,
        db: &DbIndex,
        waiting: &[(DerivationId, Reason)],
    ) -> Vec<Staleness> {
        let edits = &self.edits;
        if !self.notes_touched {
            return par::map_ref(waiting, 1, |(reader, reason)| {
                staleness(db, edits, *reader, *reason)
            });
        }
        let readers = waiting
            .iter()
            .filter(|(_, reason)| *reason != Reason::Changed)
            .map(|(reader, _)| *reader)
            .collect::<FxHashSet<_>>();
        let moved = moved_reads_of(db, edits, &self.touched, |reader| readers.contains(&reader));
        let checked = par::map_ref(waiting, 1, |(reader, reason)| {
            if *reason == Reason::Changed || !db.reader_graph().contains(*reader) {
                return Staleness::Stale;
            }
            moved.get(reader).map_or(Staleness::Holds, |moved| {
                staleness_of_reads(db, edits, *reader, moved)
            })
        });
        debug_assert!(
            waiting
                .iter()
                .zip(&checked)
                .all(|((reader, reason), checked)| {
                    staleness(db, edits, *reader, *reason) == *checked
                }),
            "a reader's read moved without its key being touched"
        );
        checked
    }

    /// Whether `id`, queued for `reason`, has to run: a reader runs only if a
    /// fact it read moved. A stage rule it saw holds: only a stage barrier
    /// moves one, and the barrier queues the rule's readers itself.
    fn needs_evaluation(&mut self, db: &mut DbIndex, id: DerivationId, reason: Reason) -> bool {
        let staleness = if reason != Reason::Changed
            && self.notes_touched
            && db.reader_graph().stands(id)
            && db.reader_graph().recorded_len(id) > self.touched.len()
        {
            self.staleness_among_touched(db, id)
        } else {
            if id.file_id == crate::FileId::VIRTUAL && reason != Reason::Changed {
                db.reader_graph()
                    .warm_reads(std::iter::once(id), |key| db.fact_fingerprint(key));
            }
            staleness(db, &self.edits, id, reason)
        };
        self.settle_staleness(db, id, staleness)
    }

    /// [`staleness`] of a reader of more keys than the runs touched: only one
    /// they touched can have moved.
    fn staleness_among_touched(&self, db: &DbIndex, id: DerivationId) -> Staleness {
        let graph = db.reader_graph();
        let touched = self.touched.iter().collect::<Vec<_>>();
        let slots = par::map_ref(&touched, KEYS_PER_JOB, |key| graph.find_slot(key));
        let slots = slots.into_iter().flatten().collect::<FxHashSet<_>>();
        let reads = graph.recorded_slots_among(id, &slots);
        let staleness = staleness_of_reads(db, &self.edits, id, &reads);
        debug_assert!(
            staleness == self::staleness(db, &self.edits, id, Reason::Read),
            "a read of {id:?} moved without its key being touched"
        );
        staleness
    }

    /// Applies what [`staleness`] found of `id`: whether it has to run.
    fn settle_staleness(
        &mut self,
        db: &mut DbIndex,
        id: DerivationId,
        staleness: Staleness,
    ) -> bool {
        match staleness {
            Staleness::Stale => true,
            Staleness::Holds => false,
            Staleness::Rebased(moved) => {
                for guess in settled_by(db, id) {
                    if guess != id {
                        let moved = followed_reads(db, &self.edits, guess);
                        db.reader_graph_mut().set_fingerprints(guess, moved);
                    }
                }
                db.reader_graph_mut().set_fingerprints(id, moved);
                false
            }
        }
    }

    /// Under `GLUALS_TRACE_EVALUATIONS`, prints `id`'s file, why it was queued
    /// and which of its recorded reads no longer hold.
    fn trace_evaluation(&self, db: &DbIndex, id: DerivationId, reason: Reason) {
        if crate::profile::tracing_evaluations() {
            self.trace(
                db,
                id,
                &format!("evaluate reason={reason:?}"),
                &self.moved_reads(db, id),
            );
        }
    }

    /// `id`'s recorded reads that hold neither as they are nor with the edits
    /// mapped back, for the trace.
    fn moved_reads(&self, db: &DbIndex, id: DerivationId) -> Vec<String> {
        let graph = db.reader_graph();
        graph
            .reads_of(id)
            .zip(graph.recorded_slots(id))
            .filter(|(key, (_, seen))| {
                !key.is_stage_rule() && !self.key_holds(db, &HashedKey::new((*key).clone()))(*seen)
            })
            .map(|(key, _)| format!("{key:?}"))
            .collect()
    }

    /// Prints one traced event of a derivation outside the files being
    /// re-analysed.
    fn trace(&self, db: &DbIndex, id: DerivationId, event: &str, moved: &[String]) {
        if self.focus.contains(&id.file_id) {
            return;
        }
        let path = db
            .get_vfs()
            .get_file_path(&id.file_id)
            .map(|path| path.display().to_string())
            .unwrap_or_default();
        let queued_by = self
            .queued_by
            .get(&id)
            .map(|(key, writer)| format!("{:?} by {writer:?}", key.key()));
        eprintln!(
            "[trace] {event} {id:?} {path} stage={:?} queued_by={queued_by:?} moved={moved:?}",
            db.analysis_stage()
        );
    }

    /// Evaluates `first` with every derivation of its kind queued right after
    /// it that has to run, computing them concurrently: none reads what
    /// another writes, so each sees what it would have run alone.
    fn run_batch(&mut self, db: &mut DbIndex, first: DerivationId, recipe: &dyn Recipe) {
        let mut batch = vec![first];
        let mut alone = Vec::new();
        while let Some((id, reason)) = self.worklist.pop_first_of(first.kind) {
            if !self.needs_evaluation(db, id, reason) {
                continue;
            }
            // A member left out is counted when it is stepped.
            let joins = co_producers(db, id).len() == 1;
            if joins && !self.admit_run(db, id) {
                continue;
            }
            self.trace_evaluation(db, id, reason);
            if joins {
                batch.push(id);
            } else {
                alone.push(id);
            }
        }
        let reruns = batch
            .iter()
            .filter(|member| self.stats.distinct.contains(member))
            .count();
        self.note_reads_before(db, batch.iter().copied());
        for member in &batch {
            self.unqueue(*member);
            self.stats.evaluated(*member);
        }
        self.evaluated
            .extend(batch.iter().map(|member| member.file_id));
        let started = self.stats.profiling().then(std::time::Instant::now);
        let mut touched = self.reset_outputs(
            db,
            &batch,
            &FxHashSet::default(),
            &FxHashSet::default(),
            None,
            None,
        );
        let profiling = self.stats.profiling();
        let computed = {
            let db: &DbIndex = db;
            let by_file = batch
                .iter()
                .map(|member| (member.file_id, *member))
                .collect::<FxHashMap<_, _>>();
            let files = batch
                .iter()
                .map(|member| member.file_id)
                .collect::<Vec<_>>();
            super::parallel::map_files_collect(db, &files, |db, file_id| {
                let id = by_file[&file_id];
                let _recording = derivation::begin(id);
                let started = profiling.then(std::time::Instant::now);
                let computed = recipe.compute(db, id);
                let elapsed = started.map(|started| started.elapsed()).unwrap_or_default();
                let evaluation = derivation::end();
                evaluation
                    .fingerprint_unlent_reads(db.reader_graph(), |key| db.fact_fingerprint(key));
                (evaluation, computed, elapsed)
            })
        };
        let mut computed_reads = check_batch_reads().then(|| {
            computed
                .iter()
                .map(|(evaluation, _, _)| {
                    evaluation
                        .unlent_reads()
                        .map(|key| (key.clone(), db.fact_fingerprint(key)))
                        .collect::<Vec<_>>()
                })
                .collect::<Vec<_>>()
        });
        let mut times = Vec::with_capacity(batch.len());
        let evaluations: Vec<(derivation::Evaluation, Option<u64>)> =
            self.with_lent_keys(db, &touched, |db| {
                batch
                    .iter()
                    .zip(computed)
                    .enumerate()
                    .map(|(position, (member, (evaluation, computed, computing)))| {
                        let reads = computed_reads.as_mut().map(|reads| &mut reads[position]);
                        if let Some(reads) = &reads {
                            assert_batch_reads_held(db, *member, reads);
                        }
                        let _recording = derivation::resume(evaluation);
                        let started = profiling.then(std::time::Instant::now);
                        recipe.apply(db, *member, computed);
                        let applying = started.map(|started| started.elapsed()).unwrap_or_default();
                        times.push((*member, computing + applying));
                        let evaluation = derivation::end();
                        if let Some(reads) = reads {
                            for (key, seen) in reads.iter_mut() {
                                *seen = db.fact_fingerprint(key);
                            }
                        }
                        (evaluation, None)
                    })
                    .collect()
            });
        recipe.settle();
        for (member, elapsed) in times {
            self.stats.timed_evaluation(member, elapsed);
        }
        for (member, reads) in batch.iter().zip(computed_reads.iter().flatten()) {
            assert_batch_reads_held(db, *member, reads);
        }
        self.record(db, evaluations, &mut touched, &FxHashMap::default(), || {
            format!("evaluating {batch:?}")
        });
        if let Some(started) = started {
            self.stats
                .timed(first.kind, started.elapsed(), reruns, batch.len());
        }
        // A member that now shares a key with another derivation ran without
        // it; the next evaluation takes both.
        for member in &batch {
            let widened = db.reader_graph().outputs_of(*member).any(|key| {
                key.is_primary()
                    && db
                        .reader_graph()
                        .evaluated_producers_of_fact(key)
                        .any(|producer| producer != *member)
            });
            if widened {
                self.stats.requeue_cause(*member, "batch member widened");
                self.worklist.insert(*member, Reason::Changed);
            }
        }
        self.readers_of(db, touched.iter());
        for id in alone {
            self.stats
                .requeue_cause(id, "co-producers left out of a batch");
            self.worklist.insert(id, Reason::Changed);
        }
    }

    /// Evaluates the queries of a superstep's root list that have to run,
    /// computing them concurrently each on a pool worker. A query reads only the index, which publishing one leaves as it
    /// is, so each computes what it would have alone; one that read another
    /// query still being computed is evaluated again in order. Returns the
    /// entries left to evaluate one at a time: all of them unless the run is
    /// whole and enough have to run to pay for the workers.
    fn run_recorded_queries(
        &mut self,
        db: &mut DbIndex,
        recipe: &dyn Recipe,
        slice: Slice,
        queries: Vec<(DerivationId, Reason)>,
    ) -> Vec<(DerivationId, Reason)> {
        if !matches!(slice, Slice::Whole)
            || !super::parallel::records_on_workers()
            || super::parallel::runs_inline(queries.len())
        {
            return queries;
        }
        let mut batch = Vec::new();
        let mut popped = Vec::new();
        for (id, reason) in queries {
            self.file_queries(db);
            if self.hold_for_stage(db, id, reason) {
                continue;
            }
            self.cursor = Some((id, Some(reason)));
            let runs = self.needs_evaluation(db, id, reason);
            let batched = runs && co_producers(db, id).len() == 1;
            // A query left out of the batch is counted when it is stepped.
            if !runs || (batched && !self.admit_run(db, id)) {
                self.moved_from.take_settled_by(id);
                db.queries().set_stale(id, false);
                continue;
            }
            if batched {
                batch.push(id);
            }
            popped.push((id, reason, batched));
        }
        if super::parallel::runs_inline(batch.len()) {
            // Stepped one by one, each is counted there.
            for id in &batch {
                self.unadmit_run(db, *id);
            }
            return popped
                .into_iter()
                .map(|(id, reason, _)| (id, reason))
                .collect();
        }
        self.stats.queries_on_workers += batch.len();
        self.publish_recorded_batch(db, batch[0].kind, batch, popped, recipe);
        Vec::new()
    }

    /// Computes `batch`, derivations of `kind` that each need evaluating
    /// alone, on pool workers against the canonical index and publishes them
    /// in order on this thread; `popped` holds every derivation the batch was
    /// gathered from, with whether it joined it. A result whose reads no
    /// longer hold, or that read a key another member's reset moved, is
    /// discarded and evaluated here instead.
    fn publish_recorded_batch(
        &mut self,
        db: &mut DbIndex,
        kind: DerivationKind,
        batch: Vec<DerivationId>,
        popped: Vec<(DerivationId, Reason, bool)>,
        recipe: &dyn Recipe,
    ) {
        let mut alone = Vec::new();
        for (id, reason, batched) in popped {
            self.trace_evaluation(db, id, reason);
            if !batched {
                alone.push(id);
            }
        }
        let mut owners = ResetOwners::default();
        for id in &batch {
            for key in db.reader_graph().outputs_of(*id) {
                owners.note(HashedKey::new(key.clone()), Some(*id));
            }
        }
        let profiling = self.stats.profiling();
        let started = profiling.then(std::time::Instant::now);
        let reruns = batch
            .iter()
            .filter(|id| self.stats.distinct.contains(id))
            .count();
        for id in &batch {
            self.unqueue(*id);
            self.stats.evaluated(*id);
            self.evaluated.insert(id.file_id);
        }
        let reset = self.reset_outputs(
            db,
            &batch,
            &FxHashSet::default(),
            &FxHashSet::default(),
            None,
            Some(&mut owners),
        );
        let mut touched = reset.clone();
        let recomputing = self.lend_evaluation_keys(db, &touched);
        db.reader_graph_mut().restore_keys(derivation::take_keys());
        touched.extend(file_queries(db));
        for key in &touched {
            db.reader_graph().forget_fingerprint(key);
        }
        let quarantine = db.reader_graph_mut().quarantine_releases();
        let paths = crate::semantic::take_access_path_snapshot();
        let computed = {
            let snapshot = derivation::RecordingSnapshot::new(
                db.reader_graph_shared(),
                quarantine.started(),
                db.queries().ready_outputs(),
            );
            super::parallel::map_derivations_collect(db, &batch, |db, id| {
                let started = profiling.then(std::time::Instant::now);
                let (result, additions) =
                    crate::semantic::with_access_paths(paths.as_ref(), || {
                        derivation::compute_recorded(
                            &snapshot,
                            id,
                            || recipe.compute(db, id),
                            |key| db.fact_fingerprint(key),
                        )
                    });
                (
                    (
                        result,
                        started.map(|started| started.elapsed()).unwrap_or_default(),
                    ),
                    additions,
                )
            })
        };
        let (computed, additions): (Vec<_>, Vec<_>) = computed.into_iter().unzip();
        crate::semantic::restore_access_path_snapshot(paths, additions);
        for (id, (result, computing)) in batch.iter().zip(computed) {
            let started = profiling.then(std::time::Instant::now);
            let valid = result.evaluation.validate(db.reader_graph(), |key, slot| {
                if key.is_query_output() {
                    db.queries().ready_fingerprint(key)
                } else if let Some(slot) = slot {
                    Some(
                        db.reader_graph()
                            .slot_fingerprint(slot, |key| db.fact_fingerprint(key)),
                    )
                } else {
                    Some(db.fact_fingerprint(key))
                }
            }) && result.evaluation.read_keys(db.reader_graph()).all(|key| {
                let key = HashedKey::new(key.clone());
                !reset.contains(&key) || owners.owner(&key) == Some(*id)
            });
            if profiling {
                self.stats.parallel_attempts += 1;
            }
            let mut table = db.reader_graph_mut().lend_keys();
            let evaluation = if valid {
                let evaluation = result
                    .evaluation
                    .canonicalise(&mut table)
                    .expect("validated worker slots");
                derivation::lend_keys(table);
                let lent = scopeguard_lent_keys();
                let _recording = derivation::resume(evaluation);
                recipe.apply(db, *id, result.value);
                let evaluation = derivation::end();
                db.reader_graph_mut().restore_keys(derivation::take_keys());
                std::mem::forget(lent);
                evaluation
            } else {
                if profiling {
                    self.stats.parallel_fallbacks += 1;
                }
                recipe.discard(*id, result.value);
                derivation::lend_keys(table);
                let lent = scopeguard_lent_keys();
                let _recording = derivation::begin(*id);
                recipe.evaluate(db, *id);
                let evaluation = derivation::end();
                db.reader_graph_mut().restore_keys(derivation::take_keys());
                std::mem::forget(lent);
                evaluation
            };
            let mut published = FxHashSet::default();
            self.record(
                db,
                vec![(evaluation, None)],
                &mut published,
                &FxHashMap::default(),
                || format!("publishing {id:?}"),
            );
            touched.extend(published);
            self.stats.timed_evaluation(
                *id,
                computing + started.map(|started| started.elapsed()).unwrap_or_default(),
            );
        }
        recipe.settle();
        derivation::lend_keys(db.reader_graph_mut().lend_keys());
        let lent = scopeguard_lent_keys();
        derivation::note_recomputed(|key| recomputing.get(key) == Some(&db.fact_fingerprint(key)));
        let mut table = derivation::take_keys();
        std::mem::forget(lent);
        quarantine.finish(&mut table);
        db.reader_graph_mut().restore_keys(table);
        if let Some(started) = started {
            self.stats
                .timed(kind, started.elapsed(), reruns, batch.len());
        }
        self.readers_of(db, touched.iter());
        for id in alone {
            self.worklist.insert(id, Reason::Changed);
        }
    }

    /// Resets `members`' primary outputs and the primary keys in `also`, but
    /// `deferred`, and takes the fingerprints each of them had before. Returns
    /// them with what the reset wrote, which `written` also takes. `owners`,
    /// holding each output's producer, also takes for every key the reset
    /// wrote the producer of the output whose reset wrote it.
    fn reset_outputs(
        &self,
        db: &mut DbIndex,
        members: &[DerivationId],
        also: &FxHashSet<HashedKey>,
        deferred: &FxHashSet<HashedKey>,
        written: Option<&mut FxHashSet<HashedKey>>,
        owners: Option<&mut ResetOwners>,
    ) -> FxHashSet<HashedKey> {
        let mut touched = also.clone();
        for member in members {
            touched.extend(
                db.reader_graph()
                    .outputs_of(*member)
                    .cloned()
                    .map(HashedKey::new),
            );
        }
        *self.recomputing.borrow_mut() = touched
            .iter()
            .map(|key| (key.clone(), self.fingerprint(db, key)))
            .collect();
        let resets = touched
            .iter()
            .filter(|key| key.is_primary() && !deferred.contains(*key));
        let reset = match owners {
            None => derivation::capture_writes(|| {
                for key in resets {
                    db.reset_fact(key);
                }
            }),
            Some(owners) => {
                let wrote = resets
                    .map(|key| {
                        let producer = owners.owner(key);
                        (producer, derivation::capture_writes(|| db.reset_fact(key)))
                    })
                    .collect::<Vec<_>>();
                let mut reset = FxHashSet::default();
                for (producer, keys) in wrote {
                    for key in keys {
                        owners.note(key.clone(), producer);
                        reset.insert(key);
                    }
                }
                reset
            }
        };
        if let Some(written) = written {
            written.extend(reset.iter().cloned());
        }
        touched.extend(reset);
        self.verify_fingerprints(db, &touched, || format!("resetting {members:?}"));
        touched
    }

    /// Runs `f` with the reader graph's key table lent to this thread.
    /// `touched` moved before the table was lent: memos that read them are
    /// stale from here on, except that a reset output which comes back
    /// unchanged reads as it did before.
    fn with_lent_keys<T>(
        &self,
        db: &mut DbIndex,
        touched: &FxHashSet<HashedKey>,
        f: impl FnOnce(&mut DbIndex) -> T,
    ) -> T {
        let recomputing = self.lend_evaluation_keys(db, touched);
        let lent = scopeguard_lent_keys();
        let evaluations = f(db);
        derivation::note_recomputed(|key| recomputing.get(key) == Some(&db.fact_fingerprint(key)));
        db.reader_graph_mut().restore_keys(derivation::take_keys());
        std::mem::forget(lent);
        evaluations
    }

    fn lend_evaluation_keys(
        &self,
        db: &mut DbIndex,
        touched: &FxHashSet<HashedKey>,
    ) -> FxHashMap<HashedKey, derivation::Fingerprint> {
        derivation::lend_keys(db.reader_graph_mut().lend_keys());
        let recomputing = std::mem::take(&mut *self.recomputing.borrow_mut());
        derivation::note_recomputing(recomputing.keys().cloned());
        derivation::note_written(
            touched
                .iter()
                .filter(|key| !recomputing.contains_key(*key))
                .cloned()
                .chain(self.moved_rules.borrow_mut().drain(..)),
        );
        recomputing
    }

    /// Resets the group's primary outputs and re-runs it. Returns every key the
    /// group touched: its previous outputs and its new ones.
    ///
    /// Each key is reset only as the first member that writes it runs, so a
    /// member before that reads it as the group last left it and is recorded
    /// as having seen that: members settle as they would one by one, whatever
    /// grouped them. A key two members write is read from its reset on as
    /// the group leaves it: the group re-runs as a unit, so what a later
    /// member read of it is internal to the group, not a stale input. Which
    /// keys two members write comes from their records; a run that shows two
    /// members writing a key not reset before either ran is discarded, and
    /// the group runs again with it reset first, along with everything the
    /// discarded run wrote.
    fn evaluate_group(
        &self,
        db: &mut DbIndex,
        group: &[DerivationId],
        recipe: &dyn Recipe,
    ) -> FxHashSet<HashedKey> {
        let widened = if group.iter().any(|member| self.widens.contains(member)) {
            held_facts(db, group)
        } else {
            FxHashMap::default()
        };
        let mut touched = FxHashSet::default();
        // Keys runs of this evaluation showed two members writing, and what
        // the discarded runs wrote.
        let mut shared = FxHashSet::default();
        let mut discarded = FxHashSet::default();
        loop {
            let resets = group_resets(db, group, &shared, &discarded);
            let deferred = resets.deferred();
            let GroupResets {
                mut front,
                own,
                joint,
            } = resets;
            touched.extend(self.reset_outputs(
                db,
                group,
                &discarded,
                &deferred,
                (group.len() > 1).then_some(&mut front),
                None,
            ));
            let mut reset = front.into_iter().map(|key| (key, 0)).collect();
            let mut cleared = FxHashSet::default();
            let (evaluations, found) = self.with_lent_keys(db, &touched, |db| {
                run_group(
                    db,
                    group,
                    own.into_iter().zip(joint),
                    &mut reset,
                    &mut cleared,
                    |db, member| {
                        let _recording = derivation::begin(member);
                        recipe.evaluate(db, member);
                        if let Some(held) = widened.get(&member) {
                            held.widen(db);
                        }
                        derivation::end()
                    },
                    |evaluation| evaluation.outputs().cloned().collect(),
                )
            });
            touched.extend(cleared);
            if found.is_empty() {
                crate::profile::phase("engine: record", || {
                    self.record(db, evaluations, &mut touched, &reset, || {
                        format!("evaluating {group:?}")
                    })
                });
                return touched;
            }
            for (evaluation, _) in &evaluations {
                discarded.extend(evaluation.outputs().chain(evaluation.moved()).cloned());
            }
            touched.extend(discarded.iter().cloned());
            shared.extend(found);
        }
    }

    /// Replaces the records of `evaluations`, fingerprinting their reads as
    /// they stand now, and adds their outputs to `touched`.
    ///
    /// A group member others ran after carries the stamp it ended at: a read
    /// of what they moved since is recorded as unseen (see
    /// [`derivation::ReaderGraph::seen_by_member`]), `reset` holding the
    /// position in the group of each key reset as the group ran.
    fn record(
        &self,
        db: &mut DbIndex,
        evaluations: Vec<(derivation::Evaluation, Option<u64>)>,
        touched: &mut FxHashSet<HashedKey>,
        reset: &FxHashMap<HashedKey, usize>,
        step: impl Fn() -> String,
    ) {
        // The queries the evaluations computed are filed first, so the reads
        // below fingerprint what they moved; the slots they no longer keep
        // are freed with the evaluations' own, which may read them.
        let mut released = Vec::new();
        touched.extend(file_queries_into(db, &mut released));
        let mut before_edits = lock(&self.edits.before);
        for key in touched.iter().chain(
            evaluations
                .iter()
                .flat_map(|(evaluation, _)| evaluation.outputs().chain(evaluation.moved())),
        ) {
            db.reader_graph().forget_fingerprint(key);
            forget_before_edits(&mut before_edits, db.reader_graph(), key);
        }
        drop(before_edits);
        self.verify_fingerprints(db, touched, step);
        // Out of the index while its records are replaced, so the reads can be
        // fingerprinted against it.
        let mut graph = std::mem::take(db.reader_graph_mut());
        for (position, (mut evaluation, ended)) in evaluations.into_iter().enumerate() {
            touched.extend(evaluation.moved().cloned());
            let guesses = evaluation.take_guesses();
            let (id, mut slots, reads, outputs) = evaluation.into_recorded();
            let now = derivation::new_stamp();
            slots.extend(reads.into_iter().map(|key| graph.intern_read_at(key, now)));
            // A resumed evaluation read some keys both before and after the
            // table was lent.
            slots.sort_unstable();
            slots.dedup();
            touched.extend(outputs.iter().cloned());
            let slots = match ended {
                Some(ended) => {
                    graph.seen_by_member(slots, ended, |key| reset_before(reset, key, position))
                }
                None => slots.into_iter().map(|slot| (slot, None)).collect(),
            };
            graph.replace_slots(
                id,
                slots,
                outputs,
                guesses,
                |key| db.fact_fingerprint(key),
                &mut released,
                now,
            );
        }
        graph.release_keys(released);
        *db.reader_graph_mut() = graph;
    }
}

/// What the engine evaluated, for the profile and for tests that pin how much
/// work an operation costs.
#[derive(Debug, Clone, Default)]
pub(crate) struct EngineStats {
    parallel_attempts: usize,
    parallel_fallbacks: usize,
    evaluations: BTreeMap<DerivationKind, usize>,
    /// Rounds after the first.
    pub(crate) rounds: usize,
    /// Supersteps run, and file tasks across them.
    supersteps: usize,
    superstep_tasks: usize,
    /// Groups of derivations in several files that tasks ran, and queries the
    /// root list computed on workers.
    cross_file_groups: usize,
    queries_on_workers: usize,
    /// Tasks run again on the index, by the first value they conflicted on.
    conflicting_tasks: usize,
    task_conflicts: BTreeMap<&'static str, usize>,
    /// Files and stages a worker run settled on the index, and derivations
    /// of a cycle among a superstep's work it ran there.
    serial_files: usize,
    serial_stages: usize,
    cycle_members: usize,
    /// The most times one derivation ran within a stage, and which one.
    most_runs: Option<(u16, DerivationId)>,
    /// Loops of statements cleared, and the derivations they ran again.
    pub(crate) loops_cleared: usize,
    pub(crate) loop_members_cleared: usize,
    /// How often loops were cleared, each time settling together from the
    /// first stage, and how many of them were cleared before the waiting
    /// work they belong to was released.
    pub(crate) loop_waves: usize,
    pub(crate) loops_cleared_parked: usize,
    /// Source layers rebuilt because a fact they read moved.
    pub(crate) rebuilt_sources: usize,
    /// Under `GLUALS_PROFILE`: time per kind, the part of it spent
    /// re-evaluating derivations already evaluated, and how often a key's move
    /// queued a reader, by key variant and the writer's and reader's kinds.
    time: BTreeMap<DerivationKind, std::time::Duration>,
    rerun_time: BTreeMap<DerivationKind, std::time::Duration>,
    requeues: BTreeMap<(String, Option<DerivationKind>, DerivationKind), usize>,
    /// Recorded reads by key variant.
    reads: BTreeMap<String, usize>,
    /// The derivations each stage barrier queued.
    stages: Vec<(AnalysisStage, usize)>,
    /// Under `GLUALS_PROFILE`: every derivation evaluated, to count repeats.
    distinct: FxHashSet<DerivationId>,
    /// Under `GLUALS_PROFILE`: each derivation's last evaluation time, and
    /// why it was queued again since.
    last_times: FxHashMap<DerivationId, std::time::Duration>,
    causes: FxHashMap<DerivationId, (String, Option<DerivationKind>)>,
    /// Under `GLUALS_PROFILE`: the time of evaluations a later evaluation of
    /// the same derivation superseded, by what queued the later one (the
    /// moved key's variant and its writer's kind) and the reader's kind.
    superseded:
        BTreeMap<(String, Option<DerivationKind>, DerivationKind), (std::time::Duration, usize)>,
}

fn variant_name(key: &FactKey) -> String {
    if matches!(key, FactKey::DynamicField(boxed) if boxed.1.is_none()) {
        return "DynamicField(wildcard)".to_string();
    }
    let name = format!("{key:?}");
    name.split(['(', ' '])
        .next()
        .unwrap_or_default()
        .to_string()
}

impl EngineStats {
    fn profiling(&self) -> bool {
        crate::profile::profiling()
    }

    /// Adds `elapsed` to `kind`'s time: `reruns` of the `evaluated`
    /// derivations it covers had been evaluated before.
    fn timed(
        &mut self,
        kind: DerivationKind,
        elapsed: std::time::Duration,
        reruns: usize,
        evaluated: usize,
    ) {
        *self.time.entry(kind).or_default() += elapsed;
        if reruns > 0 {
            *self.rerun_time.entry(kind).or_default() +=
                elapsed.mul_f64(reruns as f64 / evaluated.max(1) as f64);
        }
    }

    /// Under `GLUALS_PROFILE`, prints each round's start as it happens, so a
    /// run that settles slowly shows where its rounds go.
    fn round_started(&self, queued: usize) {
        if self.profiling() {
            eprintln!(
                "[engine] round {} starts with {queued} queued after {} evaluations",
                self.rounds,
                self.total_evaluations()
            );
        }
    }

    /// Notes a stage barrier that queued `queued` derivations; under
    /// `GLUALS_PROFILE` prints it as it happens.
    fn stage_started(&mut self, stage: AnalysisStage, queued: usize) {
        self.stages.push((stage, queued));
        if self.profiling() {
            eprintln!(
                "[engine] stage {stage:?} queues {queued} after {} evaluations",
                self.total_evaluations()
            );
            crate::profile::memory::checkpoint(&format!("stage {stage:?}"));
        }
    }

    /// Under `GLUALS_PROFILE`, prints how many waiting readers the settled
    /// focus released.
    fn focus_settled(&self, queued: usize) {
        if self.profiling() {
            eprintln!(
                "[engine] focus settled after {} evaluations, releasing {queued}",
                self.total_evaluations()
            );
        }
    }

    fn requeued(
        &mut self,
        key: &FactKey,
        writer: Option<DerivationId>,
        reader: DerivationId,
        unproduced: bool,
    ) {
        if !self.profiling() {
            return;
        }
        let variant = variant_name(key);
        let across = match (writer, unproduced) {
            (Some(writer), false) if writer.file_id == reader.file_id => "in its file",
            (Some(writer), true) if writer.file_id == reader.file_id => "in its file, unproduced",
            (Some(_), false) => "from another file",
            (Some(_), true) => "from another file, unproduced",
            (None, _) => "outside an evaluation",
        };
        let writer = writer.map(|writer| writer.kind);
        self.causes
            .entry(reader)
            .or_insert_with(|| (format!("{variant} {across}"), writer));
        *self
            .requeues
            .entry((variant, writer, reader.kind))
            .or_default() += 1;
    }

    /// Under `GLUALS_PROFILE`, notes that a stage barrier queued `reader`.
    fn stage_requeued(&mut self, reader: DerivationId) {
        self.requeue_cause(reader, "stage barrier");
    }

    /// Under `GLUALS_PROFILE`, notes what queued `id` again when no moved
    /// key did.
    fn requeue_cause(&mut self, id: DerivationId, cause: &'static str) {
        if self.profiling() {
            self.causes
                .entry(id)
                .or_insert_with(|| (cause.to_string(), None));
        }
    }

    /// Under `GLUALS_PROFILE`, notes that `id` was evaluated in `elapsed`:
    /// its previous evaluation, if any, was superseded, and is charged to
    /// what queued it again.
    fn timed_evaluation(&mut self, id: DerivationId, elapsed: std::time::Duration) {
        if !self.profiling() {
            return;
        }
        let cause = self
            .causes
            .remove(&id)
            .unwrap_or_else(|| ("unattributed".to_string(), None));
        if let Some(previous) = self.last_times.insert(id, elapsed) {
            let entry = self
                .superseded
                .entry((cause.0, cause.1, id.kind))
                .or_default();
            entry.0 += previous;
            entry.1 += 1;
        }
    }

    fn note_runs(&mut self, id: DerivationId, runs: u16) {
        if self.most_runs.is_none_or(|(most, _)| runs > most) {
            self.most_runs = Some((runs, id));
        }
    }

    /// The most times one derivation ran within a stage.
    #[cfg(test)]
    pub(crate) fn most_runs(&self) -> u16 {
        self.most_runs.map_or(0, |(runs, _)| runs)
    }

    fn evaluated(&mut self, id: DerivationId) {
        *self.evaluations.entry(id.kind).or_default() += 1;
        if self.profiling() {
            self.distinct.insert(id);
        }
    }

    /// How many times derivations of `kind` were evaluated.
    #[cfg(test)]
    pub(crate) fn evaluations(&self, kind: DerivationKind) -> usize {
        self.evaluations.get(&kind).copied().unwrap_or(0)
    }

    /// How many files and stages a worker run settled on the index after
    /// their work kept moving.
    #[cfg(test)]
    pub(crate) fn serial_fallbacks(&self) -> usize {
        self.serial_files + self.serial_stages
    }

    /// How many derivations of a cycle among a superstep's work ran on the
    /// index.
    #[cfg(test)]
    pub(crate) fn cycle_members(&self) -> usize {
        self.cycle_members
    }

    /// Each stage the run entered, with how much it queued.
    #[cfg(test)]
    pub(crate) fn stages(&self) -> &[(AnalysisStage, usize)] {
        &self.stages
    }

    pub(crate) fn total_evaluations(&self) -> usize {
        self.evaluations.values().sum()
    }

    /// Prints the counts under `GLUALS_PROFILE`, with how many files had
    /// derivations evaluated or their source layer rebuilt.
    pub(crate) fn report(&self, files: usize) {
        if !self.profiling() || self.evaluations.is_empty() {
            return;
        }
        let kinds = self
            .evaluations
            .iter()
            .map(|(kind, count)| format!("{kind:?}={count}"))
            .collect::<Vec<_>>();
        eprintln!(
            "[engine] evaluations={} rounds={} rebuilt sources={} loops cleared={} ({} derivations, {} waves, {} before release) files={files} {}",
            self.total_evaluations(),
            self.rounds,
            self.rebuilt_sources,
            self.loops_cleared,
            self.loop_members_cleared,
            self.loop_waves,
            self.loops_cleared_parked,
            kinds.join(" ")
        );
        eprintln!(
            "[engine] parallel attempts={} fallbacks={}",
            self.parallel_attempts, self.parallel_fallbacks
        );
        if let Some((runs, id)) = self.most_runs {
            eprintln!("[engine] most runs in a stage={runs} by {id:?}");
        }
        if self.supersteps > 0 {
            eprintln!(
                "[engine] supersteps={} tasks={} conflicting={} serial files={} serial stages={} cycle members={} conflicts={:?}",
                self.supersteps,
                self.superstep_tasks,
                self.conflicting_tasks,
                self.serial_files,
                self.serial_stages,
                self.cycle_members,
                self.task_conflicts
            );
            eprintln!(
                "[engine] cross-file groups={} queries on workers={}",
                self.cross_file_groups, self.queries_on_workers
            );
        }
        let mut distinct = BTreeMap::<DerivationKind, usize>::new();
        for id in &self.distinct {
            *distinct.entry(id.kind).or_default() += 1;
        }
        eprintln!(
            "[engine] distinct={} {}",
            self.distinct.len(),
            distinct
                .iter()
                .map(|(kind, count)| format!("{kind:?}={count}"))
                .collect::<Vec<_>>()
                .join(" ")
        );
        let mut time = self.time.iter().collect::<Vec<_>>();
        time.sort_by(|left, right| right.1.cmp(left.1));
        for (kind, time) in time {
            eprintln!(
                "[engine] time {kind:?} {time:?} rerun {:?} evaluations {} distinct {}",
                self.rerun_time.get(kind).copied().unwrap_or_default(),
                self.evaluations.get(kind).copied().unwrap_or(0),
                distinct.get(kind).copied().unwrap_or(0)
            );
        }
        let mut reads = self.reads.iter().collect::<Vec<_>>();
        reads.sort_by(|left, right| right.1.cmp(left.1));
        let total = reads.iter().map(|(_, count)| **count).sum::<usize>();
        eprintln!(
            "[engine] recorded reads {total}, noted {}",
            derivation::take_noted_reads()
        );
        for (variant, count) in reads.into_iter().take(25) {
            eprintln!("[engine] reads {count} {variant}");
        }
        derivation::report_frames();
        let mut requeues = self.requeues.iter().collect::<Vec<_>>();
        requeues.sort_by(|left, right| right.1.cmp(left.1));
        for ((variant, writer, reader), count) in requeues.into_iter().take(60) {
            let back = if writer.is_some_and(|writer| reader.rank() < writer.rank()) {
                " back"
            } else {
                ""
            };
            eprintln!("[engine] queued {count} {variant} {writer:?} -> {reader:?}{back}");
        }
        let superseded = self
            .superseded
            .values()
            .map(|(time, _)| *time)
            .sum::<std::time::Duration>();
        let count = self
            .superseded
            .values()
            .map(|(_, count)| count)
            .sum::<usize>();
        let last = self.last_times.values().sum::<std::time::Duration>();
        eprintln!(
            "[engine] superseded {superseded:?} over {count} evaluations; last evaluations {last:?}"
        );
        let mut by_cause = BTreeMap::<&str, (std::time::Duration, usize)>::new();
        for ((cause, _, _), (time, count)) in &self.superseded {
            let entry = by_cause.entry(cause.as_str()).or_default();
            entry.0 += *time;
            entry.1 += count;
        }
        let mut by_cause = by_cause.into_iter().collect::<Vec<_>>();
        by_cause.sort_by_key(|(_, (time, _))| std::cmp::Reverse(*time));
        for (cause, (time, count)) in by_cause {
            eprintln!("[engine] superseded by cause {time:?} over {count}: {cause}");
        }
        let mut rows = self.superseded.iter().collect::<Vec<_>>();
        rows.sort_by_key(|(_, (time, _))| std::cmp::Reverse(*time));
        for ((cause, writer, reader), (time, count)) in rows.into_iter().take(40) {
            eprintln!(
                "[engine] superseded {time:?} over {count}: {cause} by {writer:?} -> {reader:?}"
            );
        }
    }
}

/// The groups one file's task runs in a worker superstep, in order.
struct TaskPlan {
    file_id: crate::FileId,
    groups: Vec<PlannedGroup>,
}

impl TaskPlan {
    /// The files the task covers: its own and those of its groups' members,
    /// in order.
    fn touches_file(&self, file_id: crate::FileId) -> bool {
        self.file_id == file_id
            || self
                .groups
                .iter()
                .any(|group| group.members.iter().any(|member| member.file_id == file_id))
    }

    fn files(&self) -> Vec<crate::FileId> {
        let mut files = vec![self.file_id];
        files.extend(
            self.groups
                .iter()
                .flat_map(|group| group.members.iter().map(|member| member.file_id))
                .filter(|file_id| *file_id != self.file_id),
        );
        files.sort_unstable();
        files.dedup();
        files
    }
}

/// A worker superstep from its plan to its install: the file tasks at its
/// rank, the entries it leaves to the root list, and, once started, the
/// snapshot the tasks run on.
pub(crate) struct Superstep {
    rank: u8,
    plans: Vec<TaskPlan>,
    on_root: Vec<(crate::FileId, Vec<(DerivationId, Reason)>)>,
    root: Vec<(DerivationId, Reason)>,
    stop: StopSignal,
    tasks: Option<StartedTasks>,
}

/// The snapshot a superstep's tasks run on, and what they ran once they did.
struct StartedTasks {
    frozen: DbIndex,
    /// For each task, whether its file is finished at the rank once the task
    /// ran every group.
    finishing: Vec<bool>,
    snapshot: Option<derivation::RecordingSnapshot>,
    quarantine: derivation::ReleaseQuarantine,
    cost: Option<Vec<f64>>,
    profiling: bool,
    outcomes: Option<Vec<(Option<TaskOutcome>, std::time::Duration)>>,
}

impl Superstep {
    /// Runs the tasks on worker threads, each on its own fork of the index as
    /// the superstep found it, until the stop signal is reached, then lets go
    /// of the reader graph they shared. `db` only places them on the threads.
    pub(crate) fn run_tasks(&mut self, db: &DbIndex, recipe: &dyn Recipe) {
        let Some(tasks) = &mut self.tasks else {
            return;
        };
        let _running = crate::profile::PhaseGuard::new("superstep: tasks");
        let files = self
            .plans
            .iter()
            .map(|plan| plan.file_id)
            .collect::<Vec<_>>();
        let longest = std::sync::Mutex::new((std::time::Duration::ZERO, 0usize));
        let cost = tasks.cost.take();
        let snapshot = tasks.snapshot.take().expect("a superstep's tasks run once");
        let (frozen, profiling, stop) = (&tasks.frozen, tasks.profiling, &self.stop);
        let (rank, finishing) = (self.rank, &tasks.finishing);
        let started = std::time::Instant::now();
        let mut outcomes =
            super::parallel::map_indexed_tasks_collect(db, &files, cost, |_, idx| {
                let started = std::time::Instant::now();
                let outcome = run_task_on_worker(
                    frozen,
                    &snapshot,
                    &self.plans[idx],
                    recipe,
                    profiling,
                    stop,
                    finishing[idx].then_some(rank),
                );
                let elapsed = started.elapsed();
                crate::profile::add_phase("superstep: task cpu", elapsed, 0);
                let mut longest = lock(&longest);
                if elapsed > longest.0 {
                    *longest = (elapsed, idx);
                }
                (outcome, elapsed)
            });
        let wall = started.elapsed();
        let (longest, longest_idx) = *lock(&longest);
        crate::profile::add_phase("superstep: longest task", longest, 0);
        if crate::profile::phase_enabled() && longest > std::time::Duration::from_millis(20) {
            let plan = &self.plans[longest_idx];
            let longest_file = plan.file_id;
            let mut kinds = BTreeMap::<String, usize>::new();
            for group in &plan.groups {
                for member in &group.members {
                    *kinds.entry(format!("{:?}", member.kind)).or_default() += 1;
                }
            }
            eprintln!(
                "[superstep] longest {}ms of {}ms {longest_file:?} {} groups={} of {} tasks {kinds:?}",
                longest.as_millis(),
                wall.as_millis(),
                db.get_vfs()
                    .get_file_path(&longest_file)
                    .map(|path| path.to_string_lossy().to_string())
                    .unwrap_or_default(),
                plan.groups.len(),
                files.len(),
            );
        }
        drop(snapshot);
        tasks.frozen.release_reader_graph();
        for outcome in outcomes
            .iter_mut()
            .filter_map(|(outcome, _)| outcome.as_mut())
        {
            outcome.fork.release_reader_graph();
        }
        tasks.outcomes = Some(outcomes);
    }
}

/// A group a file's task runs in a worker superstep.
struct PlannedGroup {
    members: Vec<DerivationId>,
    /// Whether every member ran before.
    rerun: bool,
    /// The queued entries it took: the one it was decided for, then the
    /// later ones of its members.
    entries: Vec<(DerivationId, Reason)>,
}

/// When a worker superstep stops between two groups: once one ran, at the
/// slice's deadline or, in a slice that yields, while an edit waits. Both only
/// turn on while the superstep holds the index. A slice of evaluations stops
/// only between supersteps, where [`Engine::run`] counts them: counted across
/// workers, which groups ran would depend on timing.
struct StopSignal {
    /// A slice of no evaluations: it only installs what the tasks ran.
    exhausted: bool,
    deadline: Option<std::time::Instant>,
    interrupt: Option<Arc<std::sync::atomic::AtomicBool>>,
    progressed: std::sync::atomic::AtomicBool,
}

impl StopSignal {
    fn new(slice: Slice, interrupt: Option<&Arc<std::sync::atomic::AtomicBool>>) -> Self {
        Self {
            exhausted: matches!(slice, Slice::Evaluations(0)),
            deadline: match slice {
                Slice::Until(deadline) => Some(deadline),
                Slice::Whole | Slice::Evaluations(_) => None,
            },
            interrupt: interrupt.filter(|_| slice.yields()).cloned(),
            progressed: std::sync::atomic::AtomicBool::new(false),
        }
    }

    /// Notes that a group is about to run.
    fn progress(&self) {
        self.progressed
            .store(true, std::sync::atomic::Ordering::Relaxed);
    }

    /// Whether the groups not yet started wait for the next superstep.
    fn reached(&self) -> bool {
        self.exhausted
            || self.progressed.load(std::sync::atomic::Ordering::Relaxed)
                && (self
                    .deadline
                    .is_some_and(|deadline| std::time::Instant::now() >= deadline)
                    || self.interrupt.as_ref().is_some_and(|interrupt| {
                        interrupt.load(std::sync::atomic::Ordering::Acquire)
                    }))
    }
}

/// What dispatching a queued entry to a worker superstep decided.
enum Dispatched {
    /// Nothing runs: it waits for its stage, or what it read holds.
    Settled,
    /// A task runs the group; whether every member ran before.
    Task(Vec<DerivationId>, bool),
    /// It runs on the index after the barrier: a query, a group with a
    /// member in the workspace or in a file that settles on the index.
    Root,
}

/// What a task ran for one group: each evaluation it files, by its index
/// among the task's, with what it saw of each of its reads.
struct GroupRun {
    members: Vec<DerivationId>,
    records: Vec<(usize, Vec<derivation::Fingerprint>)>,
    rerun: bool,
    all_fresh: bool,
    exec_seq: usize,
    reran_in_task: bool,
    elapsed: Option<std::time::Duration>,
}

/// The loops of `reaches`: its strongly connected components of more than
/// one node.
fn loops_of(reaches: &FxHashMap<DerivationId, Vec<DerivationId>>) -> Vec<Vec<DerivationId>> {
    // Tarjan's algorithm, iterative: the graphs are a superstep's re-queues.
    #[derive(Clone, Copy)]
    struct Visit {
        index: usize,
        low: usize,
        on_stack: bool,
    }
    let mut visits = FxHashMap::<DerivationId, Visit>::default();
    let mut stack = Vec::new();
    let mut loops = Vec::new();
    let mut next_index = 0;
    let empty = Vec::new();
    let mut starts = reaches.keys().copied().collect::<Vec<_>>();
    starts.sort_unstable();
    for start in starts {
        if visits.contains_key(&start) {
            continue;
        }
        let mut path = vec![(start, 0usize)];
        visits.insert(
            start,
            Visit {
                index: next_index,
                low: next_index,
                on_stack: true,
            },
        );
        next_index += 1;
        stack.push(start);
        while let Some(&mut (node, ref mut next)) = path.last_mut() {
            let edges = reaches.get(&node).unwrap_or(&empty);
            if let Some(&target) = edges.get(*next) {
                *next += 1;
                match visits.get(&target).copied() {
                    None => {
                        visits.insert(
                            target,
                            Visit {
                                index: next_index,
                                low: next_index,
                                on_stack: true,
                            },
                        );
                        next_index += 1;
                        stack.push(target);
                        path.push((target, 0));
                    }
                    Some(visit) if visit.on_stack => {
                        let low = visits[&node].low.min(visit.index);
                        visits.get_mut(&node).expect("visited").low = low;
                    }
                    Some(_) => {}
                }
                continue;
            }
            path.pop();
            let visit = visits[&node];
            if let Some(&(parent, _)) = path.last() {
                let low = visits[&parent].low.min(visit.low);
                visits.get_mut(&parent).expect("visited").low = low;
            }
            if visit.low == visit.index {
                let mut component = Vec::new();
                while let Some(member) = stack.pop() {
                    visits.get_mut(&member).expect("visited").on_stack = false;
                    component.push(member);
                    if member == node {
                        break;
                    }
                }
                if component.len() > 1 {
                    loops.push(component);
                }
            }
        }
    }
    loops
}

/// A superstep task's recording to file, with the groups it ran and the keys
/// they touched.
struct RecordedTask {
    recording: derivation::TaskRecording,
    groups: Vec<GroupRun>,
    touched: Vec<HashedKey>,
}

/// The reader graph with a superstep's recordings filed, and what the barrier
/// needs of them.
struct FiledTasks {
    graph: derivation::ReaderGraph,
    /// The groups each task ran and the keys they touched.
    tasks: Vec<(Vec<GroupRun>, Vec<HashedKey>)>,
    on_root: Vec<(Vec<DerivationId>, Vec<HashedKey>)>,
    unowned: Vec<HashedKey>,
    written_slots: Vec<derivation::KeyIdx>,
    dropped_producers: FxHashMap<derivation::KeyIdx, Vec<DerivationId>>,
    ran: FxHashSet<DerivationId>,
    /// The slot of each touched key that has one, in order, with the task
    /// that touched it and its place among that task's keys.
    resolved: Vec<(derivation::KeyIdx, u32, u32)>,
    new_guesses: Vec<DerivationId>,
}

/// Files what a superstep's tasks `recorded` in `graph`, in task order, lets
/// go of what their records no longer keep, ending `quarantine`, and forgets
/// the fingerprints of what they wrote.
fn file_recorded(
    mut graph: derivation::ReaderGraph,
    quarantine: derivation::ReleaseQuarantine,
    recorded: Vec<RecordedTask>,
) -> FiledTasks {
    let mut recordings = Vec::with_capacity(recorded.len());
    let mut tasks = Vec::with_capacity(recorded.len());
    for task in recorded {
        recordings.push(task.recording);
        tasks.push((task.groups, task.touched));
    }
    let mut table = graph.lend_keys();
    let new_keys = crate::profile::phase("records: look up new keys", || {
        par::map(recordings.iter_mut().collect(), |recording| {
            recording.take_new_keys(&table)
        })
    });
    let new_slots = crate::profile::phase("records: intern", || {
        let counts = new_keys.iter().map(Vec::len).collect::<Vec<_>>();
        let slots = table.intern_worker_reads(new_keys.into_iter().flatten().collect());
        let mut rest = slots.as_slice();
        counts
            .into_iter()
            .map(|count| {
                let (task, left) = rest.split_at(count);
                rest = left;
                task.to_vec()
            })
            .collect::<Vec<_>>()
    });
    let filed = crate::profile::phase("records: canonicalise", || {
        let filing = recordings.into_iter().zip(new_slots).zip(&mut tasks);
        par::map(filing.collect(), |((recording, new_slots), (groups, _))| {
            file_task(&table, recording, &new_slots, groups)
        })
    });
    graph.restore_keys(table);
    let mut on_root = Vec::new();
    let mut unowned = Vec::new();
    let mut records = Vec::with_capacity(filed.iter().map(|task| task.records.len()).sum());
    let mut written_slots =
        Vec::with_capacity(filed.iter().map(|task| task.written_slots.len()).sum());
    for task in filed {
        on_root.extend(task.on_root);
        unowned.extend(task.unowned);
        records.extend(task.records);
        written_slots.extend(task.written_slots);
    }
    let new_guesses = graph.file_guesses(&mut records);
    let mut released = Vec::new();
    let mut dropped_producers = FxHashMap::default();
    let list_ran = || {
        tasks
            .iter()
            .flat_map(|(groups, _)| groups.iter().flat_map(|group| &group.members))
            .copied()
            .collect::<FxHashSet<_>>()
    };
    let replace = || {
        crate::profile::phase("records: replace all kept", || {
            graph.replace_all_kept_tracking_dropped(
                records,
                &mut released,
                Some(&mut dropped_producers),
                derivation::new_stamp,
            )
        })
    };
    let ((), ran) = rayon::join(replace, list_ran);
    crate::profile::phase("records: release keys", || graph.release_keys(released));
    let mut table = graph.lend_keys();
    quarantine.finish(&mut table);
    graph.restore_keys(table);
    crate::profile::phase("records: mark written", || {
        graph.mark_written_slots(&mut written_slots)
    });
    let resolve = || {
        let mut resolved = tasks
            .par_iter()
            .enumerate()
            .flat_map(|(task, (_, touched))| {
                let graph = &graph;
                touched
                    .par_iter()
                    .with_min_len(KEYS_PER_JOB)
                    .enumerate()
                    .filter_map(move |(at, key)| {
                        graph
                            .find_slot(key)
                            .map(|slot| (slot, task as u32, at as u32))
                    })
            })
            .collect::<Vec<_>>();
        resolved.par_sort_unstable();
        resolved.dedup_by_key(|(slot, ..)| *slot);
        resolved
            .par_iter()
            .with_min_len(KEYS_PER_JOB)
            .for_each(|(slot, task, at)| {
                graph.forget_moved_slot(*slot, &tasks[*task as usize].1[*at as usize]);
            });
        resolved
    };
    let resolved = crate::profile::phase("records: resolve touched", resolve);
    FiledTasks {
        graph,
        tasks,
        on_root,
        unowned,
        written_slots,
        dropped_producers,
        ran,
        resolved,
        new_guesses,
    }
}

/// What canonicalising a task's recording leaves to file: the records of the
/// evaluations to keep, in order, the groups that read a query the snapshot
/// had no answer for, each with the query outputs it read, and the slots it
/// wrote.
struct FiledTask {
    records: Vec<derivation::KeptRecord>,
    on_root: Vec<(Vec<DerivationId>, Vec<HashedKey>)>,
    /// The primary keys the runs of the groups sent to the root list wrote:
    /// installed with the task, they belong to no record.
    unowned: Vec<HashedKey>,
    written_slots: Vec<derivation::KeyIdx>,
}

/// Canonicalises a task's `recording` into `table`, its new keys interned at
/// `new_slots`, and keeps the record of each evaluation `groups` file.
fn file_task(
    table: &derivation::KeyTable,
    recording: derivation::TaskRecording,
    new_slots: &[derivation::KeyIdx],
    groups: &mut [GroupRun],
) -> FiledTask {
    let (mut evaluations, read_pool, written_slots) = recording
        .canonicalise_ended(new_slots, table)
        .expect("no slot is released while tasks run");
    let total_records: usize = groups.iter().map(|group| group.records.len()).sum();
    let mut filed = FiledTask {
        records: Vec::with_capacity(total_records),
        on_root: Vec::new(),
        unowned: Vec::new(),
        written_slots,
    };
    if total_records < 128 {
        for group in groups {
            if group.records.iter().any(|(at, _)| {
                evaluations[*at]
                    .as_ref()
                    .is_some_and(|(_, canonical)| *canonical)
            }) {
                let discarded = group
                    .records
                    .iter()
                    .filter_map(|(at, _)| evaluations[*at].as_ref());
                let queries = discarded
                    .clone()
                    .flat_map(|(evaluation, _)| {
                        table.read_queries_of(evaluation.read_slots(&read_pool))
                    })
                    .collect();
                filed.unowned.extend(
                    discarded
                        .flat_map(|(evaluation, _)| evaluation.outputs())
                        .filter(|key| key.is_primary())
                        .cloned(),
                );
                filed.on_root.push((group.members.clone(), queries));
                continue;
            }
            for (at, seen) in &mut group.records {
                let (evaluation, _) = evaluations[*at].take().expect("a record is filed once");
                let record = table.keep_ended_record(evaluation, &read_pool, std::mem::take(seen));
                filed.records.push(record);
            }
        }
        return filed;
    }
    let mut kept = Vec::with_capacity(total_records);
    for group in groups {
        if group.records.iter().any(|(at, _)| {
            evaluations[*at]
                .as_ref()
                .is_some_and(|(_, canonical)| *canonical)
        }) {
            let discarded = group
                .records
                .iter()
                .filter_map(|(at, _)| evaluations[*at].as_ref());
            let queries = discarded
                .clone()
                .flat_map(|(evaluation, _)| {
                    table.read_queries_of(evaluation.read_slots(&read_pool))
                })
                .collect();
            filed.unowned.extend(
                discarded
                    .flat_map(|(evaluation, _)| evaluation.outputs())
                    .filter(|key| key.is_primary())
                    .cloned(),
            );
            filed.on_root.push((group.members.clone(), queries));
            continue;
        }
        for (at, seen) in &mut group.records {
            let (evaluation, _) = evaluations[*at].take().expect("a record is filed once");
            kept.push((evaluation, std::mem::take(seen)));
        }
    }
    kept.into_par_iter()
        .map(|(evaluation, seen)| table.keep_ended_record(evaluation, &read_pool, seen))
        .collect_into_vec(&mut filed.records);
    filed
}

/// What [`Engine::check_dispatch`] found of a queued entry.
enum Checked {
    /// It holds, as [`staleness`] found.
    Settled(Staleness),
    Stale(Vec<DerivationId>),
}

/// Whether a queued derivation has to run.
#[derive(PartialEq)]
enum Staleness {
    Stale,
    Holds,
    /// It holds once the reads the edits only moved are recorded as they
    /// stand.
    Rebased(Vec<(derivation::KeyIdx, derivation::Fingerprint)>),
}

fn lock<T>(mutex: &std::sync::Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    mutex
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
}

/// `key`'s current fingerprint, taken once per value.
fn current_fingerprint(db: &DbIndex, key: &HashedKey) -> derivation::Fingerprint {
    db.reader_graph()
        .current_fingerprint(key, |key| db.fact_fingerprint(key))
}

/// The edits a run has taken in and not settled. A read recorded between two of
/// them saw the positions the earlier ones left, so it still holds if the later
/// ones alone, undone, leave the key what it saw.
#[derive(Default)]
struct UnsettledEdits {
    /// Each edit composed with every later one, oldest first, with how many
    /// came before it.
    since: Vec<(u32, derivation::EditMaps)>,
    /// How many edits were taken in.
    taken: u32,
    /// Fingerprints of keys with each of `since` undone, taken once per value:
    /// the same moved key is checked for every reader it queued.
    before: std::sync::Mutex<EditMemo>,
}

/// Each key's fingerprint with every one of [`UnsettledEdits::since`] undone,
/// as far as they were taken.
type EditMemo = FxHashMap<HashedKey, Vec<Option<derivation::Fingerprint>>>;

impl UnsettledEdits {
    fn new(edits: derivation::EditMaps) -> Self {
        let mut unsettled = Self::default();
        unsettled.take(&edits);
        unsettled
    }

    fn is_empty(&self) -> bool {
        self.taken == 0
    }

    /// Takes `later` in and returns whether it is one to tell reads apart by.
    fn take(&mut self, later: &derivation::EditMaps) -> bool {
        if later.is_empty() {
            return false;
        }
        for (_, edits) in &mut self.since {
            *edits = edits.then(later);
        }
        self.since.push((self.taken, later.clone()));
        self.since.retain(|(_, edits)| !edits.is_empty());
        self.taken += 1;
        self.before_mut().clear();
        true
    }

    fn before_mut(&mut self) -> &mut EditMemo {
        self.before
            .get_mut()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
    }

    /// `key`'s fingerprint with `since[at]` undone.
    fn before(&self, db: &DbIndex, key: &HashedKey, at: usize) -> derivation::Fingerprint {
        if let Some(fingerprint) = lock(&self.before).get(key).and_then(|taken| taken[at]) {
            return fingerprint;
        }
        let (_, edits) = &self.since[at];
        let (fingerprint, named) =
            derivation::fingerprint_naming_edited(edits, || db.fact_fingerprint(key));
        let mut memo = lock(&self.before);
        let taken = memo
            .entry(key.clone())
            .or_insert_with(|| vec![None; self.since.len()]);
        if named {
            taken[at] = Some(fingerprint);
        } else {
            for (taken, (_, other)) in taken.iter_mut().zip(&self.since) {
                if other.files().all(|file_id| edits.edits(file_id)) {
                    *taken = Some(fingerprint);
                }
            }
        }
        fingerprint
    }

    /// The place in `since` of the edit that `edits` came before, unless later
    /// ones put back all it moved.
    fn place(&self, edits: u32) -> Option<usize> {
        self.since
            .binary_search_by_key(&edits, |(before, _)| *before)
            .ok()
    }

    /// What `key`, which fingerprints to `now`, held before each edit, oldest
    /// first.
    fn held(
        &self,
        db: &DbIndex,
        key: &HashedKey,
        now: derivation::Fingerprint,
    ) -> Vec<derivation::Fingerprint> {
        (0..self.taken)
            .map(|edits| self.place(edits).map_or(now, |at| self.before(db, key, at)))
            .collect()
    }

    /// Whether a read that saw `seen` of `key`, which fingerprints to `now`,
    /// would see the same value now, wherever the edits moved what it names.
    fn sight(
        &self,
        db: &DbIndex,
        key: &HashedKey,
        now: derivation::Fingerprint,
        seen: derivation::Fingerprint,
    ) -> Sight {
        if seen == db.reader_graph().as_seen_now(now) {
            return Sight::Same;
        }
        for edits in (0..self.taken).rev() {
            let at = self.place(edits);
            let held = at.map_or(now, |at| self.before(db, key, at));
            if seen == derivation::seen_after(edits, held) {
                return match at {
                    Some(at) if held != now => Sight::Moved(at),
                    _ => Sight::Same,
                };
            }
        }
        Sight::Gone
    }
}

/// How a value read before now compares with what the key holds.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Sight {
    Same,
    /// It is the same once the edits from this place in
    /// [`UnsettledEdits::since`] on are undone.
    Moved(usize),
    Gone,
}

/// What [`Engine::net_moved`] judges a moved fact by.
struct NetMoves<'a> {
    checks: &'a LoopChecks,
    /// What a search adds to [`LoopChecks::settled_early`].
    settled_early: Option<&'a FxHashSet<DerivationId>>,
    /// What [`ReadsBefore::holding`] answers.
    holding: Option<&'a FxHashSet<DerivationId>>,
    edits: &'a UnsettledEdits,
}

impl NetMoves<'_> {
    /// Whether the fact `moved` names, read by `member`, now holds another
    /// value than one `member` answered from: any it saw, in whatever stage,
    /// since what another member took from that answer can come back to it
    /// once the fact moved on. A fact `member` waited for it answered nothing
    /// from, unless it settled before the run without it. A removed
    /// derivation's output also counts against what it held before the
    /// removal, and its absence while its file is rebuilt does not.
    fn moved(&self, db: &DbIndex, member: DerivationId, moved: &Moved) -> bool {
        let removed = self.checks.removed_outputs.get(&moved.key).copied();
        let answered = !moved.waited() || (removed.is_none() && self.settled_before_run(member));
        if removed.is_none() && !answered {
            return false;
        }
        let key = HashedKey::new(moved.key.clone());
        let holds = holds(db, self.edits, &key);
        removed.is_some_and(|removed| !holds(removed)) || (answered && !holds(moved.seen()))
    }

    /// Whether `member` holds what a run that settled before this one left: it
    /// ran in this run with a record from before it, or it is a reader that
    /// has not run in it yet; or what a loop cleared with its own held on the
    /// way.
    fn settled_before_run(&self, member: DerivationId) -> bool {
        let evaluator = member.evaluator();
        self.checks.from_before.contains(&evaluator)
            || self.checks.settled_early.contains(&member)
            || self
                .settled_early
                .is_some_and(|settled_early| settled_early.contains(&member))
            || !self.checks.ran.contains(&evaluator)
    }

    /// Whether a fact `member` of `lp` reads from outside the loop now holds
    /// another value than the one `member` had settled on: one it settled on
    /// when it ran, or one of `moved_since`, which moved under it since.
    fn moved_from_outside(
        &self,
        db: &DbIndex,
        lp: &[DerivationId],
        member: DerivationId,
        moved_since: Option<&Vec<Moved>>,
    ) -> bool {
        let graph = db.reader_graph();
        self.checks
            .settled_on
            .get(&member)
            .into_iter()
            .chain(moved_since)
            .flatten()
            .any(|moved| {
                // A fact a removed derivation wrote is read from outside the
                // loop: what the removed writer supplied, nothing in the loop
                // supplies any more.
                self.moved(db, member, moved)
                    && (self.checks.removed_outputs.contains_key(&moved.key) || {
                        let mut producers = graph.suppliers_of_fact(&moved.key).peekable();
                        producers.peek().is_none()
                            || producers.any(|producer| lp.binary_search(&producer).is_err())
                    })
            })
    }

    /// Whether the run changed the loop `lp`: a member of it, or a derivation
    /// that shares a key one writes, is new or read a fact that net-moved.
    /// What such a loop holds rests on what its members held before the run
    /// and on the order they ran in, even if that is what it held.
    fn loop_changed(&self, db: &DbIndex, lp: &[DerivationId]) -> bool {
        with_co_producers(db, lp.iter().copied())
            .into_iter()
            .any(|producer| {
                (self.checks.is_new(&producer)
                    && !self
                        .holding
                        .is_some_and(|holding| holding.contains(&producer)))
                    || self.checks.settled_on.get(&producer).is_some_and(|moved| {
                        moved.iter().any(|moved| self.moved(db, producer, moved))
                    })
            })
    }

    /// Whether a fact read from outside `lp` moved under a member of it or
    /// under a derivation that shares a key one writes: such a co-producer
    /// runs and is cleared with the loop, and what the loop holds can rest on
    /// what it supplied. `moved_since` answers what moved under a member that
    /// has yet to run again.
    fn loop_moved_from_outside<'m>(
        &self,
        db: &DbIndex,
        lp: &[DerivationId],
        moved_since: impl Fn(DerivationId) -> Option<&'m Vec<Moved>>,
    ) -> bool {
        with_co_producers(db, lp.iter().copied())
            .into_iter()
            .any(|producer| self.moved_from_outside(db, lp, producer, moved_since(producer)))
    }
}

/// What running `id` settles that loops close through: the guesses filed for
/// a file's local fallbacks, and any other itself.
fn settled_by(db: &DbIndex, id: DerivationId) -> Vec<DerivationId> {
    match id.kind {
        DerivationKind::LocalFallbacks => db.reader_graph().guesses_of(id.file_id).collect(),
        _ => vec![id],
    }
}

/// The fingerprint of everything running `id` produces, as it stands.
fn outputs_fingerprint(db: &DbIndex, id: DerivationId) -> derivation::Fingerprint {
    let mut outputs = settled_by(db, id)
        .into_iter()
        .flat_map(|settled| db.reader_graph().outputs_of(settled))
        .map(|key| (derivation::fingerprint_of(key), db.fact_fingerprint(key)))
        .collect::<Vec<_>>();
    outputs.sort_unstable();
    derivation::fingerprint_of(&outputs)
}

/// The stored types and dynamic fields one derivation wrote when it last ran,
/// as they stand.
struct HeldFacts {
    types: Vec<(FactKey, crate::db_index::StatementType)>,
    fields: Option<(
        crate::InFiled<rowan::TextRange>,
        Vec<crate::db_index::SiteFact>,
    )>,
}

impl HeldFacts {
    fn of(db: &DbIndex, id: DerivationId) -> Self {
        let types = settled_by(db, id)
            .into_iter()
            .flat_map(|settled| db.reader_graph().outputs_of(settled))
            .filter_map(|key| Some((key.clone(), db.get_type_index().held_type(key)?)))
            .collect();
        let fields = (id.kind == DerivationKind::DynamicFieldWrite).then(|| {
            let site = crate::InFiled::new(id.file_id, id.syntax_id().get_range());
            let facts = db.get_dynamic_field_index().site_facts(&site);
            (site, facts)
        });
        Self { types, fields }
    }

    /// Has what the derivation, which just ran again, wrote hold this besides.
    fn widen(&self, db: &mut DbIndex) {
        for (key, held) in &self.types {
            db.get_type_index_mut().widen_type(key, held.clone());
        }
        if let Some((site, held)) = &self.fields {
            db.get_dynamic_field_index_mut().widen_site(site, held);
        }
    }
}

fn held_facts(db: &DbIndex, group: &[DerivationId]) -> FxHashMap<DerivationId, HeldFacts> {
    group
        .iter()
        .map(|id| (*id, HeldFacts::of(db, *id)))
        .collect()
}

/// The members among `settled` that a fact `counts` accepts net-moved under
/// (see [`NetMoves::moved`]), checked on worker threads but for query outputs,
/// whose fingerprint may compute the query.
fn net_moved_members<'a>(
    db: &DbIndex,
    moves: &NetMoves<'_>,
    settled: impl Iterator<Item = (&'a DerivationId, &'a Vec<Moved>)>,
    counts: impl Fn(&DerivationId, &Moved) -> bool + Sync,
) -> Vec<DerivationId> {
    let settled = settled.collect::<Vec<_>>();
    let on_queries = |moved: &&Moved| moved.key.is_query_output();
    let on_moved_facts = par::map_ref(&settled, KEYS_PER_JOB, |(member, moved)| {
        moved
            .iter()
            .filter(|moved| !on_queries(moved))
            .any(|moved| counts(member, moved) && moves.moved(db, **member, moved))
    });
    settled
        .into_iter()
        .zip(on_moved_facts)
        .filter(|((member, moved), on_moved_facts)| {
            *on_moved_facts
                || moved
                    .iter()
                    .filter(on_queries)
                    .any(|moved| counts(member, moved) && moves.moved(db, **member, moved))
        })
        .map(|((member, _), _)| *member)
        .collect()
}

/// Whether reads of `key` that saw a value (see [`derivation::seen_after`])
/// still hold: it is the same, or the same once `edits`' moves are undone.
fn holds<'a>(
    db: &'a DbIndex,
    edits: &'a UnsettledEdits,
    key: &'a HashedKey,
) -> impl Fn(derivation::Fingerprint) -> bool + 'a {
    holds_current(db, edits, key, || current_fingerprint(db, key))
}

/// [`holds`], with `key`'s fingerprint as `current` takes it.
fn holds_current<'a>(
    db: &'a DbIndex,
    edits: &'a UnsettledEdits,
    key: &'a HashedKey,
    take_current: impl Fn() -> derivation::Fingerprint + 'a,
) -> impl Fn(derivation::Fingerprint) -> bool + 'a {
    let current = std::cell::OnceCell::new();
    move |seen| {
        let now = *current.get_or_init(&take_current);
        edits.sight(db, key, now, seen) != Sight::Gone
    }
}

/// Whether `id`, queued for `reason`, has to run, without changing anything:
/// a reader runs only if a fact it read moved. A stage rule it saw holds:
/// only a stage barrier moves one, and the barrier queues the rule's readers
/// itself.
///
/// A read that held only with `edits` mapped back saw positions an edit
/// moved. An output made from them is still right if the edit's remap
/// rewrote it, or if it names none of the positions the edits since that read
/// moved: with those mapped back it fingerprints as it does now. A fold of
/// every writer's share is judged by this writer's share, which it also wrote:
/// the fold holds the edited files' shares too. Only a derivation that holds is
/// rebased onto the values as they stand: one that runs is recorded again,
/// and one checked again before it runs must still be found to need it.
fn staleness(db: &DbIndex, edits: &UnsettledEdits, id: DerivationId, reason: Reason) -> Staleness {
    let graph = db.reader_graph();
    if reason == Reason::Changed || !graph.stands(id) {
        return Staleness::Stale;
    }
    if !edits.is_empty() {
        return staleness_of_reads(db, edits, id, &graph.recorded_slots(id));
    }
    let stale = graph.is_stale(
        id,
        |key| db.fact_fingerprint(key),
        |key, _| key.is_stage_rule(),
    );
    if stale {
        Staleness::Stale
    } else {
        Staleness::Holds
    }
}

/// The reads of `id` that saw another value than their key's current one, with
/// what each sees now that the edits are followed: that value if the edits
/// only moved it.
fn followed_reads(
    db: &DbIndex,
    edits: &UnsettledEdits,
    id: DerivationId,
) -> Vec<(derivation::KeyIdx, derivation::Fingerprint)> {
    let graph = db.reader_graph();
    let reads = graph.recorded_slots(id).into_iter();
    reads
        .filter_map(|(slot, seen)| {
            let key = graph.live_key(slot).filter(|key| !key.is_stage_rule())?;
            let now = graph.slot_fingerprint(slot, |key| db.fact_fingerprint(key));
            match edits.sight(db, &HashedKey::new(key.clone()), now, seen) {
                Sight::Same => None,
                Sight::Moved(_) => Some((slot, now)),
                Sight::Gone => Some((slot, derivation::UNSEEN)),
            }
        })
        .collect()
}

/// [`staleness`] of a reader queued for its reads, of which only those of
/// `reads` may have seen another value than their key's current one.
fn staleness_of_reads(
    db: &DbIndex,
    edits: &UnsettledEdits,
    id: DerivationId,
    reads: &[(derivation::KeyIdx, derivation::Fingerprint)],
) -> Staleness {
    let graph = db.reader_graph();
    let mut moved = Vec::new();
    let mut since = BTreeSet::new();
    for &(slot, seen) in reads {
        let Some(key) = graph.live_key(slot).filter(|key| !key.is_stage_rule()) else {
            continue;
        };
        let now = graph.slot_fingerprint(slot, |key| db.fact_fingerprint(key));
        if seen == graph.as_seen_now(now) {
            continue;
        }
        match edits.sight(db, &HashedKey::new(key.clone()), now, seen) {
            Sight::Same => {}
            Sight::Moved(at) => {
                since.insert(at);
                moved.push((slot, now));
            }
            Sight::Gone => return Staleness::Stale,
        }
    }
    if moved.is_empty() {
        return Staleness::Holds;
    }
    let outputs = graph.outputs_of(id).collect::<Vec<_>>();
    let holds = outputs.iter().all(|key| {
        key.follows_edits()
            || key
                .writer_share(id)
                .is_some_and(|share| outputs.iter().any(|output| **output == share))
            || {
                let key = HashedKey::new((*key).clone());
                let current = db.fact_fingerprint(&key);
                since
                    .iter()
                    .all(|&at| edits.before(db, &key, at) == current)
            }
    });
    if holds {
        Staleness::Rebased(moved)
    } else {
        Staleness::Stale
    }
}

/// What a task left for the barrier.
struct TaskOutcome {
    fork: DbIndex,
    recording: derivation::TaskRecording,
    groups: Vec<GroupRun>,
    committed: CommittedRuns,
    /// Every key the task may have moved, each once.
    touched: Vec<HashedKey>,
    reruns: Vec<DerivationId>,
}

/// What [`Engine::commit_group`] needs of the groups a task ran, in order.
#[derive(Default)]
struct CommittedRuns {
    /// Whether each member of each group had a record before the superstep.
    recorded: Vec<bool>,
    /// Each read of such a record that an earlier group of the task moved, by
    /// the member's place in `recorded`, with what the member had seen of it.
    moved: Vec<(usize, HashedKey, derivation::Fingerprint)>,
}

const INTRA_TASK_MAX_PASSES: usize = 4;

fn body_first_closure(root: &glua_parser::LuaSyntaxNode, id: DerivationId) -> bool {
    use glua_parser::{LuaAst, LuaAstNode, LuaClosureExpr};
    if id.kind != DerivationKind::Closure {
        return false;
    }
    let Some(closure) = id
        .syntax_id()
        .to_node_from_root(root)
        .and_then(LuaClosureExpr::cast)
    else {
        return false;
    };
    if closure
        .get_params_list()
        .is_none_or(|params| params.get_params().next().is_none())
    {
        return true;
    }
    matches!(
        closure.get_parent::<LuaAst>(),
        Some(LuaAst::LuaLocalFuncStat(_) | LuaAst::LuaLocalStat(_))
    )
}

fn plan_execution_order(frozen: &DbIndex, plan: &TaskPlan, can_reorder: bool) -> Vec<usize> {
    let mut order: Vec<usize> = (0..plan.groups.len()).collect();
    if !can_reorder
        || plan.groups.len() <= 1
        || !plan.groups.iter().any(|group| {
            group.members.len() == 1 && group.members[0].kind == DerivationKind::Closure
        })
    {
        return order;
    }
    let Some(root) = frozen
        .get_vfs()
        .get_syntax_tree(&plan.file_id)
        .map(|tree| tree.get_red_root())
    else {
        return order;
    };
    let keys: Vec<(u32, u8, usize)> = plan
        .groups
        .iter()
        .enumerate()
        .map(|(idx, group)| {
            let first = group.members[0];
            if group.members.len() == 1
                && !frozen.reader_graph().contains(first)
                && body_first_closure(&root, first)
            {
                (u32::from(first.syntax_id().get_range().end()), 1, idx)
            } else {
                (u32::from(first.syntax_id().get_range().start()), 0, idx)
            }
        })
        .collect();
    order.sort_unstable_by_key(|&idx| keys[idx]);
    order
}

/// The reads of `records` that the task moved after `finished_stamp`, with what
/// each saw.
fn reads_moved_in_task(
    db: &DbIndex,
    recorder: &derivation::TaskRecorder,
    records: &[(usize, Vec<derivation::Fingerprint>)],
    finished_stamp: u64,
) -> Vec<(HashedKey, derivation::Fingerprint)> {
    records
        .iter()
        .flat_map(|(at, saw)| {
            recorder.reads_moved_since(*at, finished_stamp, saw, |state| {
                fingerprint_in_task(db, state)
            })
        })
        .collect()
}

/// Runs `plan`'s groups on a fork of `frozen`, recording against `snapshot`,
/// until `stop` is reached: the groups that ran are the first of the plan's.
/// `None` for a task that stopped before its first group. A task that ran them
/// all lets go of its file's caches if that finishes the file at a rank,
/// `finishes`, so the recording keeps no log only they point into.
fn run_task_on_worker(
    frozen: &DbIndex,
    snapshot: &derivation::RecordingSnapshot,
    plan: &TaskPlan,
    recipe: &dyn Recipe,
    profiling: bool,
    stop: &StopSignal,
    finishes: Option<u8>,
) -> Option<TaskOutcome> {
    if stop.reached() {
        return None;
    }
    let mut db = frozen.task_fork();
    let recorder = derivation::TaskRecorder::start_with_capacity(snapshot, plan.groups.len());
    let mut touched = FxHashSet::default();
    let mut written = FxHashSet::default();
    let settle_task = plan.groups.len() > 1;
    let mut groups = Vec::with_capacity(plan.groups.len());
    let mut committed = CommittedRuns::default();
    super::parallel::in_task(&plan.files(), || {
        recipe.in_file_task(plan.file_id, &mut || {
            if !settle_task {
                for (at, group) in plan.groups.iter().enumerate() {
                    if at > 0 && stop.reached() {
                        break;
                    }
                    stop.progress();
                    let started = profiling.then(std::time::Instant::now);
                    let mut all_fresh = true;
                    for member in &group.members {
                        let recorded_before = frozen.reader_graph().contains(*member);
                        if recorded_before {
                            all_fresh = false;
                        }
                        let place = committed.recorded.len();
                        committed
                            .recorded
                            .push(member.kind.settles_loops() && recorded_before);
                        if !touched.is_empty() {
                            let moved = moved_in_task(&db, frozen, &recorder, &written, *member);
                            committed
                                .moved
                                .extend(moved.into_iter().map(|(key, seen)| (place, key, seen)));
                        }
                    }
                    let (records, _) = evaluate_on_worker(
                        &mut db,
                        &recorder,
                        &group.members,
                        &[],
                        recipe,
                        &mut touched,
                        &mut written,
                    );
                    groups.push(GroupRun {
                        members: group.members.clone(),
                        records,
                        rerun: group.rerun,
                        all_fresh,
                        exec_seq: at,
                        reran_in_task: false,
                        elapsed: started.map(|started| started.elapsed()),
                    });
                }
                return;
            }
            let can_reorder =
                !stop.exhausted && stop.deadline.is_none() && stop.interrupt.is_none();
            let order = plan_execution_order(frozen, plan, can_reorder);
            let mut results: Vec<Option<GroupRun>> = (0..plan.groups.len()).map(|_| None).collect();
            let mut per_group_moved: Vec<Vec<(usize, HashedKey, derivation::Fingerprint)>> =
                (0..plan.groups.len()).map(|_| Vec::new()).collect();
            let mut finished_stamp = vec![0u64; plan.groups.len()];
            let mut own_primary_outputs: Vec<Vec<HashedKey>> =
                (0..plan.groups.len()).map(|_| Vec::new()).collect();
            let mut requires_canonical = vec![false; plan.groups.len()];
            let mut primary_writer_group = FxHashMap::<HashedKey, Option<usize>>::default();
            let mut last_write_stamp = 0u64;
            let mut stopped_early = false;

            for (exec_seq, &idx) in order.iter().enumerate() {
                if exec_seq > 0 && stop.reached() {
                    stopped_early = true;
                    break;
                }
                stop.progress();
                let group = &plan.groups[idx];
                let started = profiling.then(std::time::Instant::now);
                let mut all_fresh = true;
                for (m_idx, member) in group.members.iter().enumerate() {
                    if frozen.reader_graph().contains(*member) {
                        all_fresh = false;
                    }
                    if !touched.is_empty() {
                        for (key, seen) in moved_in_task(&db, frozen, &recorder, &written, *member)
                        {
                            per_group_moved[idx].push((m_idx, key, seen));
                        }
                    }
                }
                let (records, any_touched) = evaluate_on_worker(
                    &mut db,
                    &recorder,
                    &group.members,
                    &[],
                    recipe,
                    &mut touched,
                    &mut written,
                );
                let mut primary = Vec::new();
                let mut canonical = false;
                for (at, _) in &records {
                    recorder.with_ended(*at, |evaluation, req_canon| {
                        canonical |= req_canon;
                        for key in evaluation.outputs() {
                            if key.is_primary() {
                                primary.push(key.clone());
                            }
                        }
                    });
                }
                for key in &primary {
                    primary_writer_group
                        .entry(key.clone())
                        .and_modify(|owner| {
                            if *owner != Some(idx) {
                                *owner = None;
                            }
                        })
                        .or_insert(Some(idx));
                }
                own_primary_outputs[idx] = primary;
                requires_canonical[idx] = canonical;
                let stamp = derivation::new_stamp();
                finished_stamp[idx] = stamp;
                if any_touched {
                    last_write_stamp = stamp;
                }
                results[idx] = Some(GroupRun {
                    members: group.members.clone(),
                    records,
                    rerun: group.rerun,
                    all_fresh,
                    exec_seq,
                    reran_in_task: false,
                    elapsed: started.map(|started| started.elapsed()),
                });
            }

            if !stopped_early {
                for _ in 0..INTRA_TASK_MAX_PASSES {
                    let mut any_reran = false;
                    for &idx in &order {
                        if stop.reached() {
                            break;
                        }
                        if requires_canonical[idx] || plan.groups[idx].members.len() != 1 {
                            continue;
                        }
                        if last_write_stamp <= finished_stamp[idx] {
                            continue;
                        }
                        let member = plan.groups[idx].members[0];
                        // Only its last run is filed, and its record keeps
                        // what each one read.
                        if frozen.reader_graph().keeps_reads(&member) {
                            continue;
                        }
                        let written_by_another = |key: &HashedKey| {
                            primary_writer_group
                                .get(key)
                                .is_some_and(|writer| *writer != Some(idx))
                        };
                        if own_primary_outputs[idx].iter().any(|key| {
                            written_by_another(key)
                                || frozen
                                    .reader_graph()
                                    .producers(key)
                                    .any(|producer| producer != member)
                        }) || frozen
                            .reader_graph()
                            .outputs_of(member)
                            .filter(|key| key.is_primary())
                            .any(|key| written_by_another(&HashedKey::new(key.clone())))
                        {
                            continue;
                        }
                        let Some(run) = results[idx].as_ref() else {
                            continue;
                        };
                        let sighted =
                            reads_moved_in_task(&db, &recorder, &run.records, finished_stamp[idx]);
                        if sighted.is_empty() {
                            continue;
                        }
                        let group = &plan.groups[idx];
                        let started = profiling.then(std::time::Instant::now);
                        if member.kind.closes_loops() {
                            let moved = &mut per_group_moved[idx];
                            for (key, seen) in
                                moved_in_task(&db, frozen, &recorder, &written, member)
                                    .into_iter()
                                    .chain(sighted)
                            {
                                if moved
                                    .iter()
                                    .all(|(_, held, sight)| *held != key || *sight != seen)
                                {
                                    moved.push((0, key, seen));
                                }
                            }
                        }
                        let (records, any_touched) = evaluate_on_worker(
                            &mut db,
                            &recorder,
                            &group.members,
                            &own_primary_outputs[idx],
                            recipe,
                            &mut touched,
                            &mut written,
                        );
                        let mut primary = Vec::new();
                        let mut canonical = false;
                        for (at, _) in &records {
                            recorder.with_ended(*at, |evaluation, req_canon| {
                                canonical |= req_canon;
                                for key in evaluation.outputs() {
                                    if key.is_primary() {
                                        primary.push(key.clone());
                                    }
                                }
                            });
                        }
                        for key in &primary {
                            primary_writer_group
                                .entry(key.clone())
                                .and_modify(|owner| {
                                    if *owner != Some(idx) {
                                        *owner = None;
                                    }
                                })
                                .or_insert(Some(idx));
                        }
                        own_primary_outputs[idx] = primary;
                        requires_canonical[idx] = canonical;
                        let stamp = derivation::new_stamp();
                        finished_stamp[idx] = stamp;
                        if any_touched {
                            last_write_stamp = stamp;
                        }
                        let run = results[idx].as_mut().expect("ran in pass 1");
                        run.records = records;
                        run.reran_in_task = true;
                        if let Some(started) = started {
                            let extra = started.elapsed();
                            run.elapsed = Some(run.elapsed.unwrap_or_default() + extra);
                        }
                        any_reran = true;
                    }
                    if !any_reran || stop.reached() {
                        break;
                    }
                }
            }
            for (idx, run) in results.into_iter().enumerate() {
                let Some(run) = run else {
                    continue;
                };
                let base_place = committed.recorded.len();
                for member in &run.members {
                    committed.recorded.push(
                        member.kind.settles_loops() && frozen.reader_graph().contains(*member),
                    );
                }
                for (member_idx, key, seen) in std::mem::take(&mut per_group_moved[idx]) {
                    committed.moved.push((base_place + member_idx, key, seen));
                }
                groups.push(run);
            }
        });
    });
    if let Some(rank) = finishes
        && groups.len() == plan.groups.len()
    {
        recipe.release_file_caches(rank, &[plan.file_id]);
    }
    let reruns = derivation::take_reruns();
    Some(TaskOutcome {
        fork: db,
        recording: recorder.finish(),
        groups,
        committed,
        touched: touched.into_iter().collect(),
        reruns,
    })
}

/// [`Engine::evaluate_group`] in a task: resets the group's outputs on the
/// task's fork and runs it with the task's recorder, then fingerprints what
/// each evaluation read as the fork holds it. Returns the evaluations to file
/// with what each saw of its reads, and adds every key the group touched to
/// `touched`.
fn evaluate_on_worker(
    db: &mut DbIndex,
    recorder: &derivation::TaskRecorder,
    group: &[DerivationId],
    prior_outputs: &[HashedKey],
    recipe: &dyn Recipe,
    task_touched: &mut FxHashSet<HashedKey>,
    task_written: &mut FxHashSet<derivation::KeyIdx>,
) -> (Vec<(usize, Vec<derivation::Fingerprint>)>, bool) {
    if let [member] = group
        && prior_outputs.is_empty()
        && db.reader_graph().output_slots_of(*member).next().is_none()
    {
        recorder.begin(*member);
        recipe.evaluate(db, *member);
        let at = recorder.end();
        let mut any_touched = false;
        recorder.with_ended(at, |evaluation, _| {
            for key in evaluation.outputs().chain(evaluation.moved()) {
                any_touched = true;
                if !task_touched.contains(key) {
                    db.reader_graph().add_written_slots(key, task_written);
                    task_touched.insert(key.clone());
                }
            }
        });
        let seen =
            recorder.fingerprint_reads(at, None, |_| false, |state| fingerprint_in_task(db, state));
        return (vec![(at, seen)], any_touched);
    }
    let mut touched = FxHashSet::default();
    let mut shared = FxHashSet::default();
    let mut discarded: FxHashSet<HashedKey> = prior_outputs.iter().cloned().collect();
    loop {
        let resets = group_resets(db, group, &shared, &discarded);
        let deferred = resets.deferred();
        let GroupResets { front, own, joint } = resets;
        let mut reset = FxHashMap::default();
        let mut recomputing = FxHashMap::default();
        for member in group {
            for (slot, key) in db.reader_graph().output_slots_of(*member) {
                recomputing
                    .entry(HashedKey::new(key.clone()))
                    .or_insert_with(|| {
                        recorder.slot_fingerprint(slot, |state| fingerprint_in_task(db, state))
                    });
            }
        }
        for key in &discarded {
            recomputing.entry(key.clone()).or_insert_with(|| {
                recorder.fingerprint(key, |state| fingerprint_in_task(db, state))
            });
        }
        let written = derivation::capture_writes(|| {
            for key in recomputing
                .keys()
                .filter(|key| key.is_primary() && !deferred.contains(*key))
            {
                db.reset_fact(key);
            }
        });
        if group.len() > 1 {
            reset.extend(front.iter().chain(&written).map(|key| (key.clone(), 0)));
        }
        touched.extend(written);
        derivation::note_recomputing(recomputing.keys().cloned());
        derivation::note_written(
            touched
                .iter()
                .filter(|key| !recomputing.contains_key(*key))
                .cloned(),
        );
        let mut cleared = FxHashSet::default();
        let (evaluations, found) = run_group(
            db,
            group,
            own.into_iter().zip(joint),
            &mut reset,
            &mut cleared,
            |db, member| {
                recorder.begin(member);
                recipe.evaluate(db, member);
                recorder.end()
            },
            |at| recorder.with_ended(*at, |evaluation, _| evaluation.outputs().cloned().collect()),
        );
        if !recomputing.is_empty() {
            derivation::note_recomputed(|key| {
                recomputing.get(key) == Some(&db.fact_fingerprint(key))
            });
        }
        touched.extend(recomputing.into_keys());
        touched.extend(cleared);
        for (at, _) in &evaluations {
            recorder.with_ended(*at, |evaluation, _| {
                touched.extend(evaluation.outputs().chain(evaluation.moved()).cloned());
            });
        }
        if found.is_empty() {
            let records = evaluations
                .into_iter()
                .enumerate()
                .map(|(position, (at, ended))| {
                    let seen = recorder.fingerprint_reads(
                        at,
                        ended,
                        |key| reset_before(&reset, key, position),
                        |state| fingerprint_in_task(db, state),
                    );
                    (at, seen)
                })
                .collect();
            let any_touched = !touched.is_empty();
            for key in touched {
                if !task_touched.contains(&key) {
                    db.reader_graph().add_written_slots(&key, task_written);
                    task_touched.insert(key);
                }
            }
            return (records, any_touched);
        }
        for (at, _) in &evaluations {
            recorder.with_ended(*at, |evaluation, _| {
                discarded.extend(evaluation.outputs().chain(evaluation.moved()).cloned());
            });
        }
        touched.extend(discarded.iter().cloned());
        shared.extend(found);
    }
}

/// The reads of `member`'s record from before the superstep that the groups
/// its task ran before it moved, with what `member` had seen of each: what the
/// serial loop notes of a reader when it evaluates those groups first.
fn moved_in_task(
    db: &DbIndex,
    frozen: &DbIndex,
    recorder: &derivation::TaskRecorder,
    written: &FxHashSet<derivation::KeyIdx>,
    member: DerivationId,
) -> Vec<(HashedKey, derivation::Fingerprint)> {
    if !member.kind.closes_loops() || written.is_empty() {
        return Vec::new();
    }
    let graph = frozen.reader_graph();
    graph
        .reads_among(member, written)
        .filter(|(slot, key, seen)| {
            !key.is_stage_rule()
                && graph.as_seen_now(
                    recorder.slot_fingerprint(*slot, |state| fingerprint_in_task(db, state)),
                ) != *seen
        })
        .map(|(_, key, seen)| (HashedKey::new(key.clone()), seen))
        .collect()
}

/// The fingerprint of a fact as a task's fork holds it: through the reader
/// graph's cache when the task left it as the superstep found it.
fn fingerprint_in_task(
    db: &DbIndex,
    state: derivation::FactStateRef<'_>,
) -> derivation::Fingerprint {
    match state {
        derivation::FactStateRef::Snapshot(slot) => db
            .reader_graph()
            .slot_fingerprint(slot, |key| db.fact_fingerprint(key)),
        derivation::FactStateRef::Written(key) => db.fact_fingerprint(key),
    }
}

/// When a group run resets each primary key its members wrote.
struct GroupResets {
    /// Reset before the group runs: the first member's keys, and the keys a
    /// discarded run wrote or showed two members writing.
    front: FxHashSet<HashedKey>,
    /// Each member's own keys, which no other derivation writes, reset as it
    /// runs.
    own: Vec<Vec<HashedKey>>,
    /// The keys each member is the first of several writers of, reset as it
    /// runs.
    joint: Vec<Vec<HashedKey>>,
}

impl GroupResets {
    /// The keys reset only as a member runs.
    fn deferred(&self) -> FxHashSet<HashedKey> {
        self.own
            .iter()
            .chain(&self.joint)
            .flatten()
            .cloned()
            .collect()
    }
}

/// Which keys a run of `group` resets when: each later member's primary
/// outputs no other member writes (by the records, and not in `shared`), reset
/// when it runs; and, for a group of several, the keys reset before any member
/// runs, the rest of their primary outputs and those in `discarded`.
fn group_resets(
    db: &DbIndex,
    group: &[DerivationId],
    shared: &FxHashSet<HashedKey>,
    discarded: &FxHashSet<HashedKey>,
) -> GroupResets {
    let graph = db.reader_graph();
    let mut resets = GroupResets {
        front: FxHashSet::default(),
        own: vec![Vec::new(); group.len()],
        joint: vec![Vec::new(); group.len()],
    };
    if group.len() == 1 {
        return resets;
    }
    let mut placed = FxHashSet::default();
    for (position, member) in group.iter().enumerate() {
        for key in graph.outputs_of(*member).filter(|key| key.is_primary()) {
            if !placed.insert(key) {
                continue;
            }
            let key = HashedKey::new(key.clone());
            if position == 0 || shared.contains(&key) || discarded.contains(&key) {
                resets.front.insert(key);
            } else if graph
                .producers(&key)
                .all(|producer| producer == *member || producer.kind == DerivationKind::Source)
            {
                resets.own[position].push(key);
            } else {
                resets.joint[position].push(key);
            }
        }
    }
    resets
        .front
        .extend(discarded.iter().filter(|key| key.is_primary()).cloned());
    resets
}

/// Whether `key` was reset as the group ran, at or before the member at
/// `position`, so the member read it as the group leaves it.
fn reset_before(reset: &FxHashMap<HashedKey, usize>, key: &HashedKey, position: usize) -> bool {
    reset.get(key).is_some_and(|from| *from <= position)
}

/// Runs `group`'s members in order, each resetting first the keys `resets`
/// defers to it, its own and the joint ones (none for a group of one), and
/// notes in `reset` the position at which each joint key and what its reset
/// wrote was reset. Stops at the first sign that two members write a primary
/// key not reset before either ran: a key reset as a member runs that an
/// earlier one wrote, or a key two members wrote. Returns the evaluations, each
/// but the last with the stamp it ended at, and the keys that stopped it (none
/// if it ran through).
fn run_group<E>(
    db: &mut DbIndex,
    group: &[DerivationId],
    resets: impl IntoIterator<Item = (Vec<HashedKey>, Vec<HashedKey>)>,
    reset: &mut FxHashMap<HashedKey, usize>,
    cleared: &mut FxHashSet<HashedKey>,
    mut evaluate: impl FnMut(&mut DbIndex, DerivationId) -> E,
    outputs: impl Fn(&E) -> Vec<HashedKey>,
) -> (Vec<(E, Option<u64>)>, FxHashSet<HashedKey>) {
    if let [member] = group {
        return (vec![(evaluate(db, *member), None)], FxHashSet::default());
    }
    let mut evaluations = Vec::with_capacity(group.len());
    // Each primary key written before it was reset, with the position of the
    // member that wrote it first.
    let mut writers = FxHashMap::<HashedKey, usize>::default();
    let steps = group.iter().zip(resets);
    for (position, (member, (own, joint))) in steps.enumerate() {
        let taken = own
            .iter()
            .chain(&joint)
            .filter(|key| writers.contains_key(*key))
            .cloned()
            .collect::<FxHashSet<_>>();
        if !taken.is_empty() {
            return (evaluations, taken);
        }
        let mut moved = derivation::capture_writes(|| {
            for key in &own {
                db.reset_fact(key);
            }
        });
        let joint_moved = derivation::capture_writes(|| {
            for key in &joint {
                db.reset_fact(key);
            }
        });
        for key in joint.into_iter().chain(joint_moved.iter().cloned()) {
            reset.entry(key).or_insert(position);
        }
        moved.extend(joint_moved);
        if !moved.is_empty() {
            derivation::note_written(moved.iter().cloned());
            cleared.extend(moved);
        }
        let evaluation = evaluate(db, *member);
        let mut found = FxHashSet::default();
        for key in outputs(&evaluation)
            .iter()
            .filter(|key| key.is_primary() && !reset.contains_key(*key))
        {
            let first = *writers.entry(key.clone()).or_insert(position);
            if first != position {
                found.insert(key.clone());
            }
        }
        let ended = (position + 1 < group.len()).then(derivation::new_stamp);
        evaluations.push((evaluation, ended));
        if !found.is_empty() {
            return (evaluations, found);
        }
    }
    (evaluations, FxHashSet::default())
}

/// Drops what `key` and every key read out of it held before the edits.
fn forget_before_edits(
    before_edits: &mut EditMemo,
    graph: &derivation::ReaderGraph,
    key: &HashedKey,
) {
    if before_edits.is_empty() {
        return;
    }
    before_edits.remove(key);
    for derived in graph.derived_keys(key) {
        before_edits.remove(&derived);
    }
}

pub(super) fn file_queries(db: &mut DbIndex) -> Vec<HashedKey> {
    let mut released = Vec::new();
    let moved = file_queries_into(db, &mut released);
    db.reader_graph_mut().release_keys(released);
    moved
}

/// Files the reads of the queries computed since this last ran, which makes
/// each a reader of what it read. Returns the outputs their computation moved;
/// the slots the filed records no longer keep go to `released` for the caller
/// to free once the evaluations it holds, which may read them, are filed too.
fn file_queries_into(db: &mut DbIndex, released: &mut Vec<derivation::KeyIdx>) -> Vec<HashedKey> {
    if !db.queries().has_pending() {
        return Vec::new();
    }
    let filings = db.queries().take_pending();
    let graph = db.reader_graph_mut();
    let mut moved = Vec::new();
    let mut records = Vec::with_capacity(filings.len());
    for filing in filings {
        if let Some(key) = filing.moved {
            if let Some(owner) = key.owning_file() {
                let readers = graph.parts_reading_own(owner, &key);
                if !readers.is_empty() {
                    graph.own_facts_moved(owner, readers);
                }
            }
            graph.forget_fingerprint(&key);
            moved.push(key);
        }
        records.push((filing.id, derivation::ViewedReads::from_keys(filing.reads)));
    }
    graph.file_viewed_into(records, released);
    moved
}

/// Panics when `member` computed from a fact that moved since `reads` were
/// fingerprinted, which only another member's apply writes: the record
/// fingerprints reads once every member applied, so the member would hold a
/// result computed from a value it never saw.
fn assert_batch_reads_held(
    db: &DbIndex,
    member: DerivationId,
    reads: &[(HashedKey, derivation::Fingerprint)],
) {
    for (key, seen) in reads {
        assert!(
            db.fact_fingerprint(key) == *seen,
            "{member:?} computed from {key:?}, which another member of its batch moved"
        );
    }
}

/// The batch member each key a batch reset moved belongs to: the producer of
/// the output whose reset wrote it, or of the output itself. A key two
/// members' outputs or resets share, or that a reset outside the members
/// wrote, belongs to none.
#[derive(Default)]
struct ResetOwners(FxHashMap<HashedKey, Option<DerivationId>>);

impl ResetOwners {
    fn note(&mut self, key: HashedKey, producer: Option<DerivationId>) {
        let owner = self.0.entry(key).or_insert(producer);
        if *owner != producer {
            *owner = None;
        }
    }

    fn owner(&self, key: &HashedKey) -> Option<DerivationId> {
        self.0.get(key).copied().flatten()
    }
}

/// Whether a member of `group` now shares a primary output with a derivation
/// outside it, which it ran without.
fn widened(db: &DbIndex, group: &[DerivationId]) -> bool {
    group.iter().any(|member| {
        db.reader_graph().outputs_of(*member).any(|key| {
            key.is_primary()
                && db
                    .reader_graph()
                    .evaluated_producers_of_fact(key)
                    .any(|producer| !group.contains(&producer))
        })
    })
}

/// Whether `members`' full co-producer group already ran from the source layer
/// in canonical order inside the single non-conflicting task `task_idx`.
fn cold_group_already_canonical(
    db: &DbIndex,
    task_idx: usize,
    members: &[DerivationId],
    cold_pos: &FxHashMap<DerivationId, (usize, usize, usize)>,
    dropped_producers: &FxHashMap<derivation::KeyIdx, Vec<DerivationId>>,
) -> bool {
    if members.iter().any(|member| !cold_pos.contains_key(member)) {
        return false;
    }
    let graph = db.reader_graph();
    let full_group = graph.co_producers_of(members.iter().copied());
    let mut prev_seq = None;
    for member in &full_group {
        let Some(&(t_idx, seq, member_idx)) = cold_pos.get(member) else {
            return false;
        };
        if t_idx != task_idx || prev_seq.is_some_and(|prev| (seq, member_idx) <= prev) {
            return false;
        }
        prev_seq = Some((seq, member_idx));
    }
    for member in &full_group {
        for key in graph.outputs_of(*member) {
            if key.is_primary()
                && let Some(slot) = graph.find_slot(&HashedKey::new(key.clone()))
                && dropped_producers.contains_key(&slot)
            {
                return false;
            }
        }
    }
    true
}

/// Whether `id`'s full co-producer group already ran fresh from the source
/// layer in canonical order on the serial loop.
fn serial_cold_group_already_canonical(
    db: &DbIndex,
    id: DerivationId,
    cold_pos: &FxHashMap<DerivationId, u64>,
) -> bool {
    if !cold_pos.contains_key(&id) {
        return false;
    }
    let full_group = db.reader_graph().co_producers_of([id]);
    let mut prev_seq = None;
    for member in &full_group {
        let Some(&seq) = cold_pos.get(member) else {
            return false;
        };
        if prev_seq.is_some_and(|prev| seq <= prev) {
            return false;
        }
        prev_seq = Some(seq);
    }
    true
}

/// The wave of the latest of the other `loops` each of the first `asked` reads
/// from, through keys among `moved`, unless it is read from in turn.
fn latest_upstream(
    db: &DbIndex,
    loops: &[(&[DerivationId], usize)],
    asked: usize,
    moved: &impl Deref<Target = derivation::KeySlots>,
    stop: &derivation::Stop,
) -> Vec<Option<usize>> {
    if loops.len() < 2 {
        return vec![None; asked];
    }
    db.reader_graph().latest_upstream_loops(
        loops,
        asked,
        moved,
        |kind| !matches!(kind, DerivationKind::Source | DerivationKind::Diagnostics),
        stop,
    )
}

/// `ids` and the derivations that share a key one of them writes: a loop
/// through a co-producer of one holds what that one supplied with it.
fn with_co_producers(
    db: &DbIndex,
    ids: impl IntoIterator<Item = DerivationId>,
) -> Vec<DerivationId> {
    db.reader_graph().co_producers_of(ids)
}

/// `id` and every derivation that shares a primary output key with it,
/// transitively, in canonical order.
fn co_producers(db: &DbIndex, id: DerivationId) -> Vec<DerivationId> {
    db.reader_graph().co_producers_of([id])
}

/// Forgets the lent key table if evaluating a group unwinds.
fn scopeguard_lent_keys() -> impl Drop {
    OnDrop(derivation::forget_lent_keys)
}

/// How often one derivation runs on the index within one stage before
/// [`Engine::admit_run`] follows what it produces, and how often that changes
/// before the types it stores widen.
const WIDENS_AFTER: u16 = 8;

/// How often what one derivation produces may change from then on before
/// [`Engine::admit_run`] takes it that the facts it reads do not settle.
const MAX_TURNS: usize = 3 * WIDENS_AFTER as usize;

/// How often one derivation may run on the index within one stage, changing
/// what it produces or not.
const MAX_INDEX_RUNS: u16 = 32 * WIDENS_AFTER;

/// The queued entries one worker superstep takes at most, short of a file's:
/// its tasks' forks and recordings live until it installs them, so this
/// bounds what it holds.
const SUPERSTEP_ENTRIES: usize = 16_384;

/// How many entries of [`SUPERSTEP_ENTRIES`] one at `rank` counts for: a pass
/// over a whole file records as much as the file's statements do.
fn entry_weight(rank: u8) -> usize {
    if rank == DerivationKind::LocalFallbacks.rank() {
        32
    } else {
        1
    }
}

/// Threshold and minimum chunk size for sharding one file's entries at `rank`
/// across worker tasks.
fn shard_min_for_rank(rank: u8) -> Option<(usize, usize)> {
    if rank == DerivationKind::DynamicFieldWrite.rank() {
        Some((32, 16))
    } else if rank == DerivationKind::CallTarget.rank()
        || rank == DerivationKind::CallSiteParam.rank()
    {
        Some((192, 128))
    } else {
        None
    }
}

/// Whether a superstep at `rank` lets go of the memos of the files it finished
/// before it installs what they wrote, rather than after.
fn releases_before_install(rank: u8) -> bool {
    rank != DerivationKind::DynamicFieldWrite.rank() && rank != DerivationKind::NetFlows.rank()
}

/// The distinct files one worker superstep takes at most.
const SUPERSTEP_MAX_FILES: usize = 4096;

/// How often a worker superstep runs one derivation within a stage before the
/// stage settles on the serial loop.
const SUPERSTEP_RUN_LIMIT: u16 = 16;

/// The fewest keys one worker job checks the readers of: an evaluation's
/// handful runs on its own thread rather than waking the pool.
const KEYS_PER_JOB: usize = 64;

/// How many supersteps a group waits for the queries it read before it runs
/// on the index instead.
const QUERY_DEFERRALS: u8 = 2;

/// How often one derivation ran within a stage: in worker superstep tasks,
/// and on the index.
#[derive(Debug, Clone, Copy, Default)]
struct StageRuns {
    in_tasks: u16,
    on_index: u16,
}

/// The runs of each derivation since the run entered its stage, by its slot in
/// the reader graph: a slot changes hands only when its file is replaced, which
/// starts the stages over.
#[derive(Default)]
struct StageRunCounts {
    /// In pages, each empty until a run in it is counted.
    by_slot: Vec<Box<[StageRuns]>>,
    /// The derivations counted while they had no slot.
    unfiled: FxHashMap<DerivationId, StageRuns>,
}

impl StageRunCounts {
    const PAGE: usize = 1 << 10;

    /// The runs of `id`, whose slot is `slot`.
    fn of(&mut self, id: DerivationId, slot: Option<u32>) -> &mut StageRuns {
        let Some(slot) = slot else {
            return self.unfiled.entry(id).or_default();
        };
        let (page, at) = (slot as usize / Self::PAGE, slot as usize % Self::PAGE);
        if page >= self.by_slot.len() {
            self.by_slot.resize_with(page + 1, Box::default);
        }
        let runs = &mut self.by_slot[page];
        if runs.is_empty() {
            *runs = vec![StageRuns::default(); Self::PAGE].into();
        }
        let runs = &mut runs[at];
        if let Some(unfiled) = self.unfiled.remove(&id) {
            *runs = unfiled;
        }
        runs
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
enum SuperstepMode {
    /// The serial engine, one derivation at a time.
    Off,
    /// Each file's task on a worker thread.
    #[default]
    Workers,
}

/// Each of `keys` `graph` holds, with its slot, in order.
fn resolve_slots<'k>(
    graph: &derivation::ReaderGraph,
    keys: &[&'k HashedKey],
) -> Vec<(&'k HashedKey, derivation::KeyIdx)> {
    let slots = par::map_ref(keys, KEYS_PER_JOB, |key| graph.find_slot(key));
    let held = keys.iter().zip(slots);
    held.filter_map(|(key, slot)| Some((*key, slot?))).collect()
}

/// The recorded reads of each reader `wanted` that saw another value than
/// the current one of a key of `keys`, or that value where `edits` moved it
/// from, by slot, with what the reader saw.
fn moved_reads_of(
    db: &DbIndex,
    edits: &UnsettledEdits,
    keys: &FxHashSet<HashedKey>,
    wanted: impl Fn(DerivationId) -> bool + Sync,
) -> FxHashMap<DerivationId, Vec<(derivation::KeyIdx, derivation::Fingerprint)>> {
    let graph = db.reader_graph();
    let keys = keys.iter().collect::<Vec<_>>();
    let found = par::map_ref(&keys, KEYS_PER_JOB, |key| {
        let slot = graph.find_slot(key)?;
        // Fingerprinting a query's output may compute it.
        if key.is_query_output()
            && !graph
                .stale_readers_seen_slot(slot, |_| false)
                .any(|(reader, _)| wanted(reader))
        {
            return None;
        }
        let current = graph.slot_fingerprint(slot, |key| db.fact_fingerprint(key));
        let readers = graph
            .stale_readers_seen_slot(slot, |seen| {
                edits.sight(db, key, current, seen) == Sight::Same
            })
            .filter(|(reader, _)| wanted(*reader))
            .collect::<Vec<_>>();
        (!readers.is_empty()).then_some((slot, readers))
    });
    let mut moved = FxHashMap::<_, Vec<_>>::default();
    for (slot, readers) in found.into_iter().flatten() {
        for (reader, seen) in readers {
            moved.entry(reader).or_default().push((slot, seen));
        }
    }
    for reads in moved.values_mut() {
        reads.sort_unstable();
    }
    moved
}

/// Which diagnostics a settled run may have left stale.
pub(crate) struct StaleCheck {
    /// The files whose diagnostics read a fact that moved in the run.
    files: Vec<crate::FileId>,
    /// Every key the run touched, unless it did not note them from the start.
    touched: Option<Arc<FxHashSet<HashedKey>>>,
}

impl StaleCheck {
    /// The files whose diagnostics read a fact that holds another value now,
    /// with the parts that did. `reported` are those an earlier run left stale
    /// and nothing diagnosed since: what made them so, this run need not have
    /// touched.
    pub(crate) fn run(
        self,
        db: &DbIndex,
        reported: &FxHashSet<crate::FileId>,
    ) -> Vec<(crate::FileId, derivation::Parts)> {
        let graph = db.reader_graph();
        let any_read_moved = |file_id: crate::FileId| {
            let id = DerivationId::diagnostics(file_id);
            graph.is_stale(id, |key| db.fact_fingerprint(key), |_, _| false)
        };
        let Some(touched) = self.touched else {
            let stale = par::map(self.files, |file_id| {
                any_read_moved(file_id).then_some((file_id, derivation::Parts::ALL))
            });
            return stale.into_iter().flatten().collect();
        };
        let files = self.files.iter().copied().collect::<FxHashSet<_>>();
        let moved = moved_reads_of(db, &UnsettledEdits::default(), &touched, |reader| {
            reader.kind == DerivationKind::Diagnostics && files.contains(&reader.file_id)
        });
        let stale = par::map(self.files, |file_id| {
            let reads = moved.get(&DerivationId::diagnostics(file_id));
            let stale = !graph.holds_diagnostics(file_id)
                || reads.is_some()
                || (reported.contains(&file_id) && any_read_moved(file_id));
            debug_assert_eq!(
                stale,
                any_read_moved(file_id),
                "what made {file_id:?}'s diagnostics stale was not touched"
            );
            stale.then(|| {
                let parts = reads.map_or(derivation::Parts::NONE, |reads| {
                    graph.parts_reading(file_id, reads.iter().map(|(slot, _)| *slot))
                });
                (file_id, parts)
            })
        });
        stale.into_iter().flatten().collect()
    }
}

/// `GLUALS_SUPERSTEP`: `off` runs the serial engine; unset or any other value
/// runs each rank whose work spans files a superstep at a time with the tasks
/// on worker threads.
fn superstep_mode() -> SuperstepMode {
    static MODE: std::sync::OnceLock<SuperstepMode> = std::sync::OnceLock::new();
    *MODE.get_or_init(|| match std::env::var("GLUALS_SUPERSTEP").as_deref() {
        Ok("off") => SuperstepMode::Off,
        _ => SuperstepMode::Workers,
    })
}

fn check_settled() -> bool {
    static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ENABLED.get_or_init(|| std::env::var_os("GLUALS_CHECK_SETTLED").is_some())
}

fn check_standing() -> bool {
    static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ENABLED.get_or_init(|| std::env::var_os("GLUALS_CHECK_STANDING").is_some())
}

fn check_convergence() -> bool {
    static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ENABLED.get_or_init(|| std::env::var_os("GLUALS_CHECK_CONVERGENCE").is_some())
}

/// `GLUALS_CHECK_FINGERPRINTS`: recompute every cached fingerprint and panic on
/// a key that moved without being written.
fn check_fingerprints() -> bool {
    static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ENABLED.get_or_init(|| std::env::var_os("GLUALS_CHECK_FINGERPRINTS").is_some())
}

/// Under tests, debug assertions or `GLUALS_CHECK_FINGERPRINTS`: whether a
/// batch checks that no member computed from a fact another member moved.
fn check_batch_reads() -> bool {
    cfg!(any(test, debug_assertions)) || check_fingerprints()
}

#[cfg(test)]
mod tests {
    use std::sync::Mutex;

    use glua_parser::{LuaSyntaxId, LuaSyntaxKind};
    use rowan::{TextRange, TextSize};

    use internment::ArcIntern;
    use smol_str::SmolStr;

    use super::super::parallel;
    use super::*;
    use crate::{
        FileId, LuaDeclId, LuaType, LuaTypeCache, LuaTypeOwner, TypeOps, VirtualWorkspace,
    };

    const FILE: u32 = 90_000;
    const COPIED: u32 = 1;
    const SHARED: u32 = 2;
    const WRITTEN: u32 = 3;

    /// Every recorded derivation with its reads, their fingerprints and its
    /// outputs, each file's call targets, and [`VirtualWorkspace::settled_digest`].
    fn recorded_digest(ws: &mut VirtualWorkspace) -> Vec<String> {
        let mut digest = ws.settled_digest();
        let db = ws.get_db_mut();
        let graph = db.reader_graph();
        let mut ids = graph.derivations().collect::<Vec<_>>();
        ids.sort();
        for id in ids {
            let mut reads = graph
                .reads_of(id)
                .zip(graph.recorded_slots(id))
                .map(|(key, (_, seen))| format!("{key:?}={seen:?}"))
                .collect::<Vec<_>>();
            reads.sort();
            let mut outputs = graph
                .outputs_of(id)
                .map(|key| format!("{key:?}"))
                .collect::<Vec<_>>();
            outputs.sort();
            digest.push(format!("{id:?} reads {reads:?} writes {outputs:?}"));
        }
        let mut targets = db
            .get_call_target_index()
            .file_fingerprints()
            .map(|targets| format!("{targets:?}"))
            .collect::<Vec<_>>();
        targets.sort();
        digest.extend(targets);
        digest
    }

    const INVENTORY: &str = r#"
            Inventory = Inventory or {}
            local META = {}
            META.__index = META
            function META:Add(item, count)
                self.items[item] = (self.items[item] or 0) + count
                return self
            end
            function META:Count(item) return self.items[item] or 0 end
            function Inventory.New(owner)
                return setmetatable({ owner = owner, items = {} }, META)
            end
            function Inventory.Format(value) return tostring(value) end
        "#;

    /// Shops that fill an [`INVENTORY`] and print from it, by path.
    fn inventory_shops() -> Vec<(String, String)> {
        (0..10)
            .map(|index| {
                (
                    format!("lua/autorun/server/sv_shop_{index}.lua"),
                    format!(
                        r#"
                        local inv = Inventory.New("shop{index}")
                        inv:Add("apple", {index}):Add("pear", 1)
                        local total = inv:Count("apple")
                        local label = Inventory.Format(total)
                        local function describe(value) return Inventory.Format(value + {index}) end
                        print(describe(total), label, Inventory.Clear)
                        "#
                    ),
                )
            })
            .collect()
    }

    /// The inventory library with `shops`, by path.
    fn inventory_files(shops: &[(String, String)]) -> Vec<(&str, &str)> {
        std::iter::once(("lua/autorun/sh_inventory.lua", INVENTORY))
            .chain(
                shops
                    .iter()
                    .map(|(path, text)| (path.as_str(), text.as_str())),
            )
            .collect()
    }

    #[test]
    fn call_targets_match_across_analysis_threads_cold_and_after_an_edit() {
        let edited = INVENTORY.replace(
            "function Inventory.Format(value) return tostring(value) end",
            "function Inventory.Format(value) return value * 2 end
            function Inventory.Clear(inv) inv.items = {} end",
        );
        let shops = inventory_shops();
        let files = inventory_files(&shops);
        let edits = [("lua/autorun/sh_inventory.lua", edited.as_str())];
        let _serial = serial_engine();
        let analyse = |threads: usize| {
            parallel::set_analysis_threads(threads);
            let mut ws = VirtualWorkspace::new();
            ws.def_files(files.clone());
            let cold = recorded_digest(&mut ws);
            for (path, text) in edits {
                ws.def_file(path, text);
            }
            let warm = recorded_digest(&mut ws);
            (cold, warm)
        };
        let threads = parallel::THREADS
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        let serial = analyse(1);
        let threaded = analyse(4);
        parallel::set_analysis_threads(0);
        drop(threads);
        assert_eq!(serial, threaded);
    }

    /// Each shop's dynamic fields infer `print` first, under the collecting
    /// view that reads no dynamic field; its call targets, which see dynamic
    /// fields, must still read the missing global's.
    #[test]
    fn call_targets_read_a_missing_globals_dynamic_field_after_the_collecting_pass() {
        let shops = inventory_shops();
        let threads = parallel::THREADS
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        parallel::set_analysis_threads(1);
        let mut ws = VirtualWorkspace::new();
        ws.def_files(inventory_files(&shops));
        parallel::set_analysis_threads(0);
        drop(threads);
        let read = FactKey::dynamic_field(
            crate::DynamicFieldOwner::GlobalPath(crate::GlobalId::new("print")),
            Some("print".into()),
        );
        let graph = ws.get_db_mut().reader_graph();
        let readers = graph
            .derivations()
            .filter(|id| {
                id.kind == DerivationKind::CallTarget && graph.reads_of(*id).any(|key| *key == read)
            })
            .map(|id| id.file_id)
            .collect::<FxHashSet<_>>()
            .len();
        assert_eq!(readers, shops.len());
    }

    /// Readers of `REGISTRY[...]` on both sides of the file whose dynamic
    /// fields make `REGISTRY` a wildcard owner: each reader's dynamic fields
    /// infer the entry through that wildcard state, which the registry file's
    /// dynamic fields write in the same batch.
    #[test]
    fn dynamic_fields_reading_a_peers_wildcard_owner_match_across_threads_and_warm() {
        let registry = r#"
            REGISTRY = REGISTRY or {}
            function Register(name)
                REGISTRY[name] = { damage = 1 }
            end
            Register("pistol")
        "#;
        let readers = (0..10)
            .map(|index| {
                (
                    format!("lua/autorun/sh_reader_{index}.lua"),
                    format!(
                        "local entry = REGISTRY[\"pistol\"]
entry.extra{index} = {index}
print(entry.extra{index}, entry.damage)"
                    ),
                )
            })
            .collect::<Vec<_>>();
        let mut files = readers
            .iter()
            .map(|(path, text)| (path.as_str(), text.as_str()))
            .chain([("lua/autorun/sh_reader_4_registry.lua", registry)])
            .collect::<Vec<_>>();
        files.sort();
        let _serial = serial_engine();
        let analyse = |threads: usize| {
            parallel::set_analysis_threads(threads);
            let mut ws = VirtualWorkspace::new();
            ws.def_files(files.clone());
            (ws.settled_digest(), recorded_digest(&mut ws))
        };
        let threads = parallel::THREADS
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        let serial = analyse(1);
        let recorded = analyse(4);
        parallel::set_analysis_threads(1);
        let mut warm = VirtualWorkspace::new();
        for (path, text) in &files {
            warm.def_file(path, text);
        }
        let warm = warm.settled_digest();
        parallel::set_analysis_threads(0);
        drop(threads);
        assert_eq!(serial.1, recorded.1);
        assert_eq!(recorded.0, warm);
    }

    /// Local fallbacks re-run together after their classes change: each file's
    /// scan reads the declared types its own reset restored from under its
    /// fallbacks, which no other member's reset touches.
    #[test]
    fn local_fallbacks_reading_their_own_reset_match_across_threads_and_cold() {
        let _serial = serial_engine();
        let classes = r#"
            ---@class Entity
            ---@class Radio: Entity
            ---@field Tune fun(self: Radio)
        "#;
        let edited = r#"
            ---@class Entity
            ---@class Radio: Entity
            ---@field Tune fun(self: Radio)
            ---@field Mute fun(self: Radio)
        "#;
        let tuners = (0..10)
            .map(|index| {
                (
                    format!("lua/autorun/client/cl_tuner_{index}.lua"),
                    format!(
                        "---@type Entity
local tuned{index}
tuned{index}:Tune()
print(tuned{index})"
                    ),
                )
            })
            .collect::<Vec<_>>();
        let classes_path = "lua/autorun/sh_radio_classes.lua";
        let mut files = vec![(classes_path, classes)];
        files.extend(
            tuners
                .iter()
                .map(|(path, text)| (path.as_str(), text.as_str())),
        );
        let analyse = |threads: usize| {
            parallel::set_analysis_threads(threads);
            let mut ws = VirtualWorkspace::new();
            ws.def_files(files.clone());
            let uri = ws.virtual_url_generator.new_uri(classes_path);
            ws.def_file(classes_path, edited);
            ws.analysis.remove_file_by_uri(&uri);
            ws.def_file(classes_path, edited);
            (recorded_digest(&mut ws), ws.semantic_digest())
        };
        let threads = parallel::THREADS
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        let serial = analyse(1);
        let recorded = analyse(4);
        let mut final_files = files.clone();
        final_files[0].1 = edited;
        let mut cold = VirtualWorkspace::new();
        cold.def_files(final_files);
        let cold = cold.semantic_digest();
        parallel::set_analysis_threads(0);
        drop(threads);
        let differ = |left: &[String], right: &[String]| {
            let left_set = left.iter().collect::<std::collections::BTreeSet<_>>();
            let right_set = right.iter().collect::<std::collections::BTreeSet<_>>();
            let mut lines = left_set
                .difference(&right_set)
                .map(|line| format!("- {line}"))
                .chain(
                    right_set
                        .difference(&left_set)
                        .map(|line| format!("+ {line}")),
                )
                .collect::<Vec<_>>();
            lines.truncate(20);
            lines.join("\n")
        };
        assert!(
            serial.0 == recorded.0,
            "serial vs recorded records:\n{}",
            differ(&serial.0, &recorded.0)
        );
        assert!(
            recorded.1 == cold,
            "warm vs cold settled:\n{}",
            differ(&recorded.1, &cold)
        );
    }

    fn statement(start: u32) -> DerivationId {
        DerivationId::new(
            DerivationKind::LocalStat,
            FileId::new(FILE),
            LuaSyntaxId::new(
                LuaSyntaxKind::LocalStat.into(),
                TextRange::at(TextSize::new(start), TextSize::new(1)),
            ),
        )
    }

    fn owner(position: u32) -> LuaTypeOwner {
        LuaTypeOwner::Decl(LuaDeclId::new(FileId::new(FILE), TextSize::new(position)))
    }

    fn bind(db: &mut DbIndex, position: u32, typ: LuaType) {
        db.get_type_index_mut()
            .force_bind_type(owner(position), LuaTypeCache::InferType(typ));
    }

    /// Two statements that both write `SHARED`, so they run as one group. The
    /// first copies `WRITTEN`, which only the second writes, and only once it
    /// has a value to write.
    struct Pair {
        written: Mutex<Option<LuaType>>,
    }

    const READER: u32 = 0;
    const WRITER: u32 = 10;

    fn settle(db: &mut DbIndex, engine: &mut Engine, recipe: &dyn Recipe, changed: &[u32]) -> bool {
        for start in changed {
            engine.changed(statement(*start));
        }
        engine.open(db);
        engine.run(db, recipe, Slice::Evaluations(100))
    }

    impl Recipe for Pair {
        fn evaluate(&self, db: &mut DbIndex, id: DerivationId) {
            if id == statement(READER) {
                let seen = db
                    .get_type_index()
                    .get_type_cache(&owner(WRITTEN))
                    .map_or(LuaType::Unknown, |cache| cache.as_type().clone());
                bind(db, COPIED, seen);
            } else if let Some(written) = self.written.lock().unwrap().clone() {
                bind(db, WRITTEN, written);
            }
            bind(db, SHARED, LuaType::Nil);
        }

        fn splits(&self, _: DerivationKind) -> bool {
            false
        }

        fn compute(&self, _: &DbIndex, _: DerivationId) -> Box<dyn std::any::Any + Send> {
            unreachable!("a pair does not split")
        }

        fn apply(&self, _: &mut DbIndex, _: DerivationId, _: Box<dyn std::any::Any + Send>) {
            unreachable!("a pair does not split")
        }
    }

    /// Two statements that both write `SHARED`, so they run as one group. The
    /// second stores its value into `WRITTEN` over what is there; the first
    /// adds to `WRITTEN` only when something is there already.
    struct Push {
        value: Mutex<LuaType>,
    }

    impl Recipe for Push {
        fn evaluate(&self, db: &mut DbIndex, id: DerivationId) {
            let existing = db
                .get_type_index()
                .get_type_cache(&owner(WRITTEN))
                .map(|cache| cache.as_type().clone());
            if id == statement(READER) {
                if let Some(existing) = existing {
                    let pushed = TypeOps::Union.apply(db, &existing, &LuaType::IntegerConst(1));
                    bind(db, WRITTEN, pushed);
                }
            } else {
                let value = self.value.lock().unwrap().clone();
                let stored = match existing {
                    Some(existing) => TypeOps::Union.apply(db, &existing, &value),
                    None => value,
                };
                bind(db, WRITTEN, stored);
            }
            bind(db, SHARED, LuaType::Nil);
        }

        fn splits(&self, _: DerivationKind) -> bool {
            false
        }

        fn compute(&self, _: &DbIndex, _: DerivationId) -> Box<dyn std::any::Any + Send> {
            unreachable!("a push does not split")
        }

        fn apply(&self, _: &mut DbIndex, _: DerivationId, _: Box<dyn std::any::Any + Send>) {
            unreachable!("a push does not split")
        }
    }

    fn text(value: &str) -> LuaType {
        LuaType::StringConst(ArcIntern::from(SmolStr::new(value)))
    }

    /// What `WRITTEN` settles to when the writer's value takes each of
    /// `values` in turn.
    fn pushed_after(values: &[LuaType]) -> Option<LuaType> {
        let mut ws = VirtualWorkspace::new();
        let db = ws.get_db_mut();
        let push = Push {
            value: Mutex::new(values[0].clone()),
        };
        let mut engine = Engine::new(derivation::EditMaps::default(), Schedule::Canonical);
        settle(db, &mut engine, &push, &[READER, WRITER]);
        for value in &values[1..] {
            *push.value.lock().unwrap() = value.clone();
            settle(db, &mut engine, &push, &[WRITER]);
        }
        db.get_type_index()
            .get_type_cache(&owner(WRITTEN))
            .map(|cache| cache.as_type().clone())
    }

    #[test]
    fn a_member_writing_another_members_fact_settles_as_a_cold_build_would() {
        let edited = pushed_after(&[text("old"), text("mid"), text("new")]);

        assert_eq!(edited, pushed_after(&[text("new")]));
    }

    fn copied(db: &DbIndex) -> Option<LuaType> {
        db.get_type_index()
            .get_type_cache(&owner(COPIED))
            .map(|cache| cache.as_type().clone())
    }

    /// Two statements that never settle: the reader copies `WRITTEN` plus one
    /// into `COPIED`, and the writer copies `COPIED` back into `WRITTEN`.
    struct Feedback;

    fn integer(db: &DbIndex, position: u32) -> i64 {
        match db
            .get_type_index()
            .get_type_cache(&owner(position))
            .map(|cache| cache.as_type().clone())
        {
            Some(LuaType::IntegerConst(value)) => value,
            _ => 0,
        }
    }

    impl Recipe for Feedback {
        fn evaluate(&self, db: &mut DbIndex, id: DerivationId) {
            if id == statement(READER) {
                let next = integer(db, WRITTEN) + 1;
                bind(db, COPIED, LuaType::IntegerConst(next));
            } else {
                let copied = integer(db, COPIED);
                bind(db, WRITTEN, LuaType::IntegerConst(copied));
            }
        }

        fn splits(&self, _: DerivationKind) -> bool {
            false
        }

        fn compute(&self, _: &DbIndex, _: DerivationId) -> Box<dyn std::any::Any + Send> {
            unreachable!("feedback does not split")
        }

        fn apply(&self, _: &mut DbIndex, _: DerivationId, _: Box<dyn std::any::Any + Send>) {
            unreachable!("feedback does not split")
        }
    }

    #[test]
    fn a_loop_that_never_settles_stops_where_its_runs_run_out() {
        let mut ws = VirtualWorkspace::new();
        let db = ws.get_db_mut();
        let mut engine = Engine::new(derivation::EditMaps::default(), Schedule::Canonical);
        engine.unsettled_panics = false;
        for start in [READER, WRITER] {
            engine.changed(statement(start));
        }
        engine.open(db);

        let settled = engine.run(db, &Feedback, Slice::Whole);

        assert!(settled);
        assert!(integer(db, WRITTEN) >= MAX_TURNS as i64);
        assert_eq!(integer(db, COPIED), integer(db, WRITTEN));
    }

    /// Two statements in a loop that disagree: the reader stores into `COPIED`
    /// the one of two types `WRITTEN` does not hold, and the writer copies it
    /// into `WRITTEN`.
    struct Dispute;

    impl Recipe for Dispute {
        fn evaluate(&self, db: &mut DbIndex, id: DerivationId) {
            let held = |position| {
                db.get_type_index()
                    .get_type_cache(&owner(position))
                    .map(|cache| cache.as_type().clone())
            };
            if id == statement(READER) {
                let other = match held(WRITTEN) {
                    Some(LuaType::Integer) => LuaType::String,
                    _ => LuaType::Integer,
                };
                bind(db, COPIED, other);
            } else if let Some(copied) = held(COPIED) {
                bind(db, WRITTEN, copied);
            }
        }

        fn splits(&self, _: DerivationKind) -> bool {
            false
        }

        fn compute(&self, _: &DbIndex, _: DerivationId) -> Box<dyn std::any::Any + Send> {
            unreachable!("a dispute does not split")
        }

        fn apply(&self, _: &mut DbIndex, _: DerivationId, _: Box<dyn std::any::Any + Send>) {
            unreachable!("a dispute does not split")
        }
    }

    #[test]
    fn a_loop_whose_rules_take_turns_settles_on_every_type_they_take() {
        let both = LuaType::from_inferred_vec(vec![LuaType::Integer, LuaType::String]);
        for first in [[READER, WRITER], [WRITER, READER]] {
            let mut ws = VirtualWorkspace::new();
            let db = ws.get_db_mut();
            let mut engine = Engine::new(derivation::EditMaps::default(), Schedule::Canonical);
            for start in first {
                engine.changed(statement(start));
            }
            engine.open(db);

            let settled = engine.run(db, &Dispute, Slice::Whole);

            assert_eq!((settled, copied(db)), (true, Some(both.clone())));
        }
    }

    #[test]
    fn a_group_member_reads_a_later_members_own_fact_as_that_member_leaves_it() {
        let mut ws = VirtualWorkspace::new();
        let db = ws.get_db_mut();
        let pair = Pair {
            written: Mutex::new(Some(LuaType::Integer)),
        };
        let mut engine = Engine::new(derivation::EditMaps::default(), Schedule::Canonical);
        settle(db, &mut engine, &pair, &[READER, WRITER]);

        *pair.written.lock().unwrap() = Some(LuaType::String);
        let settled = settle(db, &mut engine, &pair, &[WRITER]);

        assert_eq!((settled, copied(db)), (true, Some(LuaType::String)));
    }

    #[test]
    fn a_group_member_reads_again_a_fact_a_later_member_writes_for_the_first_time() {
        let mut ws = VirtualWorkspace::new();
        let db = ws.get_db_mut();
        let pair = Pair {
            written: Mutex::new(None),
        };
        let mut engine = Engine::new(derivation::EditMaps::default(), Schedule::Canonical);
        settle(db, &mut engine, &pair, &[READER, WRITER]);

        *pair.written.lock().unwrap() = Some(LuaType::String);
        let settled = settle(db, &mut engine, &pair, &[WRITER]);

        assert_eq!((settled, copied(db)), (true, Some(LuaType::String)));
    }

    /// Three statements that all write `SHARED`, so they run as one group.
    /// The first copies `WRITTEN`, which the other two both write.
    struct Trio {
        written: Mutex<LuaType>,
    }

    const THIRD: u32 = 20;

    impl Recipe for Trio {
        fn evaluate(&self, db: &mut DbIndex, id: DerivationId) {
            if id == statement(READER) {
                let seen = db
                    .get_type_index()
                    .get_type_cache(&owner(WRITTEN))
                    .map_or(LuaType::Unknown, |cache| cache.as_type().clone());
                bind(db, COPIED, seen);
            } else {
                let written = self.written.lock().unwrap().clone();
                bind(db, WRITTEN, written);
            }
            bind(db, SHARED, LuaType::Nil);
        }

        fn splits(&self, _: DerivationKind) -> bool {
            false
        }

        fn compute(&self, _: &DbIndex, _: DerivationId) -> Box<dyn std::any::Any + Send> {
            unreachable!("a trio does not split")
        }

        fn apply(&self, _: &mut DbIndex, _: DerivationId, _: Box<dyn std::any::Any + Send>) {
            unreachable!("a trio does not split")
        }
    }

    #[test]
    fn a_group_member_reads_a_fact_two_later_members_write_as_they_leave_it() {
        let mut ws = VirtualWorkspace::new();
        let db = ws.get_db_mut();
        let trio = Trio {
            written: Mutex::new(LuaType::Integer),
        };
        let mut engine = Engine::new(derivation::EditMaps::default(), Schedule::Canonical);

        let settled = settle(db, &mut engine, &trio, &[READER, WRITER, THIRD]);

        assert_eq!((settled, copied(db)), (true, Some(LuaType::Integer)));
    }

    #[test]
    fn a_group_member_reads_again_a_fact_two_later_members_move() {
        let mut ws = VirtualWorkspace::new();
        let db = ws.get_db_mut();
        let trio = Trio {
            written: Mutex::new(LuaType::Integer),
        };
        let mut engine = Engine::new(derivation::EditMaps::default(), Schedule::Canonical);
        settle(db, &mut engine, &trio, &[READER, WRITER, THIRD]);

        *trio.written.lock().unwrap() = LuaType::String;
        let settled = settle(db, &mut engine, &trio, &[WRITER, THIRD]);

        assert_eq!((settled, copied(db)), (true, Some(LuaType::String)));
    }

    fn moved_key(position: u32) -> HashedKey {
        HashedKey::new(FactKey::type_cache(&owner(position)))
    }

    fn settled_reads(engine: &Engine) -> Vec<(DerivationId, Vec<(HashedKey, u64)>)> {
        let mut members = engine
            .loops
            .settled_on
            .iter()
            .map(|(member, moved)| {
                let moved = moved
                    .iter()
                    .map(|moved| (HashedKey::new(moved.key.clone()), moved.seen()))
                    .collect::<Vec<_>>();
                (*member, moved)
            })
            .collect::<Vec<_>>();
        members.sort_by_key(|(member, _)| *member);
        members
    }

    #[test]
    fn a_group_takes_its_moved_reads_by_member_and_keeps_each_distinct_sight() {
        let mut ws = VirtualWorkspace::new();
        let db = ws.get_db_mut();
        let mut engine = Engine::new(derivation::EditMaps::default(), Schedule::Canonical);
        let first = statement(0);
        let second = statement(10);
        let source = DerivationId::new(
            DerivationKind::Source,
            FileId::new(FILE),
            LuaSyntaxId::new(
                LuaSyntaxKind::Block.into(),
                TextRange::at(TextSize::new(0), TextSize::new(1)),
            ),
        );
        let third = statement(20);
        let mut group = PlannedGroup {
            members: vec![first, second, source, third],
            rerun: false,
            entries: vec![(first, Reason::Changed)],
        };
        engine
            .moved_from
            .of(second)
            .push(Moved::new(moved_key(1).into_key(), 7, false));
        let mut moved = vec![
            (0, moved_key(0), 1),
            (1, moved_key(1), 2),
            (1, moved_key(2), 3),
            (1, moved_key(2), 4),
            (1, moved_key(2), 3),
            (2, moved_key(3), 5),
            (3, moved_key(4), 6),
        ];
        let settled = db.analysis_stage() == AnalysisStage::Closed;
        let mut expected = vec![
            (first, vec![(moved_key(0), 1)]),
            (
                second,
                vec![
                    (moved_key(1), 7),
                    (moved_key(1), 2),
                    (moved_key(2), 3),
                    (moved_key(2), 4),
                ],
            ),
            (third, vec![(moved_key(4), 6)]),
        ];
        for idx in 4..512 {
            let position = idx as u32 * 10;
            let member = statement(position);
            let key = moved_key(position);
            group.members.push(member);
            moved.push((idx, key.clone(), 1));
            expected.push((member, vec![(key, 1)]));
        }

        engine.commit_group(
            settled,
            &group,
            &mut group.members.iter().map(|_| false).enumerate(),
            &mut moved.into_iter().peekable(),
        );

        assert_eq!(settled_reads(&engine), expected);
    }

    #[test]
    fn a_parked_loop_through_a_nonclosing_co_producer_is_cleared_before_the_release() {
        let mut ws = VirtualWorkspace::new();
        let db = ws.get_db_mut();
        let first = statement(0);
        let second = statement(10);
        let reader = statement(20);
        let pass = DerivationId::new(
            DerivationKind::AccessorFunc,
            FileId::new(FILE),
            LuaSyntaxId::new(
                LuaSyntaxKind::Block.into(),
                TextRange::at(TextSize::new(40), TextSize::new(1)),
            ),
        );
        let outside = statement(50);
        let shared = moved_key(100);
        let looped = moved_key(101);
        let read = moved_key(102);
        let passed = moved_key(103);
        let upstream = moved_key(104);
        {
            let graph = db.reader_graph_mut();
            graph.replace(
                first,
                vec![(looped.clone(), Some(0)), (passed.clone(), Some(0))],
                vec![shared.clone()],
                |_| 0,
            );
            graph.replace(
                second,
                vec![(shared.clone(), Some(0)), (upstream.clone(), Some(0))],
                vec![looped.clone()],
                |_| 0,
            );
            graph.replace(
                reader,
                vec![(shared.clone(), Some(0))],
                vec![read.clone()],
                |_| 0,
            );
            graph.replace(
                pass,
                vec![(read.clone(), Some(0))],
                vec![shared.clone(), passed.clone()],
                |_| 0,
            );
            graph.replace(outside, Vec::new(), vec![upstream.clone()], |_| 0);
        }
        let released = vec![first, second, reader];
        let mut engine = Engine::new(derivation::EditMaps::default(), Schedule::Canonical);
        // What two members settled on before the release: `passed` is only the
        // nonclosing pass's, `upstream` is from outside the loop.
        engine
            .loops
            .settled_on
            .insert(first, vec![Moved::new(passed.clone().into_key(), 1, false)]);
        engine.loops.settled_on.insert(
            second,
            vec![Moved::new(upstream.clone().into_key(), 1, false)],
        );

        let mut early = vec![first, second];
        early.sort();
        let mut full = vec![first, second, reader, pass];
        full.sort();
        assert_eq!(
            db.reader_graph().read_loops(
                released.iter().copied(),
                DerivationKind::closes_loops,
                |_| true,
                &derivation::Stop::never(),
            ),
            [early]
        );
        assert_eq!(
            db.reader_graph().read_loops(
                with_co_producers(db, released.iter().copied()),
                DerivationKind::closes_loops,
                |_| true,
                &derivation::Stop::never(),
            ),
            [full]
        );
        assert!(
            engine.clear_parked_loops(db, &released),
            "the release-time search skipped a loop the full search clears"
        );
    }

    #[test]
    fn a_removed_output_counts_as_moved_if_its_writer_had_a_moved_fact_unchecked() {
        let mut ws = VirtualWorkspace::new();
        let db = ws.get_db_mut();
        let (unchecked, settled) = (statement(0), statement(10));
        let (moved, written, kept) = (moved_key(100), moved_key(101), moved_key(102));
        let graph = db.reader_graph_mut();
        graph.replace(unchecked, Vec::new(), vec![written.clone()], |_| 0);
        graph.replace(settled, Vec::new(), vec![kept.clone()], |_| 0);
        let mut engine = Engine::new(derivation::EditMaps::default(), Schedule::Canonical);
        engine
            .loops
            .settled_on
            .insert(unchecked, vec![Moved::new(moved.into_key(), 1, true)]);

        engine.note_unchecked_outputs(db, &[FileId::new(FILE)]);
        engine.note_removed_outputs([(written.clone(), 5), (kept.clone(), 5)]);

        assert_eq!(
            [&written, &kept].map(|key| engine.loops.removed_outputs[key.key()]),
            [derivation::UNSEEN, 5]
        );
    }

    #[test]
    fn changed_work_outside_the_focus_waits_for_it() {
        let mut engine = Engine::new(derivation::EditMaps::default(), Schedule::Canonical);
        engine.prioritise(&[FileId::new(FILE)]);

        engine.wait(in_file(FILE + 2), Reason::Read);
        engine.changed(in_file(FILE));
        engine.changed(in_file(FILE + 1));
        engine.changed(in_file(FILE + 2));

        let queued = engine.worklist.files().collect::<Vec<_>>();
        assert_eq!(queued, [FileId::new(FILE)]);
        for parked in [FILE + 1, FILE + 2] {
            let reason = engine.waiting.get(&in_file(parked));
            assert_eq!(reason, Some(&Reason::Changed));
        }
    }

    #[test]
    fn a_file_prioritised_while_loops_settle_runs_before_other_waiting_work() {
        let mut ws = VirtualWorkspace::new();
        let db = ws.get_db_mut();
        let mut engine = Engine::new(derivation::EditMaps::default(), Schedule::Canonical);
        engine.loop_focus.insert(in_file(FILE + 2));
        engine.changed(in_file(FILE));
        engine.changed(in_file(FILE + 1));
        engine.prioritise(&[FileId::new(FILE)]);

        assert!(engine.release_waiting(db));

        let queued = engine.worklist.files().collect::<Vec<_>>();
        assert_eq!(queued, [FileId::new(FILE)]);
        assert!(engine.waiting.get(&in_file(FILE + 1)).is_some());
    }

    /// A file has work while it has an entry queued or waiting, and none once
    /// its last entry is taken or its derivations are replaced.
    #[test]
    fn a_file_has_work_exactly_while_it_has_entries_queued_or_waiting() {
        let mut engine = Engine::new(derivation::EditMaps::default(), Schedule::Canonical);
        engine.prioritise(&[FileId::new(FILE)]);
        engine.changed(in_file(FILE));
        engine.changed(in_file(FILE + 1));
        let queued_and_waiting = [FILE, FILE + 1].map(|file| engine.has_work(FileId::new(file)));

        engine.worklist.pop_first();
        engine.replacing(&DbIndex::new(), &[FileId::new(FILE + 1)]);
        let emptied = [FILE, FILE + 1].map(|file| engine.has_work(FileId::new(file)));

        assert_eq!(
            (queued_and_waiting, emptied),
            ([true, true], [false, false])
        );
    }

    fn in_file(file: u32) -> DerivationId {
        DerivationId::new(
            DerivationKind::LocalStat,
            FileId::new(file),
            LuaSyntaxId::new(
                LuaSyntaxKind::LocalStat.into(),
                TextRange::at(TextSize::new(0), TextSize::new(1)),
            ),
        )
    }

    fn statement_in(file_id: FileId, start: u32) -> DerivationId {
        DerivationId::new(
            DerivationKind::LocalStat,
            file_id,
            LuaSyntaxId::new(
                LuaSyntaxKind::LocalStat.into(),
                TextRange::at(TextSize::new(start), TextSize::new(1)),
            ),
        )
    }

    #[test]
    fn a_bounded_take_takes_whole_files_in_order_and_leaves_the_rest_queued() {
        let (first, second, third) = (
            FileId::new(FILE),
            FileId::new(FILE + 1),
            FileId::new(FILE + 2),
        );
        let workspace = statement_in(FileId::VIRTUAL, 0);
        let mut queue = Queue::new(Schedule::Canonical);
        for file_id in [third, first, second] {
            queue.insert(statement_in(file_id, 0), Reason::Read);
            queue.insert(statement_in(file_id, 4), Reason::Changed);
        }
        queue.insert(workspace, Reason::Changed);
        let rank = DerivationKind::LocalStat.rank();

        let (bounded, cut) = queue.take_rank_bounded(rank, 3, usize::MAX);
        assert_eq!(cut, Some(Schedule::Canonical.file_key(third)));
        let rest = queue.take_rank(rank);

        let entries = |file_id| {
            vec![
                (statement_in(file_id, 4), Reason::Changed),
                (statement_in(file_id, 0), Reason::Read),
            ]
        };
        assert_eq!(
            (bounded, rest, queue.is_empty()),
            (
                vec![(first, entries(first)), (second, entries(second))],
                vec![
                    (third, entries(third)),
                    (FileId::VIRTUAL, vec![(workspace, Reason::Changed)])
                ],
                true
            )
        );

        for file_id in [first, second, third] {
            queue.insert(statement_in(file_id, 0), Reason::Changed);
        }
        let (by_files, cut) = queue.take_rank_bounded(rank, usize::MAX, 2);
        assert_eq!(cut, Some(Schedule::Canonical.file_key(third)));
        assert_eq!(by_files.len(), 2);
        assert_eq!(queue.take_rank(rank).len(), 1);
    }

    #[test]
    fn inserting_entries_together_queues_them_as_inserting_one_by_one() {
        let ids = [FILE + 2, FILE, FILE + 1, FILE]
            .into_iter()
            .enumerate()
            .map(|(at, file)| statement_in(FileId::new(file), at as u32 * 4))
            .collect::<Vec<_>>();
        let queued_before = |queue: &mut Queue| queue.insert(ids[1], Reason::Read);
        let rank = DerivationKind::LocalStat.rank();

        let mut one_by_one = Queue::new(Schedule::Canonical);
        queued_before(&mut one_by_one);
        for id in &ids {
            one_by_one.insert(*id, Reason::Changed);
        }
        let mut together = Queue::new(Schedule::Canonical);
        queued_before(&mut together);
        together.insert_all(ids.iter().map(|id| (*id, Reason::Changed)));

        assert_eq!(together.take_rank(rank), one_by_one.take_rank(rank));
    }

    #[test]
    fn changed_entries_of_every_file_pop_before_read_ones_and_an_upgraded_one_pops_once() {
        let (first, second) = (FileId::new(FILE), FileId::new(FILE + 1));
        let mut queue = Queue::new(Schedule::Canonical);
        queue.insert(statement_in(first, 4), Reason::Read);
        queue.insert(statement_in(first, 0), Reason::Read);
        queue.insert(statement_in(second, 0), Reason::Read);
        queue.insert(statement_in(second, 0), Reason::Changed);
        queue.insert(statement_in(second, 0), Reason::Read);
        queue.insert(statement_in(second, 4), Reason::Read);
        queue.remove(statement_in(second, 4));

        let popped = std::iter::from_fn(|| queue.pop_first()).collect::<Vec<_>>();

        assert_eq!(
            popped,
            [
                (statement_in(second, 0), Reason::Changed),
                (statement_in(first, 0), Reason::Read),
                (statement_in(first, 4), Reason::Read),
            ]
        );
        assert!(![first, second].iter().any(|file| queue.holds_file(*file)));
    }

    /// A split kind whose reader in `FILE` computes from `WRITTEN`, which its
    /// writer in the next file applies.
    struct PeerRead;

    impl Recipe for PeerRead {
        fn evaluate(&self, _: &mut DbIndex, _: DerivationId) {
            unreachable!("peer reads run batched")
        }

        fn splits(&self, _: DerivationKind) -> bool {
            true
        }

        fn compute(&self, db: &DbIndex, id: DerivationId) -> Box<dyn std::any::Any + Send> {
            if id == in_file(FILE) {
                Box::new(
                    db.get_type_index()
                        .get_type_cache(&owner(WRITTEN))
                        .map_or(LuaType::Unknown, |cache| cache.as_type().clone()),
                )
            } else {
                Box::new(LuaType::String)
            }
        }

        fn apply(
            &self,
            db: &mut DbIndex,
            id: DerivationId,
            computed: Box<dyn std::any::Any + Send>,
        ) {
            let value = *computed.downcast::<LuaType>().expect("a type");
            bind(
                db,
                if id == in_file(FILE) { COPIED } else { WRITTEN },
                value,
            );
        }
    }

    #[test]
    #[should_panic(expected = "which another member of its batch moved")]
    fn a_batch_member_computing_from_what_another_applies_is_caught() {
        let _serial = serial_engine();
        let mut ws = VirtualWorkspace::new();
        let db = ws.get_db_mut();
        let mut engine = Engine::new(derivation::EditMaps::default(), Schedule::Canonical);
        engine.changed(in_file(FILE));
        engine.changed(in_file(FILE + 1));
        engine.open(db);
        engine.run(db, &PeerRead, Slice::Evaluations(100));
    }

    /// The reader copies the size of a member slot two writers, at 10 and
    /// 20, contribute to.
    struct SlotContributors {
        reader: u32,
        second: Mutex<bool>,
    }

    /// A reader between the two contributors: a round reaches it after the
    /// first and before the second.
    const BETWEEN_CONTRIBUTORS: u32 = 15;

    fn joined_owner() -> crate::LuaMemberOwner {
        crate::LuaMemberOwner::Type(crate::LuaTypeDeclId::global("RoundJoined"))
    }

    impl Recipe for SlotContributors {
        fn evaluate(&self, db: &mut DbIndex, id: DerivationId) {
            let joined = joined_owner();
            if id == statement(self.reader) {
                let key = crate::LuaMemberKey::name("value");
                let slot = db
                    .get_member_index()
                    .get_members_for_owner_key(&joined, &key)
                    .len();
                let members = db
                    .get_member_index()
                    .get_members(&joined)
                    .map_or(0, |members| members.len());
                bind(db, COPIED, LuaType::IntegerConst((slot + members) as i64));
            } else {
                let count = db
                    .get_type_index()
                    .get_type_cache(&owner(100 + u32::from(id.syntax_id().get_range().start())))
                    .and_then(|cache| match cache.as_type() {
                        LuaType::IntegerConst(count) => Some(*count),
                        _ => None,
                    })
                    .unwrap_or(0);
                if id != statement(WRITER) && !*self.second.lock().unwrap() {
                    return;
                }
                for offset in 0..count {
                    let syntax = LuaSyntaxId::new(
                        LuaSyntaxKind::NameExpr.into(),
                        TextRange::at(
                            id.syntax_id().get_range().start()
                                + TextSize::new(offset as u32 * 1000),
                            TextSize::new(1),
                        ),
                    );
                    let member = crate::LuaMember::new(
                        crate::LuaMemberId::new(syntax, id.file_id),
                        crate::LuaMemberKey::name("value"),
                        crate::LuaMemberFeature::FileFieldDecl,
                        None,
                    );
                    db.get_member_index_mut().add_member(joined.clone(), member);
                }
            }
        }

        fn splits(&self, _: DerivationKind) -> bool {
            false
        }
        fn compute(&self, _: &DbIndex, _: DerivationId) -> Box<dyn std::any::Any + Send> {
            unreachable!()
        }
        fn apply(&self, _: &mut DbIndex, _: DerivationId, _: Box<dyn std::any::Any + Send>) {
            unreachable!()
        }
    }

    fn slot_round_counts(batch: bool) -> (Option<LuaType>, usize) {
        let _serial = serial_engine();
        let mut ws = VirtualWorkspace::new();
        let db = ws.get_db_mut();
        let recipe = SlotContributors {
            reader: BETWEEN_CONTRIBUTORS,
            second: Mutex::new(true),
        };
        let mut engine = Engine::new(derivation::EditMaps::default(), Schedule::Canonical);
        engine.batch_slot_notifications = batch;
        bind(db, 110, LuaType::IntegerConst(1));
        bind(db, 120, LuaType::IntegerConst(1));
        assert!(settle(
            db,
            &mut engine,
            &recipe,
            &[BETWEEN_CONTRIBUTORS, WRITER, 20]
        ));
        let answer = copied(db);
        let before = engine.stats.evaluations(DerivationKind::LocalStat);
        bind(db, 110, LuaType::IntegerConst(2));
        bind(db, 120, LuaType::IntegerConst(2));
        let inputs = [
            HashedKey::new(FactKey::type_cache(&owner(110))),
            HashedKey::new(FactKey::type_cache(&owner(120))),
        ];
        for input in &inputs {
            db.reader_graph().forget_fingerprint(input);
        }
        engine.readers_of(db, inputs.iter());
        engine.open(db);
        assert!(engine.run(db, &recipe, Slice::Evaluations(100)));
        assert_eq!(copied(db), Some(LuaType::IntegerConst(8)));
        let count = engine.stats.evaluations(DerivationKind::LocalStat) - before;
        bind(db, 110, LuaType::IntegerConst(1));
        bind(db, 120, LuaType::IntegerConst(1));
        for input in &inputs {
            db.reader_graph().forget_fingerprint(input);
        }
        assert!(settle(db, &mut engine, &recipe, &[WRITER, 20]));
        for present in [false, true, false, true] {
            *recipe.second.lock().unwrap() = present;
            assert!(settle(db, &mut engine, &recipe, &[20]));
            assert_eq!(
                copied(db),
                Some(LuaType::IntegerConst(if present { 4 } else { 2 }))
            );
        }
        (answer, count)
    }

    #[test]
    fn member_round_notifications_coalesce_two_contributors_and_survive_retraction() {
        let (baseline, eager_count) = slot_round_counts(false);
        let (batched, batched_count) = slot_round_counts(true);
        assert_eq!(baseline, Some(LuaType::IntegerConst(4)));
        assert_eq!(batched, baseline);
        assert!(
            batched_count < eager_count,
            "batch {batched_count}, eager {eager_count}"
        );
        eprintln!("slot round fixture: eager={eager_count}, batched={batched_count}");
    }
    #[test]
    fn member_round_notifications_preserve_first_absent_sighting_before_flush() {
        let mut ws = VirtualWorkspace::new();
        let db = ws.get_db_mut();
        let recipe = SlotContributors {
            reader: READER,
            second: Mutex::new(true),
        };
        let mut engine = Engine::new(derivation::EditMaps::default(), Schedule::Canonical);
        engine.batch_slot_notifications = true;
        bind(db, 110, LuaType::IntegerConst(1));
        engine.changed(statement(READER));
        engine.open(db);
        assert!(!engine.run(db, &recipe, Slice::Evaluations(1)));
        let _recording = derivation::begin(statement(WRITER));
        recipe.evaluate(db, statement(WRITER));
        let evaluation = derivation::end();
        let mut touched = evaluation.outputs().cloned().collect::<FxHashSet<_>>();
        engine.record(
            db,
            vec![(evaluation, None)],
            &mut touched,
            &FxHashMap::default(),
            || "slot publication fixture".into(),
        );
        engine.readers_of(db, touched.iter());
        assert!(!engine.pending_slot_notifications.is_empty());
        assert!(
            engine
                .moved_from
                .get(statement(READER))
                .is_some_and(|moved| moved.iter().any(|entry| matches!(
                    &entry.key,
                    FactKey::MemberOwnerMap(_)
                ) && entry.seen()
                    == derivation::ABSENT))
        );
        assert!(engine.run(db, &recipe, Slice::Whole));
        assert_eq!(copied(db), Some(LuaType::IntegerConst(2)));
    }

    #[test]
    fn member_round_notifications_preserve_date_self_normalization_cycle() {
        let digest = |batch| {
            TEST_SLOT_BATCH.with(|value| value.set(Some(batch)));
            let _restore = OnDrop(|| TEST_SLOT_BATCH.with(|value| value.set(None)));
            let mut ws = VirtualWorkspace::new();
            ws.analysis.init_std_lib();
            ws.def_file(
                "lua/autorun/sh_date.lua",
                include_str!("../test/fixtures/member_round_date.lua"),
            );
            ws.settled_digest()
        };
        let eager = digest(false);
        let batched = digest(true);
        let eager_set = eager.iter().collect::<BTreeSet<_>>();
        let batched_set = batched.iter().collect::<BTreeSet<_>>();
        let differences = eager_set
            .symmetric_difference(&batched_set)
            .collect::<Vec<_>>();
        assert!(eager == batched, "{differences:#?}");
    }
    #[test]
    fn a_focus_file_whose_work_settled_leaves_the_focus_ahead_of_the_rest() {
        let mut engine = Engine::new(derivation::EditMaps::default(), Schedule::Canonical);
        let settled = FileId::new(FILE + 1);
        engine.prioritise(&[settled, FileId::new(FILE)]);
        engine.changed(statement(1));

        assert!(engine.in_focus(FileId::new(FILE)));
        assert!(!engine.in_focus(settled));
        assert!(engine.is_settling(settled));
    }

    #[test]
    fn member_round_notifications_are_flushed_before_a_slice_returns() {
        let _serial = serial_engine();
        let mut ws = VirtualWorkspace::new();
        let db = ws.get_db_mut();
        let recipe = SlotContributors {
            reader: READER,
            second: Mutex::new(true),
        };
        let mut engine = Engine::new(derivation::EditMaps::default(), Schedule::Canonical);
        engine.batch_slot_notifications = true;
        bind(db, 110, LuaType::IntegerConst(1));
        engine.changed(statement(READER));
        engine.changed(statement(WRITER));
        engine.open(db);
        assert!(!engine.run(db, &recipe, Slice::Evaluations(1)));
        assert!(!engine.run(db, &recipe, Slice::Evaluations(1)));
        assert!(engine.pending_slot_notifications.is_empty());
        assert!(engine.is_settling(FileId::new(FILE)));
        assert!(engine.run(db, &recipe, Slice::Whole));
        assert_eq!(copied(db), Some(LuaType::IntegerConst(2)));
    }

    fn stale_after_foreign_type_write(value: i64) -> (FileId, Vec<FileId>) {
        let mut ws = VirtualWorkspace::new();
        let diagnosed = ws.def_file("lua/autorun/diagnosed.lua", "local value = 1");
        let writer = ws.def_file("lua/autorun/writer.lua", "return");
        let owner = LuaTypeOwner::Decl(LuaDeclId::new(diagnosed, TextSize::new(6)));
        let fact = HashedKey::new(FactKey::type_cache(&owner));
        let write = |db: &mut DbIndex, value| {
            db.get_type_index_mut().force_bind_type(
                owner.clone(),
                LuaTypeCache::InferType(LuaType::IntegerConst(value)),
            );
        };
        write(ws.get_db_mut(), 1);
        let compilation = &mut ws.analysis.compilation;
        compilation.diagnose(diagnosed, &Default::default(), None, |_| {
            derivation::note_read(|| fact.key().clone());
            Some(Default::default())
        });
        compilation.file_some_diagnostic_reads(1);
        let db = compilation.get_db_mut();
        assert_eq!(
            db.reader_graph()
                .reads_of(DerivationId::diagnostics(diagnosed))
                .collect::<Vec<_>>(),
            vec![&FactKey::FilePath(diagnosed)],
        );

        let mut engine = Engine::new(derivation::EditMaps::default(), Schedule::Canonical);
        let before = Engine::index_before_diagnostic_writes(db);
        let id = DerivationId::new(
            DerivationKind::LocalStat,
            writer,
            LuaSyntaxId::new(LuaSyntaxKind::LocalStat.into(), TextRange::default()),
        );
        let _recording = derivation::begin(id);
        write(db, value);
        let evaluation = derivation::end();
        let mut touched = FxHashSet::default();
        engine.record(
            db,
            vec![(evaluation, None)],
            &mut touched,
            &FxHashMap::default(),
            String::new,
        );
        engine.readers_of(db, touched.iter());
        engine.finish_diagnostic_writes(db, before);
        let stale = engine.stale_diagnostics(db, &FxHashSet::default());
        (diagnosed, stale.into_iter().map(|(file, _)| file).collect())
    }

    #[test]
    fn a_foreign_write_invalidates_diagnostics_with_elided_same_file_reads() {
        let (file, stale) = stale_after_foreign_type_write(2);
        assert_eq!(stale, vec![file]);
    }

    #[test]
    fn an_identical_foreign_write_leaves_diagnostics_fresh() {
        let (_, stale) = stale_after_foreign_type_write(1);
        assert!(stale.is_empty());
    }

    /// A query the evaluations computed is filed with them: a key only its
    /// previous record and an unfiled evaluation read stays live for the
    /// evaluation's record.
    #[test]
    fn a_query_filed_with_an_evaluation_keeps_the_keys_the_evaluation_read() {
        let mut ws = VirtualWorkspace::new();
        let db = ws.get_db_mut();
        let read = HashedKey::new(FactKey::type_cache(&owner(WRITTEN)));
        let query = DerivationId::new(
            DerivationKind::ReceiverAuthority,
            FileId::new(FILE),
            LuaSyntaxId::new(
                LuaSyntaxKind::ClosureExpr.into(),
                TextRange::at(TextSize::new(WRITTEN), TextSize::new(1)),
            ),
        );
        db.reader_graph_mut().file_viewed(vec![(
            query,
            derivation::ViewedReads::from_keys(vec![(read.clone(), 1)]),
        )]);
        derivation::lend_keys(db.reader_graph_mut().lend_keys());
        let lent = scopeguard_lent_keys();
        let recording = derivation::begin(statement(READER));
        let _ = db.get_type_index().get_type_cache(&owner(WRITTEN));
        drop(recording);
        let evaluation = derivation::end();
        db.reader_graph_mut().restore_keys(derivation::take_keys());
        std::mem::forget(lent);
        db.queries()
            .receiver_authority
            .queue_filing(query, Vec::new());

        let engine = Engine::new(derivation::EditMaps::default(), Schedule::Canonical);
        engine.record(
            db,
            vec![(evaluation, None)],
            &mut FxHashSet::default(),
            &FxHashMap::default(),
            String::new,
        );

        assert!(
            db.reader_graph()
                .reads_of(statement(READER))
                .any(|key| key == read.key())
        );
    }

    #[test]
    fn member_round_notifications_mark_receiver_query_stale_before_flush() {
        use glua_parser::{LuaAstNode, LuaClosureExpr};
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def_file(
            "lua/autorun/sh_receiver_query.lua",
            r#"
---@class BatchReceiver
local typed = {}
local holder = { receiver = typed }
function holder.receiver:Use() end
"#,
        );
        let db = ws.get_db_mut();
        let closure = db
            .get_vfs()
            .get_syntax_tree(&file_id)
            .unwrap()
            .get_chunk_node()
            .descendants::<LuaClosureExpr>()
            .next()
            .unwrap();
        let signature = crate::LuaSignatureId::new(file_id, closure.get_position());
        assert!(*db.queries().receiver_authority.get(db, signature));
        file_queries(db);
        let key = crate::LuaMemberKey::name("receiver");
        let member = db
            .get_member_index()
            .get_current_members_for_key(&key)
            .into_iter()
            .find(|member| member.get_file_id() == file_id)
            .unwrap()
            .get_id();
        let owner = db
            .get_member_index()
            .get_member_owner(&member)
            .unwrap()
            .clone();
        db.get_member_index_mut()
            .rekey_member(member, crate::LuaMemberKey::name("renamed"))
            .unwrap();
        let slot = HashedKey::new(FactKey::member_slot(owner.clone(), key));
        let map = HashedKey::new(FactKey::member_owner_map(owner));
        db.reader_graph().forget_fingerprint(&slot);
        db.reader_graph().forget_fingerprint(&map);
        let mut engine = Engine::new(derivation::EditMaps::default(), Schedule::Canonical);
        engine.readers_of(db, [&slot, &map]);
        assert!(!engine.pending_slot_notifications.is_empty());
        assert!(!*db.queries().receiver_authority.get(db, signature));
    }

    const RELAY: u32 = 1000;
    const RELAY_PAIRED: u32 = 1010;
    const RELAY_SHARED: u32 = 2000;

    fn relay_owner(file_id: FileId, position: u32) -> LuaTypeOwner {
        LuaTypeOwner::Decl(LuaDeclId::new(file_id, TextSize::new(position)))
    }

    fn relay_statement(file_id: FileId, start: u32) -> DerivationId {
        DerivationId::new(
            DerivationKind::LocalStat,
            file_id,
            LuaSyntaxId::new(
                LuaSyntaxKind::LocalStat.into(),
                TextRange::at(TextSize::new(start), TextSize::new(1)),
            ),
        )
    }

    fn bind_relay(db: &mut DbIndex, owner: LuaTypeOwner, typ: LuaType) {
        db.get_type_index_mut()
            .force_bind_type(owner, LuaTypeCache::InferType(typ));
    }

    /// Statements of one rank, one per file but two in the third: the first
    /// file's binds `value`, every other copies it, and each file's bind one
    /// fact they share.
    struct Relay {
        source: FileId,
        value: LuaType,
    }

    impl Recipe for Relay {
        fn evaluate(&self, db: &mut DbIndex, id: DerivationId) {
            let source = relay_owner(self.source, RELAY);
            if id.file_id == self.source {
                bind_relay(db, source, self.value.clone());
                return;
            }
            let seen = db
                .get_type_index()
                .get_type_cache(&source)
                .map_or(LuaType::Unknown, |cache| cache.as_type().clone());
            let start = u32::from(id.syntax_id().get_range().start());
            bind_relay(db, relay_owner(id.file_id, start), seen);
            bind_relay(db, relay_owner(id.file_id, RELAY_SHARED), LuaType::Nil);
        }

        fn splits(&self, _: DerivationKind) -> bool {
            false
        }

        fn compute(&self, _: &DbIndex, _: DerivationId) -> Box<dyn std::any::Any + Send> {
            unreachable!("a relay does not split")
        }

        fn apply(&self, _: &mut DbIndex, _: DerivationId, _: Box<dyn std::any::Any + Send>) {
            unreachable!("a relay does not split")
        }
    }

    /// A workspace of an addon's source file and five readers, with the
    /// [`Relay`] statements in them; the source's file comes first.
    fn relay_workspace() -> (VirtualWorkspace, Relay, Vec<FileId>, Vec<DerivationId>) {
        let mut ws = VirtualWorkspace::new();
        let mut files = vec![ws.def_file("lua/autorun/sh_relay_source.lua", "local relay = 1")];
        files.extend((1..=5).map(|index| {
            ws.def_file(
                &format!("lua/autorun/server/sv_relay_{index}.lua"),
                "local relay = 1",
            )
        }));
        assert!(files.is_sorted(), "the source's file comes first");
        let mut statements = files
            .iter()
            .map(|file_id| relay_statement(*file_id, RELAY))
            .collect::<Vec<_>>();
        statements.push(relay_statement(files[2], RELAY_PAIRED));
        let recipe = Relay {
            source: files[0],
            value: LuaType::IntegerConst(7),
        };
        (ws, recipe, files, statements)
    }

    /// [`recorded_digest`] of a workspace the relays settled in.
    fn relay_digest(ws: &mut VirtualWorkspace) -> Vec<String> {
        recorded_digest(ws)
    }

    fn queued_reasons(engine: &Engine) -> Vec<(DerivationId, Reason)> {
        let mut queued = engine
            .worklist
            .runs
            .iter()
            .flat_map(|((_, reason, ..), run)| run.iter().map(move |id| (*id, *reason)))
            .collect::<Vec<_>>();
        queued.sort();
        queued
    }

    /// Every entry the carried groups took.
    fn carried_reasons(engine: &Engine) -> Vec<(DerivationId, Reason)> {
        let mut carried = engine
            .carried
            .iter()
            .flat_map(|plan| &plan.groups)
            .flat_map(|group| group.entries.iter().copied())
            .collect::<Vec<_>>();
        carried.sort();
        carried
    }

    /// What a cold build of the relays did in its first worker superstep, run
    /// in `slice`, and once every later one, each in `slice` too, and a whole
    /// run settled it.
    struct RelayRun {
        evaluated_first: usize,
        queued_after_first: Vec<(DerivationId, Reason)>,
        carried_after_first: Vec<(DerivationId, Reason)>,
        supersteps: usize,
        digest: Vec<String>,
    }

    fn relay_run(slice: Slice, interrupted: bool) -> RelayRun {
        let (mut ws, recipe, _, statements) = relay_workspace();
        let db = ws.get_db_mut();
        let mut engine = Engine::new(derivation::EditMaps::default(), Schedule::Canonical);
        engine.interrupt_with(Arc::new(std::sync::atomic::AtomicBool::new(interrupted)));
        for id in &statements {
            engine.changed(*id);
        }
        engine.open(db);
        engine.superstep_on_workers(db, &recipe, slice);
        let evaluated_first = engine.stats.evaluations(DerivationKind::LocalStat);
        let queued_after_first = queued_reasons(&engine);
        let carried_after_first = carried_reasons(&engine);
        while !engine.worklist.is_empty() || !engine.carried.is_empty() {
            engine.superstep_on_workers(db, &recipe, slice);
        }
        assert!(engine.run(db, &recipe, Slice::Whole));
        RelayRun {
            evaluated_first,
            queued_after_first,
            carried_after_first,
            supersteps: engine.stats.supersteps,
            digest: relay_digest(&mut ws),
        }
    }

    /// The relay statements outside the source's file, queued as changed.
    fn relays_changed() -> Vec<(DerivationId, Reason)> {
        let (_, _, files, statements) = relay_workspace();
        let mut changed = statements
            .into_iter()
            .filter(|id| id.file_id != files[0])
            .map(|id| (id, Reason::Changed))
            .collect::<Vec<_>>();
        changed.sort();
        changed
    }

    /// Runs `f` with each superstep's tasks run one after another, in file
    /// order.
    fn with_one_thread<T>(f: impl FnOnce() -> T) -> T {
        let _threads = parallel::THREADS
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        parallel::set_analysis_threads(1);
        let _restore = OnDrop(|| parallel::set_analysis_threads(0));
        f()
    }

    #[test]
    fn a_worker_superstep_past_its_deadline_stops_after_its_first_group_and_settles_as_a_whole_one()
    {
        let (whole, stopped) = with_one_thread(|| {
            (
                relay_run(Slice::Whole, false),
                relay_run(Slice::Until(std::time::Instant::now()), false),
            )
        });

        assert_eq!(whole.evaluated_first, 7);
        assert_eq!(stopped.evaluated_first, 1);
        assert_eq!(stopped.queued_after_first, []);
        assert_eq!(stopped.carried_after_first, relays_changed());
        assert!(
            stopped.supersteps > whole.supersteps,
            "stopped {} whole {}",
            stopped.supersteps,
            whole.supersteps
        );
        assert_eq!(stopped.digest, whole.digest);
    }

    /// Settles the relays in slices that end at once, each detaching the
    /// worker superstep due, the next slice installing it, and work with no
    /// superstep due running a slice of one evaluation; the first detached
    /// superstep's tasks are left unrun unless `run_first`. Returns how many
    /// supersteps were detached, and the settled digest.
    fn relay_detached(run_first: bool) -> (usize, Vec<String>) {
        let (mut ws, recipe, _, statements) = relay_workspace();
        let db = ws.get_db_mut();
        let mut engine = Engine::new(derivation::EditMaps::default(), Schedule::Canonical);
        engine.interrupt_with(Arc::new(std::sync::atomic::AtomicBool::new(false)));
        engine.detach_supersteps();
        for id in &statements {
            engine.changed(*id);
        }
        engine.open(db);
        let mut detached = 0;
        while !engine.run(db, &recipe, Slice::Until(std::time::Instant::now())) {
            let Some(mut superstep) = engine.take_detached() else {
                if engine.run(db, &recipe, Slice::Evaluations(1)) {
                    break;
                }
                continue;
            };
            if run_first || detached > 0 {
                superstep.run(db, &recipe);
            }
            engine.restore_detached(superstep);
            detached += 1;
        }
        (detached, relay_digest(&mut ws))
    }

    #[test]
    fn detached_supersteps_settle_as_inline_ones_whether_their_tasks_ran_or_not() {
        let (whole, (ran, ran_digest), (skipped, skipped_digest)) = with_one_thread(|| {
            (
                relay_run(Slice::Whole, false),
                relay_detached(true),
                relay_detached(false),
            )
        });

        assert!(ran > 0, "no superstep was detached");
        assert_eq!(skipped, ran + 1);
        assert_eq!(ran_digest, whole.digest);
        assert_eq!(skipped_digest, whole.digest);
    }

    #[test]
    fn an_edit_waiting_stops_a_yielding_worker_superstep_but_not_a_whole_one() {
        let far = std::time::Instant::now() + std::time::Duration::from_secs(600);
        let (whole, interrupted_whole, interrupted) = with_one_thread(|| {
            (
                relay_run(Slice::Whole, false),
                relay_run(Slice::Whole, true),
                relay_run(Slice::Until(far), true),
            )
        });

        assert_eq!(interrupted_whole.evaluated_first, 7);
        assert_eq!(interrupted.evaluated_first, 1);
        assert_eq!(interrupted.carried_after_first, relays_changed());
        assert_eq!(interrupted_whole.digest, whole.digest);
        assert_eq!(interrupted.digest, whole.digest);
    }

    /// Settles the relays, moves the source's fact from outside so every
    /// reader is queued to check it, marks two of them changed, one of them
    /// grouped with a reader in its file, and runs the first superstep in
    /// `slice`. Returns what that left queued and carried, how many
    /// supersteps settling it took and the settled digest.
    fn relay_rerun(slice: Slice) -> RelayRerun {
        let (mut ws, recipe, files, statements) = relay_workspace();
        let db = ws.get_db_mut();
        let mut engine = Engine::new(derivation::EditMaps::default(), Schedule::Canonical);
        for id in &statements {
            engine.changed(*id);
        }
        engine.open(db);
        assert!(engine.run(db, &recipe, Slice::Whole));
        let settled = engine.stats.supersteps;
        let source = relay_owner(files[0], RELAY);
        bind_relay(db, source.clone(), LuaType::String);
        let moved = HashedKey::new(FactKey::type_cache(&source));
        db.reader_graph().forget_fingerprint(&moved);
        engine.readers_of(db, [&moved]);
        engine.changed(relay_statement(files[2], RELAY_PAIRED));
        engine.changed(relay_statement(files[3], RELAY));
        engine.open(db);
        engine.superstep_on_workers(db, &recipe, slice);
        let queued = queued_reasons(&engine);
        let carried = carried_reasons(&engine);
        let settling = files
            .iter()
            .filter(|file_id| engine.is_settling(**file_id))
            .copied()
            .collect();
        assert!(engine.run(db, &recipe, Slice::Whole));
        RelayRerun {
            queued,
            carried,
            settling,
            supersteps: engine.stats.supersteps - settled,
            digest: relay_digest(&mut ws),
        }
    }

    struct RelayRerun {
        queued: Vec<(DerivationId, Reason)>,
        carried: Vec<(DerivationId, Reason)>,
        settling: Vec<FileId>,
        supersteps: usize,
        digest: Vec<String>,
    }

    /// The groups the first superstep left unrun, with the entries each took.
    fn relay_unrun(files: &[FileId]) -> Vec<(DerivationId, Reason)> {
        let mut unrun = vec![
            (relay_statement(files[2], RELAY), Reason::Read),
            (relay_statement(files[2], RELAY_PAIRED), Reason::Changed),
            (relay_statement(files[3], RELAY), Reason::Changed),
            (relay_statement(files[4], RELAY), Reason::Read),
            (relay_statement(files[5], RELAY), Reason::Read),
        ];
        unrun.sort();
        unrun
    }

    #[test]
    fn a_stopped_worker_superstep_carries_its_unrun_groups_and_settles_as_a_whole_one() {
        let (whole, stopped) = with_one_thread(|| {
            (
                relay_rerun(Slice::Whole),
                relay_rerun(Slice::Until(std::time::Instant::now())),
            )
        });
        let (_, _, files, _) = relay_workspace();

        assert_eq!((whole.queued, whole.carried), (vec![], vec![]));
        assert_eq!(stopped.queued, []);
        assert_eq!(stopped.carried, relay_unrun(&files));
        assert_eq!(stopped.settling, files[2..].to_vec());
        assert!(
            stopped.supersteps > whole.supersteps,
            "stopped {} whole {}",
            stopped.supersteps,
            whole.supersteps
        );
        assert_eq!(stopped.digest, whole.digest);
    }

    /// Stops the relays' first superstep after its first group, then does
    /// `between` before settling them whole. Returns what was queued and how
    /// many files had groups carried after `between`, and the settled digest.
    fn relay_carried_then(
        between: impl FnOnce(&mut Engine, &[FileId]),
    ) -> (Vec<(DerivationId, Reason)>, usize, Vec<String>) {
        let (mut ws, recipe, files, statements) = relay_workspace();
        let db = ws.get_db_mut();
        let mut engine = Engine::new(derivation::EditMaps::default(), Schedule::Canonical);
        for id in &statements {
            engine.changed(*id);
        }
        engine.open(db);
        engine.superstep_on_workers(db, &recipe, Slice::Until(std::time::Instant::now()));
        assert_eq!(carried_reasons(&engine), relays_changed());
        between(&mut engine, &files);
        let queued = queued_reasons(&engine);
        let carried = engine.carried.len();
        assert!(engine.run(db, &recipe, Slice::Whole));
        assert!(engine.carried.is_empty());
        (queued, carried, relay_digest(&mut ws))
    }

    #[test]
    fn carried_groups_are_queued_again_when_the_focus_or_the_files_change_or_the_stage_goes_serial()
    {
        let (whole, prioritised, replaced, serial) = with_one_thread(|| {
            (
                relay_run(Slice::Whole, false).digest,
                relay_carried_then(|engine, files| engine.prioritise(&files[1..2])),
                relay_carried_then(|engine, files| {
                    engine.replacing(&DbIndex::new(), &files[5..]);
                }),
                relay_carried_then(|engine, _| engine.serial_stage = true),
            )
        });
        let (_, _, files, _) = relay_workspace();
        let changed_in = |keep: &dyn Fn(FileId) -> bool| {
            relays_changed()
                .into_iter()
                .filter(|(id, _)| keep(id.file_id))
                .collect::<Vec<_>>()
        };

        assert_eq!(
            (prioritised.0, prioritised.1),
            (changed_in(&|file_id| file_id == files[1]), 0)
        );
        assert_eq!(prioritised.2, whole);
        assert_eq!(
            (replaced.0, replaced.1),
            (changed_in(&|file_id| file_id != files[5]), 0)
        );
        assert_eq!((serial.0, serial.1), (vec![], 5));
        assert_eq!(serial.2, whole);
    }

    /// Statements that all bind one fact in the source's file, so those of
    /// different files run as one group; every one but the source's copies
    /// the source's value into a fact of its own.
    struct Spanning {
        source: FileId,
        value: Mutex<LuaType>,
    }

    impl Recipe for Spanning {
        fn evaluate(&self, db: &mut DbIndex, id: DerivationId) {
            let source = relay_owner(self.source, RELAY);
            if id.file_id == self.source {
                bind_relay(db, source, self.value.lock().unwrap().clone());
            } else {
                let seen = db
                    .get_type_index()
                    .get_type_cache(&source)
                    .map_or(LuaType::Unknown, |cache| cache.as_type().clone());
                let start = u32::from(id.syntax_id().get_range().start());
                bind_relay(db, relay_owner(id.file_id, start), seen);
            }
            bind_relay(db, relay_owner(self.source, RELAY_SHARED), LuaType::Nil);
        }

        fn splits(&self, _: DerivationKind) -> bool {
            false
        }

        fn compute(&self, _: &DbIndex, _: DerivationId) -> Box<dyn std::any::Any + Send> {
            unreachable!("a spanning statement does not split")
        }

        fn apply(&self, _: &mut DbIndex, _: DerivationId, _: Box<dyn std::any::Any + Send>) {
            unreachable!("a spanning statement does not split")
        }
    }

    /// What each reader file's copy settles to after the spanning statements
    /// are built and then changed, and how many groups across files ran in
    /// tasks.
    fn spanning_run(serial: bool) -> (Vec<Option<LuaType>>, usize) {
        let _serial = serial.then(serial_engine);
        let (mut ws, _, files, statements) = relay_workspace();
        let recipe = Spanning {
            source: files[0],
            value: Mutex::new(LuaType::IntegerConst(7)),
        };
        let db = ws.get_db_mut();
        let mut engine = Engine::new(derivation::EditMaps::default(), Schedule::Canonical);
        for value in [7, 8] {
            *recipe.value.lock().unwrap() = LuaType::IntegerConst(value);
            for id in &statements {
                engine.changed(*id);
            }
            engine.open(db);
            assert!(engine.run(db, &recipe, Slice::Whole));
        }
        let copies = files[1..]
            .iter()
            .map(|file_id| {
                db.get_type_index()
                    .get_type_cache(&relay_owner(*file_id, RELAY))
                    .map(|cache| cache.as_type().clone())
            })
            .collect();
        (copies, engine.stats.cross_file_groups)
    }

    #[test]
    fn a_group_spanning_files_runs_in_a_task_and_settles_as_the_serial_engine_does() {
        let serial = spanning_run(true);
        let workers = spanning_run(false);

        assert_eq!(serial.1, 0);
        assert!(workers.1 > 0, "no group across files ran in a task");
        assert_eq!(workers.0, serial.0);
        assert!(
            workers
                .0
                .iter()
                .all(|copy| *copy == Some(LuaType::IntegerConst(8))),
            "{:?}",
            workers.0
        );
    }

    /// Statements of three files that all bind one fact in the first file,
    /// so they run as one group: the first file's copies a fact both others
    /// bind `value` into.
    struct SpanningTrio {
        reader: FileId,
        value: Mutex<LuaType>,
    }

    impl Recipe for SpanningTrio {
        fn evaluate(&self, db: &mut DbIndex, id: DerivationId) {
            let written = relay_owner(self.reader, RELAY);
            if id.file_id == self.reader {
                let seen = db
                    .get_type_index()
                    .get_type_cache(&written)
                    .map_or(LuaType::Unknown, |cache| cache.as_type().clone());
                bind_relay(db, relay_owner(self.reader, RELAY_PAIRED), seen);
            } else {
                bind_relay(db, written, self.value.lock().unwrap().clone());
            }
            bind_relay(db, relay_owner(self.reader, RELAY_SHARED), LuaType::Nil);
        }

        fn splits(&self, _: DerivationKind) -> bool {
            false
        }

        fn compute(&self, _: &DbIndex, _: DerivationId) -> Box<dyn std::any::Any + Send> {
            unreachable!("a spanning trio does not split")
        }

        fn apply(&self, _: &mut DbIndex, _: DerivationId, _: Box<dyn std::any::Any + Send>) {
            unreachable!("a spanning trio does not split")
        }
    }

    /// What the reader's copy settles to after each of `values` is written,
    /// and how many groups across files ran in tasks.
    fn spanning_trio_run(serial: bool, values: &[LuaType]) -> (Vec<Option<LuaType>>, usize) {
        let _serial = serial.then(serial_engine);
        let (mut ws, _, files, _) = relay_workspace();
        let recipe = SpanningTrio {
            reader: files[0],
            value: Mutex::new(values[0].clone()),
        };
        let statements = files[..3]
            .iter()
            .map(|file_id| relay_statement(*file_id, RELAY))
            .collect::<Vec<_>>();
        let db = ws.get_db_mut();
        let mut engine = Engine::new(derivation::EditMaps::default(), Schedule::Canonical);
        let mut copies = Vec::new();
        for (round, value) in values.iter().enumerate() {
            *recipe.value.lock().unwrap() = value.clone();
            let changed = if round == 0 {
                &statements[..]
            } else {
                &statements[1..]
            };
            for id in changed {
                engine.changed(*id);
            }
            engine.open(db);
            assert!(engine.run(db, &recipe, Slice::Whole));
            copies.push(
                db.get_type_index()
                    .get_type_cache(&relay_owner(files[0], RELAY_PAIRED))
                    .map(|cache| cache.as_type().clone()),
            );
        }
        (copies, engine.stats.cross_file_groups)
    }

    #[test]
    fn a_group_in_a_task_reads_a_fact_two_later_members_write_as_they_leave_it() {
        let values = [LuaType::Integer, LuaType::String];
        let expected = values.iter().cloned().map(Some).collect::<Vec<_>>();

        let serial = spanning_trio_run(true, &values);
        let workers = spanning_trio_run(false, &values);

        assert!(workers.1 > 0, "no group across files ran in a task");
        assert_eq!((serial.0, workers.0), (expected.clone(), expected));
    }

    /// Twelve runners, each passing its callers a table, and a caller of
    /// each.
    fn runner_files(ready: &str) -> Vec<(String, String)> {
        let runners = (0..12).map(|index| {
            (
                format!("lua/autorun/sh_runner_{index}.lua"),
                format!(
                    "local v = {ready}\nfunction RunWith{index}(cb)\n    cb({{ ready = v }})\nend\n"
                ),
            )
        });
        let callers = (0..12).map(|index| {
            (
                format!("lua/autorun/sh_caller_{index}.lua"),
                format!("RunWith{index}(function(state)\n    local seen = state.ready\nend)\n"),
            )
        });
        runners.chain(callers).collect()
    }

    /// How many queries the root list computed on workers when every runner
    /// changed what it passes, and the records everything settled to, with
    /// `threads` analysis threads.
    fn runners_edited(threads: usize) -> (usize, Vec<String>) {
        let _threads = parallel::THREADS
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        parallel::set_analysis_threads(threads);
        let _restore = OnDrop(|| parallel::set_analysis_threads(0));
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = crate::Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        for ready in ["true", "7"] {
            let files = runner_files(ready);
            ws.def_files(
                files
                    .iter()
                    .map(|(path, text)| (path.as_str(), text.as_str()))
                    .collect(),
            );
        }
        let on_workers = ws.analysis.compilation.last_stats().queries_on_workers;
        (on_workers, recorded_digest(&mut ws))
    }

    #[test]
    fn queries_a_superstep_leaves_to_the_root_list_compute_on_workers_and_settle_as_serially() {
        let serial = runners_edited(1);
        let workers = runners_edited(4);

        assert_eq!(serial.0, 0);
        assert!(workers.0 > 0, "no query was computed on a worker");
        assert!(
            serial.1 == workers.1,
            "serial and worker records differ: {:?}",
            serial
                .1
                .iter()
                .filter(|line| !workers.1.contains(line))
                .take(10)
                .collect::<Vec<_>>()
        );
    }

    const INPUT: u32 = 500;

    /// Statements, each at its start with the positions it reads: each binds
    /// at its start the union of what is bound where it reads, so a loop of
    /// them keeps every value it ever saw until it is cleared. At the
    /// positions in `exports`, a module export does the same: a kind no loop
    /// closes through. Each hundred positions lie in a file of their own.
    struct Unions {
        reads: Vec<(u32, Vec<u32>)>,
        exports: Vec<u32>,
    }

    impl Unions {
        fn derivation(&self, start: u32) -> DerivationId {
            let (kind, syntax) = if self.exports.contains(&start) {
                (DerivationKind::ChunkReturn, LuaSyntaxKind::Chunk)
            } else {
                (DerivationKind::LocalStat, LuaSyntaxKind::LocalStat)
            };
            DerivationId::new(
                kind,
                FileId::new(FILE + start / 100),
                LuaSyntaxId::new(
                    syntax.into(),
                    TextRange::at(TextSize::new(start), TextSize::new(1)),
                ),
            )
        }

        /// What each of the derivations binds, in order.
        fn bound(&self, db: &DbIndex) -> Vec<Option<LuaType>> {
            self.reads
                .iter()
                .map(|(start, _)| {
                    db.get_type_index()
                        .get_type_cache(&owner(*start))
                        .map(|cache| cache.as_type().clone())
                })
                .collect()
        }

        /// A workspace the derivations settled in from nothing, `INPUT`
        /// holding `value`.
        fn settled_from(&self, value: &str) -> VirtualWorkspace {
            let mut ws = VirtualWorkspace::new();
            let db = ws.get_db_mut();
            bind(db, INPUT, text(value));
            let mut engine = Engine::new(derivation::EditMaps::default(), Schedule::Canonical);
            for (start, _) in &self.reads {
                engine.changed(self.derivation(*start));
            }
            engine.open(db);
            assert!(engine.run(db, self, Slice::Whole));
            ws
        }
    }

    /// Turns `INPUT` to `value` under the derivations that read it, and has
    /// `engine` check them.
    fn move_input(db: &mut DbIndex, engine: &mut Engine, value: &str) {
        bind(db, INPUT, text(value));
        let input = HashedKey::new(FactKey::type_cache(&owner(INPUT)));
        db.reader_graph().forget_fingerprint(&input);
        engine.readers_of(db, [&input]);
    }

    impl Recipe for Unions {
        fn evaluate(&self, db: &mut DbIndex, id: DerivationId) {
            let start = u32::from(id.syntax_id().get_range().start());
            let (_, reads) = self
                .reads
                .iter()
                .find(|(at, _)| *at == start)
                .expect("a statement of the recipe");
            let mut value = None::<LuaType>;
            for position in reads {
                let Some(read) = db
                    .get_type_index()
                    .get_type_cache(&owner(*position))
                    .map(|cache| cache.as_type().clone())
                else {
                    continue;
                };
                value = Some(match value {
                    Some(value) => TypeOps::Union.apply(db, &value, &read),
                    None => read,
                });
            }
            if let Some(value) = value {
                bind(db, start, value);
            }
        }

        fn splits(&self, _: DerivationKind) -> bool {
            false
        }

        fn compute(&self, _: &DbIndex, _: DerivationId) -> Box<dyn std::any::Any + Send> {
            unreachable!("unions do not split")
        }

        fn apply(&self, _: &mut DbIndex, _: DerivationId, _: Box<dyn std::any::Any + Send>) {
            unreachable!("unions do not split")
        }
    }

    /// What `recipe`'s derivations bind, in order, once `INPUT` turns from
    /// "old" to "new" under them in a run that takes files in `schedule`'s
    /// order, on the serial engine if `serial`, with the stats of that run;
    /// and what they bind in a cold build from "new".
    fn unions_after_edit(
        recipe: &Unions,
        schedule: Schedule,
        serial: bool,
    ) -> (Vec<Option<LuaType>>, EngineStats, Vec<Option<LuaType>>) {
        let _serial = serial.then(serial_engine);
        let mut warm = recipe.settled_from("old");
        let db = warm.get_db_mut();
        let mut engine = Engine::new(derivation::EditMaps::default(), schedule);
        move_input(db, &mut engine, "new");
        engine.open(db);
        assert!(engine.run(db, recipe, Slice::Whole));
        let warm_bound = recipe.bound(db);
        let mut cold = recipe.settled_from("new");
        let cold_bound = recipe.bound(cold.get_db_mut());
        (warm_bound, engine.stats().clone(), cold_bound)
    }

    #[test]
    fn independent_loops_an_edit_moves_clear_in_one_wave_and_settle_as_a_cold_build() {
        let recipe = Unions {
            reads: vec![
                (10, vec![INPUT, 20]),
                (20, vec![10]),
                (30, vec![INPUT, 40]),
                (40, vec![30]),
            ],
            exports: Vec::new(),
        };

        let (warm, stats, cold) = unions_after_edit(&recipe, Schedule::Canonical, true);

        assert_eq!(warm, cold);
        assert_eq!((stats.loops_cleared, stats.loop_waves), (2, 1));
    }

    #[test]
    fn a_loop_downstream_of_a_cleared_one_clears_before_its_waiting_members_run() {
        let recipe = Unions {
            reads: vec![
                (10, vec![INPUT, 20]),
                (20, vec![10]),
                (30, vec![10, 40]),
                (40, vec![30]),
            ],
            exports: Vec::new(),
        };

        let (warm, stats, cold) = unions_after_edit(&recipe, Schedule::Canonical, true);

        assert_eq!(warm, cold);
        assert_eq!(
            (
                stats.loops_cleared,
                stats.loop_waves,
                stats.loops_cleared_parked
            ),
            (2, 2, 1)
        );
    }

    #[test]
    fn a_loop_with_waiting_work_upstream_of_it_waits_for_that_work_to_settle() {
        let recipe = Unions {
            reads: vec![
                (10, vec![INPUT, 20]),
                (20, vec![10]),
                (30, vec![10, 50, 40]),
                (40, vec![30]),
                (50, vec![10]),
            ],
            exports: Vec::new(),
        };

        let (warm, stats, cold) = unions_after_edit(&recipe, Schedule::Canonical, true);

        assert_eq!(warm, cold);
        assert_eq!(
            (
                stats.loops_cleared,
                stats.loop_waves,
                stats.loops_cleared_parked
            ),
            (2, 2, 0)
        );
    }

    #[test]
    fn a_loop_downstream_of_another_only_through_a_pass_loops_leave_out_waits_for_it() {
        let recipe = Unions {
            reads: vec![
                (10, vec![INPUT, 20]),
                (20, vec![10]),
                (25, vec![10]),
                (30, vec![25, 40]),
                (40, vec![30]),
            ],
            exports: vec![25],
        };

        for schedule in [
            Schedule::Canonical,
            Schedule::Reversed,
            Schedule::Shuffled(7),
            Schedule::Deferred,
        ] {
            let (warm, stats, cold) = unions_after_edit(&recipe, schedule, true);

            assert_eq!(warm, cold, "{schedule:?}");
            // Cleared with the loop upstream of it, then again once that loop settled.
            assert_eq!(
                (
                    stats.loops_cleared,
                    stats.loop_waves,
                    stats.loops_cleared_parked
                ),
                (3, 2, 0),
                "{schedule:?}"
            );
        }
    }

    #[test]
    fn a_chain_of_loops_joined_through_passes_settles_as_a_cold_build_in_any_order() {
        let recipe = Unions {
            reads: vec![
                (110, vec![INPUT, 120]),
                (120, vec![110]),
                (125, vec![110]),
                (210, vec![125, 220]),
                (220, vec![210]),
                (225, vec![210]),
                (310, vec![225, 320]),
                (320, vec![310]),
            ],
            exports: vec![125, 225],
        };

        for serial in [true, false] {
            for schedule in [
                Schedule::Canonical,
                Schedule::Reversed,
                Schedule::Shuffled(7),
                Schedule::Deferred,
            ] {
                let (warm, stats, cold) = unions_after_edit(&recipe, schedule, serial);

                assert_eq!(warm, cold, "{schedule:?} serial={serial}");
                assert_eq!(stats.loop_waves, 3, "{schedule:?} serial={serial}");
            }
        }
    }

    /// Settles `recipe` after its input moves from "old" to "new" in slices
    /// that leave loop searches to run outside them, each of the first
    /// `stopped` stopped by an edit on its way. Returns what it binds, its
    /// stats and how many searches ran.
    fn unions_searched_outside(
        recipe: &Unions,
        stopped: usize,
    ) -> (Vec<Option<LuaType>>, EngineStats, usize) {
        let mut warm = recipe.settled_from("old");
        let db = warm.get_db_mut();
        let mut engine = Engine::new(derivation::EditMaps::default(), Schedule::Canonical);
        let interrupt = Arc::new(std::sync::atomic::AtomicBool::new(false));
        engine.interrupt_with(interrupt.clone());
        engine.detach_supersteps();
        move_input(db, &mut engine, "new");
        engine.open(db);
        let far = std::time::Instant::now() + std::time::Duration::from_secs(600);
        let mut searches = 0;
        while !engine.run(db, recipe, Slice::Until(far)) {
            let Some(mut detached) = engine.take_detached() else {
                continue;
            };
            if matches!(detached, Detached::LoopSearch(_)) {
                interrupt.store(searches < stopped, std::sync::atomic::Ordering::Release);
                searches += 1;
            }
            detached.run(db, recipe);
            interrupt.store(false, std::sync::atomic::Ordering::Release);
            engine.restore_detached(detached);
        }
        (recipe.bound(db), engine.stats().clone(), searches)
    }

    #[test]
    fn a_loop_search_run_outside_the_run_or_stopped_partway_clears_what_an_inline_one_does() {
        let recipe = Unions {
            reads: vec![
                (110, vec![INPUT, 120]),
                (120, vec![110]),
                (125, vec![110]),
                (210, vec![125, 220]),
                (220, vec![210]),
            ],
            exports: vec![125],
        };
        let (inline, inline_stats, cold) = unions_after_edit(&recipe, Schedule::Canonical, false);

        let (whole, whole_stats, searches) = unions_searched_outside(&recipe, 0);
        let (stopped, stopped_stats, searches_with_stopped) = unions_searched_outside(&recipe, 2);

        assert_eq!(inline, cold);
        assert_eq!((&whole, &stopped), (&cold, &cold));
        let cleared = |stats: &EngineStats| (stats.loops_cleared, stats.loop_waves);
        assert_eq!(cleared(&whole_stats), cleared(&inline_stats));
        assert_eq!(cleared(&stopped_stats), cleared(&inline_stats));
        assert!(searches > 0, "no search was left to run outside the run");
        assert_eq!(searches_with_stopped, searches + 2);
    }

    #[test]
    fn a_loop_clears_once_no_source_layer_is_left_to_rebuild() {
        let _serial = serial_engine();
        let recipe = Unions {
            reads: vec![(10, vec![INPUT, 20]), (20, vec![10])],
            exports: Vec::new(),
        };
        let mut warm = recipe.settled_from("old");
        let db = warm.get_db_mut();
        let mut engine = Engine::new(derivation::EditMaps::default(), Schedule::Canonical);
        move_input(db, &mut engine, "mid");
        engine.source_stale(FileId::new(FILE));
        engine.open(db);
        assert!(engine.run(db, &recipe, Slice::Whole));
        let cleared_while_pending = engine.stats().loops_cleared;

        // The rebuilt source layer moves what the loop reads once more.
        assert_eq!(
            engine.take_stale_sources(),
            BTreeSet::from([FileId::new(FILE)])
        );
        move_input(db, &mut engine, "new");
        engine.open(db);
        assert!(engine.run(db, &recipe, Slice::Whole));

        assert_eq!(
            (cleared_while_pending, engine.stats().loops_cleared),
            (0, 1)
        );
        assert_eq!(
            recipe.bound(db),
            recipe.bound(recipe.settled_from("new").get_db_mut())
        );
    }

    /// Statements, each at its start with the position it writes and the
    /// positions it reads: each binds there the union of what it reads and
    /// what the group it runs in wrote there before it, as statements assigning
    /// one local add to its type. An unknown adds nothing to a known value.
    struct Supplies {
        writes: Vec<(u32, u32, Vec<u32>)>,
    }

    impl Supplies {
        fn bound(&self, db: &DbIndex) -> Vec<Option<LuaType>> {
            self.writes
                .iter()
                .map(|(_, written, _)| {
                    db.get_type_index()
                        .get_type_cache(&owner(*written))
                        .map(|cache| cache.as_type().clone())
                })
                .collect()
        }

        /// A workspace the statements settled in from nothing, `INPUT`
        /// holding `value`.
        fn settled_from(&self, value: LuaType) -> VirtualWorkspace {
            let mut ws = VirtualWorkspace::new();
            let db = ws.get_db_mut();
            bind(db, INPUT, value);
            let mut engine = Engine::new(derivation::EditMaps::default(), Schedule::Canonical);
            for (start, _, _) in &self.writes {
                engine.changed(statement(*start));
            }
            engine.open(db);
            assert!(engine.run(db, self, Slice::Whole));
            ws
        }
    }

    impl Recipe for Supplies {
        fn evaluate(&self, db: &mut DbIndex, id: DerivationId) {
            let start = u32::from(id.syntax_id().get_range().start());
            let (_, written, reads) = self
                .writes
                .iter()
                .find(|(at, _, _)| *at == start)
                .expect("a statement of the recipe");
            // What is there is merged into, not read, as a declaration's
            // writes merge into its type.
            let mut value = derivation::untracked(|| {
                db.get_type_index()
                    .get_type_cache(&owner(*written))
                    .map(|cache| cache.as_type().clone())
            });
            for position in reads {
                let Some(read) = db
                    .get_type_index()
                    .get_type_cache(&owner(*position))
                    .map(|cache| cache.as_type().clone())
                else {
                    continue;
                };
                value = Some(match value {
                    None => read,
                    Some(value) if read.is_unknown() => value,
                    Some(value) if value.is_unknown() => read,
                    Some(value) => TypeOps::Union.apply(db, &value, &read),
                });
            }
            if let Some(value) = value {
                bind(db, *written, value);
            }
        }

        fn splits(&self, _: DerivationKind) -> bool {
            false
        }

        fn compute(&self, _: &DbIndex, _: DerivationId) -> Box<dyn std::any::Any + Send> {
            unreachable!("supplies do not split")
        }

        fn apply(&self, _: &mut DbIndex, _: DerivationId, _: Box<dyn std::any::Any + Send>) {
            unreachable!("supplies do not split")
        }
    }

    #[test]
    fn a_loop_whose_only_outside_supply_goes_unknown_settles_as_a_cold_build() {
        // `local x = INPUT`, then `y = x`, `z = y` and `x = x + z`: the loop
        // through `x` keeps what `INPUT` gave it unless it is cleared, and
        // only the first statement, outside it, reads `INPUT`.
        let recipe = Supplies {
            writes: vec![
                (10, 10, vec![INPUT]),
                (20, 20, vec![10]),
                (30, 30, vec![20]),
                (40, 10, vec![10, 30]),
            ],
        };

        for serial in [true, false] {
            for schedule in [
                Schedule::Canonical,
                Schedule::Reversed,
                Schedule::Shuffled(7),
                Schedule::Deferred,
            ] {
                let _serial = serial.then(serial_engine);
                let mut warm = recipe.settled_from(text("old"));
                let db = warm.get_db_mut();
                let mut engine = Engine::new(derivation::EditMaps::default(), schedule);
                bind(db, INPUT, LuaType::Unknown);
                let input = HashedKey::new(FactKey::type_cache(&owner(INPUT)));
                db.reader_graph().forget_fingerprint(&input);
                engine.readers_of(db, [&input]);
                engine.open(db);
                assert!(engine.run(db, &recipe, Slice::Whole));

                assert_eq!(
                    recipe.bound(db),
                    recipe.bound(recipe.settled_from(LuaType::Unknown).get_db_mut()),
                    "{schedule:?} serial={serial}"
                );
            }
        }
    }

    /// A reader in an early file that reads what 20 later files write, split
    /// across small bounded supersteps, must wait for the next round instead
    /// of re-entering every remaining superstep of round 0 — both in whole and
    /// sliced runs, and when the reader's file is already serial.
    #[test]
    fn bounded_supersteps_defer_invalidated_early_readers_to_next_round() {
        struct FanIn {
            reader_file: FileId,
            writer_files: Vec<FileId>,
        }

        impl Recipe for FanIn {
            fn evaluate(&self, db: &mut DbIndex, id: DerivationId) {
                if id.file_id == self.reader_file {
                    let mut combined = LuaType::Never;
                    for &writer in &self.writer_files {
                        if let Some(ty) = db
                            .get_type_index()
                            .get_type_cache(&owner_in(writer, 0))
                            .map(|cache| cache.as_type().clone())
                        {
                            combined = TypeOps::Union.apply(db, &combined, &ty);
                        }
                    }
                    bind_in(db, self.reader_file, 0, combined);
                } else {
                    let idx = self
                        .writer_files
                        .iter()
                        .position(|&file| file == id.file_id)
                        .expect("writer file");
                    bind_in(db, id.file_id, 0, text(&format!("w{idx}")));
                }
            }

            fn splits(&self, _: DerivationKind) -> bool {
                false
            }

            fn compute(&self, _: &DbIndex, _: DerivationId) -> Box<dyn std::any::Any + Send> {
                unreachable!("fan-in does not split")
            }

            fn apply(&self, _: &mut DbIndex, _: DerivationId, _: Box<dyn std::any::Any + Send>) {
                unreachable!("fan-in does not split")
            }
        }

        fn owner_in(file_id: FileId, pos: u32) -> LuaTypeOwner {
            LuaTypeOwner::Decl(LuaDeclId::new(file_id, TextSize::new(pos)))
        }

        fn bind_in(db: &mut DbIndex, file_id: FileId, pos: u32, typ: LuaType) {
            db.get_type_index_mut()
                .force_bind_type(owner_in(file_id, pos), LuaTypeCache::InferType(typ));
        }

        let _limit = {
            TEST_SUPERSTEP_ENTRIES.with(|limit| limit.set(Some(1)));
            OnDrop(|| TEST_SUPERSTEP_ENTRIES.with(|limit| limit.set(None)))
        };

        let run_case = |schedule: Schedule, sliced: bool, reader_serial: bool| {
            let mut ws = VirtualWorkspace::new();
            let mut files = Vec::new();
            for i in 0..22 {
                files.push(ws.def_file(&format!("lua/autorun/f_{i:02}.lua"), "local x = 1\n"));
            }
            let (reader_file, writer_files) = match schedule {
                Schedule::Reversed => (files[21], files[..21].to_vec()),
                _ => (files[0], files[1..].to_vec()),
            };
            let recipe = FanIn {
                reader_file,
                writer_files: writer_files.clone(),
            };
            let db = ws.get_db_mut();
            let mut engine = Engine::new(derivation::EditMaps::default(), schedule);
            if reader_serial {
                engine.serial_files.insert(reader_file);
            }
            for &file_id in &files {
                engine.changed(statement_in(file_id, 0));
            }
            engine.open(db);
            if sliced {
                while !engine.run(db, &recipe, Slice::Evaluations(1)) {}
            } else {
                assert!(engine.run(db, &recipe, Slice::Whole));
            }
            let settled = db
                .get_type_index()
                .get_type_cache(&owner_in(reader_file, 0))
                .map(|cache| cache.as_type().clone());
            (engine.stats.most_runs(), settled)
        };

        for schedule in [Schedule::Canonical, Schedule::Reversed] {
            let (whole_runs, whole_ty) = run_case(schedule, false, false);
            let (sliced_runs, sliced_ty) = run_case(schedule, true, false);
            let (serial_runs, serial_ty) = run_case(schedule, false, true);
            assert!(whole_runs <= 2, "{schedule:?} whole runs={whole_runs}");
            assert!(sliced_runs <= 3, "{schedule:?} sliced runs={sliced_runs}");
            assert!(serial_runs <= 2, "{schedule:?} serial runs={serial_runs}");
            assert_eq!(sliced_ty, whole_ty, "{schedule:?} sliced vs whole");
            assert_eq!(serial_ty, whole_ty, "{schedule:?} serial vs whole");
        }
    }

    #[test]
    fn co_producers_run_in_one_task_settle_on_what_all_of_them_write() {
        struct SameFileCoProducers {
            file_a: FileId,
            file_b: FileId,
            second_widens: bool,
        }

        fn owner_in(file_id: FileId, pos: u32) -> LuaTypeOwner {
            LuaTypeOwner::Decl(LuaDeclId::new(file_id, TextSize::new(pos)))
        }

        impl Recipe for SameFileCoProducers {
            fn evaluate(&self, db: &mut DbIndex, id: DerivationId) {
                if id.file_id == self.file_b {
                    db.get_type_index_mut().force_bind_type(
                        owner_in(self.file_b, 0),
                        LuaTypeCache::InferType(LuaType::Number),
                    );
                    return;
                }
                let target = owner_in(self.file_a, 0);
                let existing = db
                    .get_type_index()
                    .get_type_cache(&target)
                    .map(|cache| cache.as_type().clone());
                let incoming = if id.kind == DerivationKind::AssignStat && self.second_widens {
                    LuaType::String
                } else {
                    LuaType::Number
                };
                let next = match existing {
                    Some(prev) => TypeOps::Union.apply(db, &prev, &incoming),
                    None => incoming,
                };
                db.get_type_index_mut()
                    .force_bind_type(target, LuaTypeCache::InferType(next));
            }

            fn splits(&self, _: DerivationKind) -> bool {
                false
            }

            fn compute(&self, _: &DbIndex, _: DerivationId) -> Box<dyn std::any::Any + Send> {
                unreachable!()
            }

            fn apply(&self, _: &mut DbIndex, _: DerivationId, _: Box<dyn std::any::Any + Send>) {
                unreachable!()
            }
        }

        let run_case = |second_widens: bool, schedule: Schedule| {
            let mut ws = VirtualWorkspace::new();
            let file_a = ws.def_file("lua/autorun/a.lua", "local x = 1\nx = 2\n");
            let file_b = ws.def_file("lua/autorun/b.lua", "local y = 1\n");
            let recipe = SameFileCoProducers {
                file_a,
                file_b,
                second_widens,
            };
            let db = ws.get_db_mut();
            let mut engine = Engine::new(derivation::EditMaps::default(), schedule);
            let local_stat = statement_in(file_a, 0);
            let assign_stat = DerivationId::new(
                DerivationKind::AssignStat,
                file_a,
                LuaSyntaxId::new(
                    LuaSyntaxKind::AssignStat.into(),
                    TextRange::new(TextSize::new(12), TextSize::new(17)),
                ),
            );
            engine.changed(local_stat);
            engine.changed(assign_stat);
            engine.changed(statement_in(file_b, 0));
            engine.open(db);
            assert!(engine.run(db, &recipe, Slice::Whole));
            db.get_type_index()
                .get_type_cache(&owner_in(file_a, 0))
                .map(|cache| cache.as_type().clone())
        };

        for schedule in [Schedule::Canonical, Schedule::Reversed] {
            assert_eq!(
                run_case(false, schedule),
                Some(LuaType::Number),
                "{schedule:?}"
            );
            assert_eq!(
                run_case(true, schedule),
                Some(LuaType::from_vec(vec![LuaType::Number, LuaType::String])),
                "{schedule:?} widening"
            );
        }
    }

    #[test]
    fn settle_file_task_settles_same_file_back_edges_in_one_superstep() {
        struct SameFileBackEdge {
            file_a: FileId,
            file_b: FileId,
        }

        fn owner_in(file_id: FileId, pos: u32) -> LuaTypeOwner {
            LuaTypeOwner::Decl(LuaDeclId::new(file_id, TextSize::new(pos)))
        }

        impl Recipe for SameFileBackEdge {
            fn evaluate(&self, db: &mut DbIndex, id: DerivationId) {
                if id.file_id == self.file_b {
                    db.get_type_index_mut().force_bind_type(
                        owner_in(self.file_b, 0),
                        LuaTypeCache::InferType(LuaType::Number),
                    );
                    return;
                }
                if id.syntax_id().get_range().start() == TextSize::new(0) {
                    let value = db
                        .get_type_index()
                        .get_type_cache(&owner_in(self.file_a, 10))
                        .map(|cache| cache.as_type().clone())
                        .unwrap_or(LuaType::Unknown);
                    db.get_type_index_mut()
                        .force_bind_type(owner_in(self.file_a, 0), LuaTypeCache::InferType(value));
                } else {
                    db.get_type_index_mut().force_bind_type(
                        owner_in(self.file_a, 10),
                        LuaTypeCache::InferType(text("settled")),
                    );
                }
            }

            fn splits(&self, _: DerivationKind) -> bool {
                false
            }

            fn compute(&self, _: &DbIndex, _: DerivationId) -> Box<dyn std::any::Any + Send> {
                unreachable!()
            }

            fn apply(&self, _: &mut DbIndex, _: DerivationId, _: Box<dyn std::any::Any + Send>) {
                unreachable!()
            }
        }

        let run_case = |schedule: Schedule| {
            let mut ws = VirtualWorkspace::new();
            let file_a = ws.def_file("lua/autorun/a.lua", "local x = 1\nlocal y = 2\n");
            let file_b = ws.def_file("lua/autorun/b.lua", "local z = 1\n");
            let recipe = SameFileBackEdge { file_a, file_b };
            let db = ws.get_db_mut();
            let mut engine = Engine::new(derivation::EditMaps::default(), schedule);
            engine.changed(statement_in(file_a, 0));
            engine.changed(statement_in(file_a, 10));
            engine.changed(statement_in(file_b, 0));
            engine.open(db);
            assert!(engine.run(db, &recipe, Slice::Whole));
            let settled = db
                .get_type_index()
                .get_type_cache(&owner_in(file_a, 0))
                .map(|cache| cache.as_type().clone());
            (engine.stats.supersteps, engine.stats.rounds, settled)
        };

        for schedule in [Schedule::Canonical, Schedule::Reversed] {
            let (steps, rounds, settled) = run_case(schedule);
            assert_eq!(settled, Some(text("settled")), "{schedule:?}");
            assert_eq!(steps, 1, "{schedule:?} should settle in one superstep");
            assert_eq!(rounds, 0, "{schedule:?} should need zero extra rounds");
        }
    }

    #[test]
    fn settle_file_task_requeues_chain_beyond_intra_task_passes_at_barrier() {
        struct LongChain {
            file_a: FileId,
            file_b: FileId,
            hops: u32,
        }

        fn owner_in(file_id: FileId, pos: u32) -> LuaTypeOwner {
            LuaTypeOwner::Decl(LuaDeclId::new(file_id, TextSize::new(pos)))
        }

        impl Recipe for LongChain {
            fn evaluate(&self, db: &mut DbIndex, id: DerivationId) {
                if id.file_id == self.file_b {
                    db.get_type_index_mut().force_bind_type(
                        owner_in(self.file_b, 0),
                        LuaTypeCache::InferType(LuaType::Number),
                    );
                    return;
                }
                let pos = u32::from(id.syntax_id().get_range().start());
                let step = pos / 10;
                if step == self.hops {
                    db.get_type_index_mut().force_bind_type(
                        owner_in(self.file_a, pos),
                        LuaTypeCache::InferType(text("settled")),
                    );
                } else {
                    let value = db
                        .get_type_index()
                        .get_type_cache(&owner_in(self.file_a, (step + 1) * 10))
                        .map(|cache| cache.as_type().clone())
                        .unwrap_or(LuaType::Unknown);
                    db.get_type_index_mut().force_bind_type(
                        owner_in(self.file_a, pos),
                        LuaTypeCache::InferType(value),
                    );
                }
            }

            fn splits(&self, _: DerivationKind) -> bool {
                false
            }

            fn compute(&self, _: &DbIndex, _: DerivationId) -> Box<dyn std::any::Any + Send> {
                unreachable!()
            }

            fn apply(&self, _: &mut DbIndex, _: DerivationId, _: Box<dyn std::any::Any + Send>) {
                unreachable!()
            }
        }

        let hops = (INTRA_TASK_MAX_PASSES + 2) as u32;
        let run_case = |schedule: Schedule| {
            let mut ws = VirtualWorkspace::new();
            let file_a = ws.def_file("lua/autorun/a.lua", "local a = 1\n");
            let file_b = ws.def_file("lua/autorun/b.lua", "local b = 1\n");
            let recipe = LongChain {
                file_a,
                file_b,
                hops,
            };
            let db = ws.get_db_mut();
            let mut engine = Engine::new(derivation::EditMaps::default(), schedule);
            for step in 0..=hops {
                engine.changed(statement_in(file_a, step * 10));
            }
            engine.changed(statement_in(file_b, 0));
            engine.open(db);
            assert!(engine.run(db, &recipe, Slice::Whole));
            let settled = db
                .get_type_index()
                .get_type_cache(&owner_in(file_a, 0))
                .map(|cache| cache.as_type().clone());
            (engine.stats.supersteps, engine.stats.rounds, settled)
        };

        for schedule in [Schedule::Canonical, Schedule::Reversed] {
            let (_, rounds, settled) = run_case(schedule);
            assert_eq!(settled, Some(text("settled")), "{schedule:?}");
            assert!(
                rounds > 0,
                "{schedule:?} chain longer than INTRA_TASK_MAX_PASSES should finish via barrier"
            );
        }
    }

    #[test]
    fn a_loop_that_settled_on_a_floor_within_its_task_is_cleared_once_the_fact_lands() {
        struct LateFact {
            file: FileId,
        }

        fn owner_in(file_id: FileId, pos: u32) -> LuaTypeOwner {
            LuaTypeOwner::Decl(LuaDeclId::new(file_id, TextSize::new(pos)))
        }

        impl Recipe for LateFact {
            fn evaluate(&self, db: &mut DbIndex, id: DerivationId) {
                let closed = db.stage_rule_holds(StageRule::FloorUnsettled);
                let held = |db: &DbIndex, pos: u32| {
                    db.get_type_index()
                        .get_type_cache(&owner_in(self.file, pos))
                        .map(|cache| cache.as_type().clone())
                        .filter(|typ| !typ.is_unknown())
                };
                let at = u32::from(id.syntax_id().get_range().start());
                let value = match at {
                    _ if id.file_id != self.file => LuaType::Number,
                    0 if closed => {
                        let late = held(db, 20).unwrap_or_else(|| text("floor"));
                        match held(db, 10) {
                            Some(looped) if looped != late => LuaType::from_vec(vec![late, looped]),
                            _ => late,
                        }
                    }
                    0 => held(db, 10).unwrap_or(LuaType::Unknown),
                    10 => held(db, 0).unwrap_or(LuaType::Unknown),
                    _ if closed => text("late"),
                    _ => return,
                };
                db.get_type_index_mut()
                    .force_bind_type(owner_in(id.file_id, at), LuaTypeCache::InferType(value));
            }

            fn splits(&self, _: DerivationKind) -> bool {
                false
            }

            fn compute(&self, _: &DbIndex, _: DerivationId) -> Box<dyn std::any::Any + Send> {
                unreachable!()
            }

            fn apply(&self, _: &mut DbIndex, _: DerivationId, _: Box<dyn std::any::Any + Send>) {
                unreachable!()
            }
        }

        for schedule in [Schedule::Canonical, Schedule::Reversed] {
            let mut ws = VirtualWorkspace::new();
            let file = ws.def_file("lua/autorun/a.lua", "local a = 1\n");
            let other = ws.def_file("lua/autorun/b.lua", "local b = 1\n");
            let db = ws.get_db_mut();
            let mut engine = Engine::new(derivation::EditMaps::default(), schedule);
            for start in [0, 10, 20] {
                engine.changed(statement_in(file, start));
            }
            engine.changed(statement_in(other, 0));
            engine.open(db);
            assert!(engine.run(db, &LateFact { file }, Slice::Whole));
            let settled = db
                .get_type_index()
                .get_type_cache(&owner_in(file, 0))
                .map(|cache| cache.as_type().clone());
            assert_eq!(settled, Some(text("late")), "{schedule:?}");
        }
    }

    #[test]
    fn a_loop_keeps_nothing_of_a_value_an_outside_fact_held_on_the_way() {
        /// The first two statements of `file` read each other, and the first a
        /// fact `outside` writes, which holds another value once the local
        /// fallbacks of `outside` guessed one.
        struct ReplacedFact {
            file: FileId,
            outside: FileId,
        }

        fn owner_in(file_id: FileId, pos: u32) -> LuaTypeOwner {
            LuaTypeOwner::Decl(LuaDeclId::new(file_id, TextSize::new(pos)))
        }

        impl Recipe for ReplacedFact {
            fn evaluate(&self, db: &mut DbIndex, id: DerivationId) {
                let held = |file_id: FileId, pos: u32| {
                    db.get_type_index()
                        .get_type_cache(&owner_in(file_id, pos))
                        .map(|cache| cache.as_type().clone())
                        .filter(|typ| !typ.is_unknown())
                };
                let at = match id.kind {
                    DerivationKind::LocalFallbacks => 30,
                    _ => u32::from(id.syntax_id().get_range().start()),
                };
                let value = match at {
                    0 => match (held(self.outside, 20), held(self.file, 10)) {
                        (Some(outside), Some(looped)) if outside != looped => {
                            LuaType::from_vec(vec![outside, looped])
                        }
                        (outside, looped) => outside.or(looped).unwrap_or(LuaType::Unknown),
                    },
                    10 => held(self.file, 0).unwrap_or(LuaType::Unknown),
                    20 if held(self.outside, 30).is_some() => text("settled"),
                    20 => text("passing"),
                    _ => LuaType::Number,
                };
                db.get_type_index_mut()
                    .force_bind_type(owner_in(id.file_id, at), LuaTypeCache::InferType(value));
            }

            fn splits(&self, _: DerivationKind) -> bool {
                false
            }

            fn compute(&self, _: &DbIndex, _: DerivationId) -> Box<dyn std::any::Any + Send> {
                unreachable!()
            }

            fn apply(&self, _: &mut DbIndex, _: DerivationId, _: Box<dyn std::any::Any + Send>) {
                unreachable!()
            }
        }

        for first in [DerivationKind::LocalStat, DerivationKind::DynamicFieldWrite] {
            for schedule in [Schedule::Canonical, Schedule::Reversed] {
                let mut ws = VirtualWorkspace::new();
                let file = ws.def_file("lua/autorun/a.lua", "local a = 1\n");
                let outside = ws.def_file("lua/autorun/b.lua", "local b = 1\n");
                let db = ws.get_db_mut();
                let mut engine = Engine::new(derivation::EditMaps::default(), schedule);
                let mut looped = statement_in(file, 0);
                looped.kind = first;
                engine.changed(looped);
                engine.changed(statement_in(file, 10));
                engine.changed(statement_in(outside, 20));
                engine.changed(DerivationId::local_fallbacks(outside));
                engine.open(db);
                assert!(engine.run(db, &ReplacedFact { file, outside }, Slice::Whole));
                let settled = db
                    .get_type_index()
                    .get_type_cache(&owner_in(file, 0))
                    .map(|cache| cache.as_type().clone());
                assert_eq!(settled, Some(text("settled")), "{first:?} {schedule:?}");
            }
        }
    }
}
