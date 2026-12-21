pub(crate) mod analyzer;
mod test;

pub use analyzer::gmod::get_scripted_class_info_for_file;
pub(crate) use analyzer::gmod::get_scripted_class_type_decl_id;
pub use analyzer::is_member_assignment_in_conditional_branch;
pub use analyzer::parallel::set_analysis_threads;
pub use analyzer::unresolve::extract_hook_name;
pub use analyzer::unresolve::resolve_gmod_hook_add_callback_doc_function;
pub use analyzer::unresolve::resolve_gmod_hook_callback_doc_function;
pub(crate) use analyzer::{CallbackParam, CallbackParamsQuery, ReceiverAuthorityQuery};
pub use analyzer::{Schedule, Slice};

use std::sync::atomic::AtomicBool;
use std::sync::{Arc, Mutex};

use crate::{
    Emmyrc, FileId, LuaIndex, LuaInferCache,
    db_index::{
        DbIndex,
        derivation::{self, DerivationId, DerivationKind},
    },
    semantic::SemanticModel,
};

#[derive(Debug)]
pub struct LuaCompilation {
    db: DbIndex,
    emmyrc: Arc<Emmyrc>,
    /// Every `update_index` batch since [`Self::start_batch_log`], for the
    /// determinism harness's replay.
    batch_log: Option<Vec<Vec<FileId>>>,
    /// What each file's diagnostics read since the reader graph last changed,
    /// to file as their `Diagnostics` records before it next does.
    /// Diagnostics run behind a shared borrow, possibly on several threads.
    diagnosed: Mutex<rustc_hash::FxHashMap<FileId, derivation::ViewedReads>>,
    /// The files the last `update_index` re-analysed, for locality checks.
    last_evaluated_files: Vec<FileId>,
    last_stats: analyzer::EngineStats,
    schedule: Schedule,
    /// The re-analysis in progress, between its slices. Only `&mut` access
    /// advances it; readers sharing the compilation only ask what it has left.
    reanalysis: Mutex<Option<analyzer::Reanalysis>>,
    /// Set while an edit waits to be taken in: a slice in progress stops
    /// between two evaluations.
    interrupt: Arc<AtomicBool>,
    /// Drawn afresh whenever the index may change; see [`Self::index_revision`].
    index_revision: u64,
    /// Small-edit deltas linking recent `index_revision`s to the current one,
    /// letting downstream caches skip re-fingerprinting untouched keys even
    /// across multiple sequential edits or edit+revert pairs.
    deltas: Vec<IndexDelta>,
    /// Revision and edited files for the re-analysis currently in progress.
    update_start_revision: Option<u64>,
    update_files: rustc_hash::FxHashSet<FileId>,
    /// The scripted scopes, lent to each re-analysis.
    scopes: analyzer::ScopesCache,
    /// Whether re-analyses leave worker supersteps' tasks to
    /// [`Self::run_detached_tasks`]; see [`Self::set_detached_tasks`].
    detach_tasks: bool,
}

/// Keys and files touched between `from_revision` and `to_revision`.
#[derive(Debug)]
pub(crate) struct IndexDelta {
    pub(crate) from_revision: u64,
    pub(crate) to_revision: u64,
    pub(crate) touched_keys: rustc_hash::FxHashSet<derivation::HashedKey>,
    pub(crate) edited_files: rustc_hash::FxHashSet<FileId>,
}

impl IndexDelta {
    pub(crate) fn may_have_moved(&self, key: &derivation::HashedKey) -> bool {
        if self.touched_keys.contains(key) {
            return true;
        }
        if let Some(base) = key.base()
            && self
                .touched_keys
                .contains(&derivation::HashedKey::new(base))
        {
            return true;
        }
        match key.key() {
            derivation::FactKey::Member(id) => {
                if self.touched_keys.contains(&derivation::HashedKey::new(
                    derivation::FactKey::MemberHome(*id),
                )) || self.touched_keys.contains(&derivation::HashedKey::new(
                    derivation::FactKey::MemberObject(*id),
                )) || self.touched_keys.contains(&derivation::HashedKey::new(
                    derivation::FactKey::MemberMarks(*id),
                )) {
                    return true;
                }
            }
            derivation::FactKey::GmodInferFile(file_id) => {
                if self.touched_keys.contains(&derivation::HashedKey::new(
                    derivation::FactKey::GmodRealm(*file_id),
                )) {
                    return true;
                }
            }
            _ => {}
        }
        key.positional_file()
            .is_some_and(|file_id| self.edited_files.contains(&file_id))
            || key
                .owning_file()
                .is_some_and(|file_id| self.edited_files.contains(&file_id))
    }
}

/// A contiguous chain of [`IndexDelta`] steps from some earlier revision to the
/// compilation's current `index_revision`.
#[derive(Clone, Copy)]
pub(crate) struct IndexDeltaSlice<'a>(&'a [IndexDelta]);

impl IndexDeltaSlice<'_> {
    pub(crate) fn may_have_moved(&self, key: &derivation::HashedKey) -> bool {
        self.0.iter().any(|delta| delta.may_have_moved(key))
    }
}

/// Where the re-analysis in progress stands after
/// [`LuaCompilation::advance_update`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum UpdateProgress {
    /// It has work left.
    Settling,
    /// It settled: these files' last diagnostics read a fact that moved.
    Settled(Vec<FileId>),
    /// A file's text changed after it took its files: it evaluates nothing
    /// until it takes that file in ([`LuaCompilation::begin_update`]).
    TextChanged,
}

impl LuaCompilation {
    pub fn new(emmyrc: Arc<Emmyrc>) -> Self {
        // Raw parallel iterators reach rayon's global pool too, so it is sized
        // before anything can run on it.
        analyzer::parallel::init_pool();
        let mut compilation = Self {
            db: DbIndex::new(),
            emmyrc: emmyrc.clone(),
            batch_log: None,
            diagnosed: Mutex::default(),
            last_evaluated_files: Vec::new(),
            last_stats: analyzer::EngineStats::default(),
            schedule: Schedule::default(),
            reanalysis: Mutex::default(),
            interrupt: Arc::default(),
            index_revision: next_index_revision(),
            deltas: Vec::new(),
            update_start_revision: None,
            update_files: Default::default(),
            scopes: analyzer::ScopesCache::default(),
            detach_tasks: false,
        };

        compilation.db.update_config(emmyrc.clone());
        compilation
    }

    pub fn get_semantic_model(&'_ self, file_id: FileId) -> Option<SemanticModel<'_>> {
        let cache = LuaInferCache::new(file_id, Default::default());
        let tree = self.db.get_vfs().get_syntax_tree(&file_id)?;
        Some(SemanticModel::new(
            file_id,
            &self.db,
            cache,
            self.db.get_file_emmyrc(file_id).clone(),
            tree.get_chunk_node(),
        ))
    }

    /// Re-analyses `file_ids` from their current text, settling any
    /// re-analysis in progress with them; see [`Self::begin_update`]. Returns
    /// the files whose last diagnostics read a fact that moved.
    pub fn update_index(&mut self, file_ids: Vec<FileId>) -> Vec<FileId> {
        self.begin_update(file_ids);
        match self.advance_update(Slice::Whole) {
            UpdateProgress::Settled(stale) => stale,
            progress => unreachable!("a whole slice settles, not {progress:?}"),
        }
    }

    /// Starts re-analysing `file_ids` from their current text, and whatever
    /// read a fact that moved; see [`analyzer::Reanalysis`]. Every other file
    /// whose text changed since a re-analysis took it is taken too, so the
    /// index is never read against text it was not built from. A re-analysis
    /// in progress takes them in and settles them first. Advance it with
    /// [`Self::advance_update`].
    pub fn begin_update(&mut self, mut file_ids: Vec<FileId>) {
        file_ids.extend(self.db.get_vfs().files_changed_since_taken());
        file_ids.sort_unstable();
        file_ids.dedup();
        self.file_diagnostic_reads();
        self.install_detached();
        if file_ids.is_empty() {
            return;
        }
        let previous_revision = self.index_revision;
        self.index_revision = next_index_revision();
        self.update_files.extend(file_ids.iter().copied());
        if let Some(log) = &mut self.batch_log {
            log.push(file_ids.clone());
        }
        let edits = derivation::EditMaps::new(self.db.get_vfs_mut().take_staged(&file_ids));
        let reanalysis = self
            .reanalysis
            .get_mut()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        match reanalysis {
            Some(reanalysis) => reanalysis.take(&mut self.db, file_ids, edits),
            None => {
                self.update_start_revision = Some(previous_revision);
                let mut begun = analyzer::Reanalysis::begin(
                    &mut self.db,
                    file_ids,
                    edits,
                    self.schedule,
                    std::mem::take(&mut self.scopes),
                    self.interrupt.clone(),
                );
                if self.detach_tasks {
                    begun.detach_supersteps();
                }
                *reanalysis = Some(begun);
            }
        }
    }

    /// Advances the re-analysis in progress by `slice`.
    pub fn advance_update(&mut self, slice: Slice) -> UpdateProgress {
        self.file_diagnostic_reads();
        let session = self
            .reanalysis
            .get_mut()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        let Some(reanalysis) = session else {
            return UpdateProgress::Settled(Vec::new());
        };
        self.index_revision = next_index_revision();
        if self.db.get_vfs().holds_untaken_text() {
            reanalysis.install_detached(&mut self.db);
            return UpdateProgress::TextChanged;
        }
        if !reanalysis.wrapped() {
            if !reanalysis.run(&mut self.db, slice) {
                return UpdateProgress::Settling;
            }
            reanalysis.wrap_up(&mut self.db);
            // Which diagnostics went stale is checked while readers share
            // the index.
            if self.detach_tasks && matches!(slice, Slice::Until(_)) {
                return UpdateProgress::Settling;
            }
        }
        let reanalysis = session.take().expect("a re-analysis in progress");
        let reanalysed = reanalysis.finish(&mut self.db);
        self.scopes = reanalysed.scopes;
        let mut edited_files = std::mem::take(&mut self.update_files);
        edited_files.extend(reanalysed.evaluated_files.iter().copied());
        let start_revision = self.update_start_revision.take();
        const MAX_DELTA_STEPS: usize = 8;
        const MAX_DELTA_KEYS: usize = 32_768;
        match (start_revision, reanalysed.touched_keys) {
            (Some(start_rev), Some(touched_keys)) => {
                let chains = self
                    .deltas
                    .last()
                    .is_some_and(|last| last.to_revision == start_rev);
                if !chains {
                    self.deltas.clear();
                }
                let total_keys: usize = self
                    .deltas
                    .iter()
                    .map(|delta| delta.touched_keys.len())
                    .sum();
                if total_keys.saturating_add(touched_keys.len()) > MAX_DELTA_KEYS {
                    self.deltas.clear();
                }
                if self.deltas.len() >= MAX_DELTA_STEPS {
                    self.deltas.remove(0);
                }
                self.deltas.push(IndexDelta {
                    from_revision: start_rev,
                    to_revision: self.index_revision,
                    touched_keys,
                    edited_files,
                });
            }
            _ => {
                self.deltas.clear();
            }
        }
        self.last_evaluated_files = reanalysed.evaluated_files;
        self.last_stats = reanalysed.stats;
        crate::release_analysis_caches_with(|| {});
        UpdateProgress::Settled(reanalysed.stale_diagnostics)
    }

    /// Has a re-analysis slice that ends with a worker superstep due leave its
    /// tasks to [`Self::run_detached_tasks`], which runs them while readers
    /// share the compilation. The next `&mut` access installs them first.
    pub fn set_detached_tasks(&mut self, detach: bool) {
        self.detach_tasks = detach;
    }

    /// Whether the last slice left work to [`Self::run_detached_tasks`].
    pub fn has_detached_tasks(&self) -> bool {
        self.session()
            .as_ref()
            .is_some_and(|reanalysis| reanalysis.has_detached() || reanalysis.needs_stale_check())
    }

    /// Runs what the last slice left to run outside it while readers share
    /// the compilation: a superstep's tasks, each on its own fork of the
    /// index, or the check of which diagnostics a settled run left stale.
    /// The next slice installs the tasks or reports the check.
    pub fn run_detached_tasks(&self) {
        let detached = {
            let mut session = self.session();
            let Some(reanalysis) = session.as_mut() else {
                return;
            };
            if let Some(files) = reanalysis.stale_check_files() {
                // Checked off the lock, which every freshness question takes.
                drop(session);
                let mut stale = crate::profile::phase("reanalyze: stale diagnostics", || {
                    analyzer::stale_among(&self.db, files)
                });
                let diagnosed = self
                    .diagnosed
                    .lock()
                    .unwrap_or_else(|poisoned| poisoned.into_inner());
                let graph = self.db.reader_graph();
                stale.retain(|file| {
                    diagnosed.get(file).is_none_or(|reads| {
                        reads.file_revision != Some(graph.file_fact_revision(*file))
                    })
                });
                drop(diagnosed);
                if let Some(reanalysis) = self.session().as_mut() {
                    reanalysis.keep_stale(&self.db, stale);
                }
                return;
            }
            reanalysis.take_detached()
        };
        let Some((mut superstep, recipes)) = detached else {
            return;
        };
        superstep.run_tasks(&self.db, &*recipes);
        if let Some(reanalysis) = self.session().as_mut() {
            reanalysis.restore_detached(superstep);
        }
    }

    /// Installs the tasks a slice left to run outside it, whether they ran or
    /// not, so the index can be written: what diagnostics read is filed
    /// against the reader graph the tasks ran on first.
    fn install_detached(&mut self) {
        if let Some(reanalysis) = self
            .reanalysis
            .get_mut()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
        {
            reanalysis.install_detached(&mut self.db);
        }
    }

    /// The flag that stops a slice in progress between two evaluations, so
    /// an edit waiting to be taken in is not held up by it.
    pub fn interrupt_handle(&self) -> Arc<AtomicBool> {
        self.interrupt.clone()
    }

    /// Whether a re-analysis is in progress.
    pub fn is_updating(&self) -> bool {
        self.session().is_some()
    }

    /// Settles `file_ids` before the rest of the re-analysis in progress.
    pub fn prioritise_update(&mut self, file_ids: &[FileId]) {
        self.file_diagnostic_reads();
        self.install_detached();
        if let Some(reanalysis) = self
            .reanalysis
            .get_mut()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
        {
            reanalysis.prioritise(file_ids);
        }
    }

    /// Whether the re-analysis in progress still has work in `file_id`.
    pub fn is_settling(&self, file_id: FileId) -> bool {
        self.session()
            .as_ref()
            .is_some_and(|reanalysis| reanalysis.is_settling(file_id))
    }

    /// Whether `file_id` still settles ahead of the rest of the re-analysis
    /// in progress.
    pub fn settles_first(&self, file_id: FileId) -> bool {
        self.session()
            .as_ref()
            .is_some_and(|reanalysis| reanalysis.in_focus(file_id))
    }

    fn session(&self) -> std::sync::MutexGuard<'_, Option<analyzer::Reanalysis>> {
        self.reanalysis
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    /// Sets the order re-analyses take files in; see [`Schedule`].
    pub fn set_schedule(&mut self, schedule: Schedule) {
        self.schedule = schedule;
    }

    /// The files the last re-analysis re-analysed: those whose source layer
    /// was rebuilt or whose derivations were evaluated.
    pub fn last_evaluated_files(&self) -> &[FileId] {
        &self.last_evaluated_files
    }

    /// What the last re-analysis evaluated.
    #[cfg(test)]
    pub(crate) fn last_stats(&self) -> &analyzer::EngineStats {
        &self.last_stats
    }

    /// Whether a re-analysis has taken in `file_id`'s current text.
    pub fn has_taken_text(&self, file_id: FileId) -> bool {
        self.db.get_vfs().get_file_revision(&file_id).is_some()
            && !self.db.get_vfs().has_untaken_edit(&file_id)
    }

    /// Whether `file_id`'s facts were built from its current text.
    pub fn is_indexed(&self, file_id: FileId) -> bool {
        self.db
            .reader_graph()
            .derivations_of_file(file_id)
            .any(|id| id.kind != DerivationKind::Diagnostics)
    }

    /// Every key some file's diagnostics read, filed or not.
    #[cfg(test)]
    pub(crate) fn diagnostic_read_keys(&self) -> Vec<derivation::FactKey> {
        let graph = self.db.reader_graph();
        let mut keys = graph
            .derivations()
            .filter(|id| id.kind == DerivationKind::Diagnostics)
            .flat_map(|id| graph.reads_of(id).cloned())
            .collect::<Vec<_>>();
        let diagnosed = self
            .diagnosed
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        for reads in diagnosed.values() {
            keys.extend(reads.keys(graph).cloned());
        }
        keys
    }

    /// Runs `diagnose` for `file_id`, recording what it reads. Only a report
    /// replaces the reads of the last one: a run cancelled before it finished
    /// leaves the last report standing, and with it what that report read.
    pub(crate) fn record_diagnostic_reads<T>(
        &self,
        file_id: FileId,
        diagnose: impl FnOnce() -> Option<T>,
    ) -> Option<T> {
        if derivation::recording() {
            return diagnose();
        }
        if !self.db.get_vfs().has_file(&file_id) {
            return diagnose();
        }
        let _recording = derivation::begin(DerivationId::diagnostics(file_id));
        // Diagnostics are shown at the file's path, so a move makes them stale.
        derivation::note_file_fact_read(derivation::FileFact::FilePath, file_id);
        let viewed = derivation::view_graph(self.db.reader_graph_shared());
        let result = diagnose();
        drop(viewed);
        // Fingerprints the engine took stand while nothing writes.
        let mut recorded = derivation::end();
        if result.is_some() {
            let graph = self.db.reader_graph();
            recorded.elide_diagnostic_reads(graph);
            let mut reads = recorded.into_viewed_reads(graph, |key| self.db.fact_fingerprint(key));
            reads.file_revision = Some(graph.file_fact_revision(file_id));
            self.diagnosed
                .lock()
                .unwrap_or_else(|poisoned| poisoned.into_inner())
                .insert(file_id, reads);
        }
        result
    }

    /// Files what diagnostics read since the reader graph last changed, which
    /// names its slots as they stood, before anything changes it.
    fn file_diagnostic_reads(&mut self) {
        const DIAGNOSTIC_READS_BATCH: usize = 256;
        if self
            .diagnosed
            .get_mut()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
            .is_empty()
        {
            return;
        }
        let _filing = crate::profile::PhaseGuard::new("diagnostic reads");
        while self.file_some_diagnostic_reads(DIAGNOSTIC_READS_BATCH) {}
    }

    /// Files what the diagnostics of up to `files` files read, as
    /// [`Self::file_diagnostic_reads`] does for every file, so a quiet moment
    /// files them a part at a time instead of the next change all at once.
    /// Returns whether any are left to file.
    pub fn file_some_diagnostic_reads(&mut self, files: usize) -> bool {
        let diagnosed = self
            .diagnosed
            .get_mut()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        let mut file_ids = diagnosed.keys().copied().collect::<Vec<_>>();
        file_ids.sort_unstable();
        let part = file_ids
            .iter()
            .take(files)
            .filter_map(|file_id| {
                let reads = diagnosed.remove(file_id)?;
                Some((DerivationId::diagnostics(*file_id), reads))
            })
            .collect::<Vec<_>>();
        if part.is_empty() {
            return false;
        }
        let _filing = crate::profile::PhaseGuard::new("diagnostic reads part");
        let more = !diagnosed.is_empty();
        let graph = self.db.reader_graph_mut();
        if let Some(reanalysis) = self
            .reanalysis
            .get_mut()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
        {
            reanalysis.refresh_filed_diagnostics(&part, graph);
        }
        if more {
            graph.file_viewed_part(part);
        } else {
            graph.file_viewed(part);
        }
        more
    }

    /// An independent copy-on-write copy; see [`DbIndex::fork_independent`].
    pub fn fork(&self) -> Self {
        let diagnosed = self
            .diagnosed
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
            .clone();
        debug_assert!(self.session().is_none(), "forking mid re-analysis");
        Self {
            db: self.db.fork_independent(),
            emmyrc: self.emmyrc.clone(),
            batch_log: None,
            diagnosed: Mutex::new(diagnosed),
            last_evaluated_files: Vec::new(),
            last_stats: analyzer::EngineStats::default(),
            schedule: self.schedule,
            reanalysis: Mutex::default(),
            interrupt: Arc::default(),
            index_revision: self.index_revision,
            deltas: Vec::new(),
            update_start_revision: None,
            update_files: Default::default(),
            scopes: self.scopes.clone(),
            detach_tasks: self.detach_tasks,
        }
    }

    /// Starts recording every `update_index` batch, discarding any earlier log.
    pub fn start_batch_log(&mut self) {
        self.batch_log = Some(Vec::new());
    }

    /// Stops recording and returns the batches recorded since
    /// [`Self::start_batch_log`].
    pub fn take_batch_log(&mut self) -> Vec<Vec<FileId>> {
        self.batch_log.take().unwrap_or_default()
    }

    pub fn remove_index(&mut self, file_ids: Vec<FileId>) {
        self.file_diagnostic_reads();
        self.install_detached();
        self.index_revision = next_index_revision();
        // The removal is not one the re-analysis in progress tracks, so
        // neither its saved deltas nor the delta it would file at its end may
        // claim to cover the transition.
        self.deltas.clear();
        self.update_start_revision = None;
        self.db.remove_index(file_ids);
    }

    pub fn clear_index(&mut self) {
        self.index_revision = next_index_revision();
        *self
            .reanalysis
            .get_mut()
            .unwrap_or_else(|poisoned| poisoned.into_inner()) = None;
        self.db.clear();
        self.diagnosed
            .get_mut()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
            .clear();
    }

    /// Drops the compilation part by part, calling `dropped` with each part's
    /// name once it is gone, for a census of what each part holds.
    pub fn drop_by_part(&mut self, mut dropped: impl FnMut(&'static str)) {
        drop(
            self.reanalysis
                .get_mut()
                .unwrap_or_else(|poisoned| poisoned.into_inner())
                .take(),
        );
        dropped("reanalysis");
        drop(std::mem::take(
            self.diagnosed
                .get_mut()
                .unwrap_or_else(|poisoned| poisoned.into_inner()),
        ));
        dropped("diagnostic reads");
        self.scopes = analyzer::ScopesCache::default();
        dropped("scopes");
        self.db.drop_by_part(dropped);
    }

    /// The reader graph's census, for the profile.
    pub fn memory_census(&self) -> String {
        let diagnosed = self
            .diagnosed
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        let diagnosed_bytes = diagnosed
            .values()
            .map(derivation::ViewedReads::heap_bytes)
            .sum::<usize>();
        format!(
            "reader graph: {}; unfiled diagnostic reads: {} files, MB {}",
            self.db.reader_graph().census(),
            diagnosed.len(),
            crate::profile::megabytes(diagnosed_bytes)
        )
    }

    pub fn get_db(&self) -> &DbIndex {
        &self.db
    }

    /// Stores `file_id`'s editor version, which no fact reads, so the index
    /// stays as it is.
    pub fn set_file_version(&mut self, file_id: &FileId, version: Option<i32>) {
        self.vfs_metadata_mut()
            .update_file_version(file_id, version);
    }

    /// Forgets `file_id`'s editor version; see [`Self::set_file_version`].
    pub fn forget_file_version(&mut self, file_id: &FileId) {
        self.vfs_metadata_mut().forget_file_version(file_id);
    }

    /// Drops taken-deletion tombstones from the VFS without bumping
    /// `index_revision` or discarding `delta`.
    pub(crate) fn forget_taken_deletions(&mut self) {
        self.vfs_metadata_mut().forget_taken_deletions();
    }

    /// Runs a VFS edit for a single existing file, advancing `index_revision`
    /// while chaining `delta` so downstream diagnostic caches keep their
    /// incremental fast path across text staging + reindex. Installing the
    /// work a re-analysis left detached writes the index for other files too,
    /// so a staging that did that publishes no file-only delta: the
    /// transition it spans is not the file's alone.
    pub(crate) fn stage_existing_file_edit<T>(
        &mut self,
        file_id: FileId,
        f: impl FnOnce(&mut crate::Vfs) -> T,
    ) -> T {
        self.file_diagnostic_reads();
        let installed_detached = self
            .reanalysis
            .get_mut()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
            .as_ref()
            .is_some_and(|reanalysis| reanalysis.has_detached());
        self.install_detached();
        let prev_revision = self.index_revision;
        self.index_revision = next_index_revision();
        let result = f(self.db.get_vfs_mut());
        if installed_detached {
            return result;
        }
        const MAX_DELTA_STEPS: usize = 8;
        let chains = self
            .deltas
            .last()
            .is_some_and(|last| last.to_revision == prev_revision);
        if !chains {
            self.deltas.clear();
        }
        if self.deltas.len() >= MAX_DELTA_STEPS {
            self.deltas.remove(0);
        }
        let mut edited_files = rustc_hash::FxHashSet::default();
        edited_files.insert(file_id);
        self.deltas.push(IndexDelta {
            from_revision: prev_revision,
            to_revision: self.index_revision,
            touched_keys: Default::default(),
            edited_files,
        });
        result
    }

    /// The VFS, for writing what no fact reads. Tasks left to run outside a
    /// slice share it, so they are installed first, which writes the index.
    fn vfs_metadata_mut(&mut self) -> &mut crate::Vfs {
        let detached = self
            .reanalysis
            .get_mut()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
            .as_ref()
            .is_some_and(|reanalysis| reanalysis.has_detached());
        if detached {
            self.get_db_mut().get_vfs_mut()
        } else {
            self.db.get_vfs_mut()
        }
    }

    pub fn get_db_mut(&mut self) -> &mut DbIndex {
        self.file_diagnostic_reads();
        self.install_detached();
        self.index_revision = next_index_revision();
        // The write is not one the re-analysis in progress tracks, so neither
        // its saved deltas nor the delta it would file at its end may claim
        // to cover the transition.
        self.deltas.clear();
        self.update_start_revision = None;
        &mut self.db
    }

    /// Changes whenever the index may have changed since it was last read:
    /// every path that writes it draws a new revision first. No two
    /// compilations in the process hold one revision unless one is a fork of
    /// the other that neither has written since.
    pub fn index_revision(&self) -> u64 {
        self.index_revision
    }

    pub(crate) fn delta_since(&self, revision: u64) -> Option<IndexDeltaSlice<'_>> {
        if self.deltas.last()?.to_revision != self.index_revision {
            return None;
        }
        let start = self
            .deltas
            .iter()
            .position(|delta| delta.from_revision == revision)?;
        Some(IndexDeltaSlice(&self.deltas[start..]))
    }

    /// Drops the scripted-class scopes held, for the next re-analysis to scan
    /// again: a root's config decides them.
    pub fn reset_scopes(&mut self) {
        self.scopes = analyzer::ScopesCache::default();
    }

    /// Applies `config`; `affects_index` says whether facts derived under the
    /// previous one may no longer hold.
    pub fn update_config(&mut self, config: Arc<Emmyrc>, affects_index: bool) {
        self.file_diagnostic_reads();
        self.install_detached();
        if affects_index {
            self.index_revision = next_index_revision();
            self.deltas.clear();
            // The config change is not one the re-analysis in progress
            // tracks, so the delta it would file at its end may not claim to
            // cover the transition either.
            self.update_start_revision = None;
            self.scopes = analyzer::ScopesCache::default();
        }
        self.emmyrc = config.clone();
        self.db.update_config(config);
    }
}

/// A revision no compilation in the process has held.
fn next_index_revision() -> u64 {
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
    NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
}
