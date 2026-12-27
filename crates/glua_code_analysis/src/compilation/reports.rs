//! What the last diagnosis of each file found, so that the next checks only
//! the parts of the file that read a fact that moved since.

use std::sync::{Arc, MutexGuard, OnceLock};

use lsp_types::Diagnostic;
use rustc_hash::FxHashMap;

use super::LuaCompilation;
use crate::db_index::derivation::{self, DerivationId, KeptReads, Parts, ViewedReads};
use crate::diagnostic::{
    CheckedParts, LuaDiagnosticConfig, PartDiagnostic, SharedDiagnosticData, SharedReads,
    report_order,
};
use crate::{Emmyrc, FileId};

/// What the last diagnosis of each file read and found.
#[derive(Debug, Default, Clone)]
pub(super) struct Diagnosed {
    /// What each file's diagnostics read since the reader graph last changed,
    /// to file as their `Diagnostics` records before it next does.
    pub(super) reads: FxHashMap<FileId, ViewedReads>,
    pub(super) reports: FxHashMap<FileId, Arc<FileReport>>,
}

/// What a file's diagnosis found, and what else than facts it was made from.
#[derive(Debug)]
pub(super) struct FileReport {
    text_revision: Option<u64>,
    config: Arc<LuaDiagnosticConfig>,
    emmyrc: Arc<Emmyrc>,
    shared: SharedReads,
    /// In the order they are reported in.
    found: Box<[PartDiagnostic]>,
}

impl FileReport {
    fn diagnostics(&self) -> Vec<Diagnostic> {
        self.found
            .iter()
            .map(|found| found.diagnostic.clone())
            .collect()
    }
}

/// The parts of a file's diagnostics to check, and what the others read and
/// found when they last were.
struct Recheck {
    parts: Parts,
    kept: KeptReads,
    last: Option<Arc<FileReport>>,
}

impl LuaCompilation {
    /// `file_id`'s diagnostics under `config` and `shared`: `check` finds those of the
    /// parts it is given, and the last report has the others. A check that was
    /// cancelled before it finished leaves the last report standing, and with
    /// it what that report read.
    pub(crate) fn diagnose(
        &self,
        file_id: FileId,
        config: &Arc<LuaDiagnosticConfig>,
        shared: Option<&SharedDiagnosticData>,
        check: impl Fn(Parts) -> Option<CheckedParts>,
    ) -> Option<Vec<Diagnostic>> {
        if derivation::recording() || !self.db.get_vfs().has_file(&file_id) {
            return check(Parts::ALL).map(into_report_order);
        }
        let updating = self.is_updating();
        let Recheck { parts, kept, last } = (!updating)
            .then(|| self.recheck(file_id, config, shared))
            .flatten()
            .unwrap_or_else(|| Recheck {
                parts: Parts::ALL,
                kept: KeptReads::default(),
                last: None,
            });
        if let Some(last) = &last
            && parts.is_empty()
        {
            self.check_report(file_id, last, &check);
            return Some(last.diagnostics());
        }

        let (reads, mut checked) = self.record_diagnostic_reads(file_id, kept, || check(parts))?;
        let CheckedParts { found, shared } = &mut checked;
        if let Some(last) = &last {
            shared.keep(&last.shared, parts);
            found.extend(
                last.found
                    .iter()
                    .filter(|found| !found.part.intersects(parts))
                    .cloned(),
            );
        }
        found.sort_by(|a, b| report_order(&a.diagnostic, &b.diagnostic));
        let report = Arc::new(FileReport {
            text_revision: self.db.get_vfs().get_file_revision(&file_id),
            config: Arc::clone(config),
            emmyrc: self.db.get_file_emmyrc(file_id).clone(),
            shared: checked.shared,
            found: checked.found.into_boxed_slice(),
        });
        if last.is_some() {
            self.check_report(file_id, &report, &check);
        }
        let diagnostics = report.diagnostics();
        let mut diagnosed = self.diagnosed();
        diagnosed.reads.insert(file_id, reads);
        // What the re-analysis in progress moves back before it settles, it
        // reports to nobody.
        if updating {
            diagnosed.reports.remove(&file_id);
        } else {
            diagnosed.reports.insert(file_id, report);
        }
        Some(diagnostics)
    }

    /// Runs `check` as [`Self::diagnose`] does, for a file that is diagnosed
    /// once.
    pub(crate) fn diagnose_once(
        &self,
        file_id: FileId,
        check: impl FnOnce(Parts) -> Option<CheckedParts>,
    ) -> Option<Vec<Diagnostic>> {
        self.unrecorded(file_id, || check(Parts::ALL))
            .map(into_report_order)
    }

    /// Evaluates `f` as `file_id`'s diagnostics are, but records no read.
    fn unrecorded<T>(&self, file_id: FileId, f: impl FnOnce() -> T) -> T {
        let _recording = derivation::begin(DerivationId::diagnostics(file_id));
        let _viewed = derivation::view_graph(self.db.reader_graph_shared());
        let result = derivation::untracked(f);
        derivation::end();
        result
    }

    /// Runs `diagnose` for `file_id`, recording what it reads besides what
    /// was `kept`.
    pub(super) fn record_diagnostic_reads<T>(
        &self,
        file_id: FileId,
        kept: KeptReads,
        diagnose: impl FnOnce() -> Option<T>,
    ) -> Option<(ViewedReads, T)> {
        let _recording = derivation::begin(DerivationId::diagnostics(file_id));
        // Diagnostics are shown at the file's path, so a move makes them stale.
        derivation::note_file_fact_read(derivation::FileFact::FilePath, file_id);
        let viewed = derivation::view_graph(self.db.reader_graph_shared());
        let result = diagnose();
        drop(viewed);
        // Fingerprints the engine took stand while nothing writes.
        let recorded = derivation::end();
        let result = result?;
        let graph = self.db.reader_graph();
        let mut reads =
            recorded.into_diagnostic_reads(graph, kept, |key| self.db.fact_fingerprint(key));
        reads.file_revision = Some(graph.file_fact_revision(file_id));
        Some((reads, result))
    }

    /// What to check of `file_id` again to bring its last report up to date,
    /// or `None` if only a whole check does.
    fn recheck(
        &self,
        file_id: FileId,
        config: &Arc<LuaDiagnosticConfig>,
        shared: Option<&SharedDiagnosticData>,
    ) -> Option<Recheck> {
        let (last, reads) = {
            let diagnosed = self.diagnosed();
            let last = Arc::clone(diagnosed.reports.get(&file_id)?);
            (last, diagnosed.reads.get(&file_id).cloned())
        };
        if last.text_revision != self.db.get_vfs().get_file_revision(&file_id)
            || !Arc::ptr_eq(&last.config, config)
            || !Arc::ptr_eq(&last.emmyrc, self.db.get_file_emmyrc(file_id))
        {
            return None;
        }
        let moved_shared = last.shared.moved_parts(shared);
        let graph = self.db.reader_graph();
        let fingerprint = |key: &derivation::FactKey| self.db.fact_fingerprint(key);
        let (parts, kept) = match reads {
            Some(reads) => {
                if reads.file_revision != Some(graph.file_fact_revision(file_id)) {
                    return None;
                }
                let parts = moved_shared | reads.moved_parts(graph, fingerprint)?;
                (parts, reads.kept(parts))
            }
            None => {
                let parts = moved_shared | graph.moved_parts(file_id, fingerprint)?;
                (parts, graph.kept_reads(file_id, parts))
            }
        };
        Some(Recheck {
            parts,
            kept,
            last: Some(last),
        })
    }

    /// Under tests, debug assertions or `GLUALS_CHECK_REPORTS`: panics when
    /// `report`, some of it kept from the last one, is not what checking the
    /// whole file finds.
    fn check_report(
        &self,
        file_id: FileId,
        report: &FileReport,
        check: &impl Fn(Parts) -> Option<CheckedParts>,
    ) {
        if !cfg!(any(test, debug_assertions)) && !check_reports() {
            return;
        }
        let Some(whole) = self.unrecorded(file_id, || check(Parts::ALL)) else {
            return;
        };
        let whole = into_report_order(whole);
        let kept = report.diagnostics();
        assert!(
            whole == kept,
            "part of {:?} was not checked again:\nwhole: {:#?}\nkept: {:#?}",
            self.db.get_vfs().get_file_path(&file_id),
            only_in(&whole, &kept),
            only_in(&kept, &whole),
        );
    }

    /// Has every file's next diagnosis check all of it.
    pub(super) fn forget_reports(&mut self) {
        self.diagnosed_mut().reports.clear();
    }

    pub(super) fn diagnosed(&self) -> MutexGuard<'_, Diagnosed> {
        self.diagnosed
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    pub(super) fn diagnosed_mut(&mut self) -> &mut Diagnosed {
        self.diagnosed
            .get_mut()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
    }
}

fn check_reports() -> bool {
    static ENABLED: OnceLock<bool> = OnceLock::new();
    *ENABLED.get_or_init(|| std::env::var_os("GLUALS_CHECK_REPORTS").is_some())
}

fn into_report_order(checked: CheckedParts) -> Vec<Diagnostic> {
    let mut found = checked.found;
    found.sort_by(|a, b| report_order(&a.diagnostic, &b.diagnostic));
    found.into_iter().map(|found| found.diagnostic).collect()
}

fn only_in<'a>(these: &'a [Diagnostic], those: &[Diagnostic]) -> Vec<&'a Diagnostic> {
    these.iter().filter(|it| !those.contains(it)).collect()
}
