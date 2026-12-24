use rustc_hash::FxHashMap;
use std::cmp::Ordering;
use std::collections::HashMap;
use std::sync::Arc;
use std::time::Instant;

use log::info;

pub use super::checker::DiagnosticContext;
use super::checker::{CheckedParts, SharedDiagnosticData};
use super::shared_data_cache::{SharedDiagnosticComponentCache, shared_data_once};
use super::{checker::check_file, lua_diagnostic_config::LuaDiagnosticConfig};
use crate::db_index::derivation::Parts;
use crate::semantic::LuaAnalysisPhase;
use crate::{DiagnosticCode, Emmyrc, FileId, LuaCompilation, WorkspaceId};
use lsp_types::{Diagnostic, DiagnosticSeverity};
use tokio_util::sync::CancellationToken;

#[derive(Debug, Clone)]
pub struct LuaDiagnostic {
    enable: bool,
    config: Arc<LuaDiagnosticConfig>,
    workspace_configs: FxHashMap<WorkspaceId, Arc<LuaDiagnosticConfig>>,
}

impl Default for LuaDiagnostic {
    fn default() -> Self {
        Self::new()
    }
}

impl LuaDiagnostic {
    pub fn new() -> Self {
        Self {
            enable: true,
            config: Arc::new(LuaDiagnosticConfig::default()),
            workspace_configs: FxHashMap::default(),
        }
    }

    pub fn update_config(&mut self, emmyrc: Arc<Emmyrc>) {
        self.enable = emmyrc.diagnostics.enable;
        self.config = LuaDiagnosticConfig::new(&emmyrc).into();
        self.workspace_configs.clear();
    }

    pub fn set_workspace_configs(
        &mut self,
        configs: HashMap<WorkspaceId, Arc<LuaDiagnosticConfig>>,
    ) {
        self.workspace_configs = configs.into_iter().collect();
    }

    pub fn enable_only(&mut self, code: DiagnosticCode) {
        let mut emmyrc = Emmyrc::default();
        emmyrc.diagnostics.enables.push(code);
        for diagnostic_code in DiagnosticCode::all().iter() {
            if *diagnostic_code != code {
                emmyrc.diagnostics.disable.push(*diagnostic_code);
            }
        }
        self.config = LuaDiagnosticConfig::new(&emmyrc).into();
    }

    fn get_config_for_file(
        &self,
        compilation: &LuaCompilation,
        file_id: FileId,
    ) -> Arc<LuaDiagnosticConfig> {
        if !self.workspace_configs.is_empty() {
            let db = compilation.get_db();
            if let Some(workspace_id) = db.get_module_index().get_workspace_id(file_id) {
                if let Some(config) = self.workspace_configs.get(&workspace_id) {
                    return config.clone();
                }
            }
        }
        self.config.clone()
    }

    /// Precompute shared diagnostic data once for use across all files.
    /// This avoids per-file recomputation of workspace-wide annotations.
    pub fn precompute_shared_data(
        &self,
        compilation: &LuaCompilation,
    ) -> Arc<SharedDiagnosticData> {
        shared_data_once(compilation)
    }

    /// [`precompute_shared_data`](Self::precompute_shared_data) reusing what
    /// `cache` holds from earlier runs wherever the facts it read still hold;
    /// see [`SharedDiagnosticComponentCache`]. The data equals a cold build's.
    pub fn precompute_shared_data_with_cache(
        &self,
        compilation: &LuaCompilation,
        cache: &SharedDiagnosticComponentCache,
    ) -> Arc<SharedDiagnosticData> {
        cache.shared_data(compilation)
    }

    /// What [`Self::check_parts`] checks `file_id` with, or `None` if it does
    /// not check it at all.
    pub(crate) fn config_to_check(
        &self,
        compilation: &LuaCompilation,
        file_id: FileId,
    ) -> Option<Arc<LuaDiagnosticConfig>> {
        if !self.enable {
            return None;
        }

        let module_index = compilation.get_db().get_module_index();
        if let Some(workspace_id) = module_index.get_workspace_id(file_id)
            && !module_index.is_main_workspace_id(workspace_id)
        {
            return None;
        }
        Some(self.get_config_for_file(compilation, file_id))
    }

    /// What `parts` of `file_id`'s diagnostics find, or `None` if it was
    /// cancelled or is not to be checked.
    pub(crate) fn check_parts(
        &self,
        compilation: &LuaCompilation,
        file_id: FileId,
        parts: Parts,
        cancel_token: CancellationToken,
        shared_data: Option<Arc<SharedDiagnosticData>>,
    ) -> Option<CheckedParts> {
        if cancel_token.is_cancelled() {
            return None;
        }

        let config = self.config_to_check(compilation, file_id)?;
        let db = compilation.get_db();
        let profile_start = crate::profile::phase_enabled()
            .then(|| (Instant::now(), crate::profile::cpu::thread_cpu_time()));

        let slow_log_enabled = log::log_enabled!(log::Level::Info);
        let sem_start = slow_log_enabled.then(Instant::now);
        let semantic_model = compilation.get_semantic_model(file_id)?;
        // Set diagnostics phase so error results are cached (types are final,
        // no subsequent unresolve pass will change them). This prevents expensive
        // recomputation across diagnostic checkers.
        semantic_model.set_analysis_phase(LuaAnalysisPhase::Diagnostics);
        if let Some(sem_start) = sem_start {
            let sem_elapsed = sem_start.elapsed();
            if sem_elapsed.as_millis() > 10 {
                info!(
                    "diagnose_file: get_semantic_model cost {:?} for {:?}",
                    sem_elapsed, file_id
                );
            }
        }

        let mut context = DiagnosticContext::new(
            file_id,
            db,
            config,
            cancel_token.clone(),
            shared_data,
            parts,
        );

        check_file(&mut context, &semantic_model, &cancel_token);

        if cancel_token.is_cancelled() {
            return None;
        }

        let checked = context.into_checked();
        if let Some((wall_start, cpu_start)) = profile_start {
            drop(semantic_model);
            let path = db
                .get_vfs()
                .get_file_path(&file_id)
                .map(|path| path.to_string_lossy().to_string())
                .unwrap_or_else(|| format!("{file_id:?}"));
            let cpu = cpu_start
                .zip(crate::profile::cpu::thread_cpu_time())
                .map(|(start, end)| end.saturating_sub(start));
            super::checker::report_file_profile(&path, wall_start.elapsed(), cpu);
        }
        Some(checked)
    }
}

/// The order a file's diagnostics are reported in, whichever parts found them
/// first.
pub(crate) fn report_order(a: &Diagnostic, b: &Diagnostic) -> Ordering {
    let place = |it: &Diagnostic| (it.range.start, it.range.end);
    place(a)
        .cmp(&place(b))
        .then_with(|| code_order(&a.code).cmp(&code_order(&b.code)))
        .then_with(|| a.message.cmp(&b.message))
        .then_with(|| severity_order(a).cmp(&severity_order(b)))
        .then_with(|| match (&a.data, &b.data) {
            (Some(a), Some(b)) if a != b => a.to_string().cmp(&b.to_string()),
            (a, b) => a.is_some().cmp(&b.is_some()),
        })
}

fn severity_order(diagnostic: &Diagnostic) -> u8 {
    match diagnostic.severity {
        Some(DiagnosticSeverity::ERROR) => 0,
        Some(DiagnosticSeverity::WARNING) => 1,
        Some(DiagnosticSeverity::INFORMATION) => 2,
        Some(DiagnosticSeverity::HINT) => 3,
        _ => 4,
    }
}

fn code_order(code: &Option<lsp_types::NumberOrString>) -> (u8, i32, &str) {
    match code {
        None => (0, 0, ""),
        Some(lsp_types::NumberOrString::Number(number)) => (1, *number, ""),
        Some(lsp_types::NumberOrString::String(name)) => (2, 0, name),
    }
}
