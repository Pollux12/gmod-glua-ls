use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::time::Duration;

use glua_code_analysis::{
    file_path_to_uri, is_localization_file, read_file_with_encoding, uri_to_file_path,
};
use lsp_types::{DidChangeWatchedFilesParams, FileChangeType, FileEvent, Uri};
use walkdir::WalkDir;

use crate::{
    codestyle::{apply_editorconfig_file, should_apply_editorconfig_updates},
    context::{ServerContextSnapshot, rescope_open_files},
};

pub async fn on_did_change_watched_files(
    context: ServerContextSnapshot,
    params: DidChangeWatchedFilesParams,
) -> Option<()> {
    let started = crate::util::ls_profile::profile_instant();
    let mut stages = Vec::new();
    let mut stage = |name: &'static str, at: &mut Option<std::time::Instant>| {
        if let Some(since) = at.replace(std::time::Instant::now()) {
            stages.push((name, since.elapsed()));
        }
    };
    let mut at = started;
    // Classify events and read files from disk WITHOUT
    // the analysis write lock so that slow disk I/O does not block
    // hover, completion, and diagnostic handlers.
    let localization_guard = if params.changes.iter().any(|event| {
        event.typ != FileChangeType::CHANGED
            || uri_to_file_path(&event.uri).is_some_and(|path| is_localization_file(&path))
    }) {
        let lock = context.workspace_manager().read().await.scope_lock();
        Some(lock.lock_owned().await)
    } else {
        None
    };
    let (encoding, apply_editorconfig_updates, indexed_under) = {
        let analysis = context.analysis().read().await;
        let emmyrc = analysis.get_emmyrc();
        let vfs = analysis.compilation.get_db().get_vfs();
        // A deleted folder's files get no events of their own. A path the
        // VFS holds as a file has nothing under it.
        let indexed_under = params
            .changes
            .iter()
            .map(|change| match (change.typ, uri_to_file_path(&change.uri)) {
                (FileChangeType::DELETED, Some(path)) if vfs.get_file_id(&change.uri).is_none() => {
                    let mut uris = vfs.file_uris_under(&path);
                    if !is_localization_file(&path) {
                        uris.extend(
                            analysis
                                .compilation
                                .get_db()
                                .get_localization_files()
                                .paths_under(&path)
                                .filter_map(file_path_to_uri),
                        );
                    }
                    uris
                }
                _ => Vec::new(),
            })
            .collect::<Vec<_>>();
        (
            emmyrc.workspace.encoding.clone(),
            should_apply_editorconfig_updates(&emmyrc),
            indexed_under,
        )
    };

    let changes = params.changes;
    let Ok(changes) =
        tokio::task::spawn_blocking(move || expand_folder_events(changes, indexed_under)).await
    else {
        return None;
    };
    stage("folders", &mut at);

    let mut lua_events: Vec<(Uri, FileChangeType)> = Vec::new();
    let mut localization_events = std::collections::BTreeMap::new();
    let mut editorconfig_paths: Vec<PathBuf> = Vec::new();
    let mut config_changed = false;
    // A file created or deleted in a whole Garry's Mod folder may add or
    // remove one of its addons or gamemodes, and a gamemode manifest names
    // the gamemode it derives from.
    let mut gmod_layout_changed = false;

    {
        let workspace = context.workspace_manager().read().await;

        for file_event in changes {
            let file_type = get_file_type(&file_event.uri);
            gmod_layout_changed |= (file_event.typ != FileChangeType::CHANGED
                || matches!(file_type, Some(WatchedFileType::GamemodeManifest)))
                && workspace.in_scoped_folder(&file_event.uri);
            match file_type {
                // The editor owns an open document's text, deleted on disk
                // or not: closing it reads the disk again. Library files
                // (e.g. downloaded annotations) may receive spurious delete
                // events and must not be purged from the index.
                Some(WatchedFileType::Lua) => {
                    if !workspace.current_open_files.contains(&file_event.uri)
                        && workspace.is_workspace_file(&file_event.uri)
                    {
                        lua_events.push((file_event.uri, file_event.typ));
                    }
                }
                Some(WatchedFileType::Editorconfig) => {
                    if file_event.typ != FileChangeType::DELETED {
                        if let Some(path) = uri_to_file_path(&file_event.uri) {
                            editorconfig_paths.push(path);
                        }
                    }
                }
                Some(WatchedFileType::Emmyrc) => {
                    // A deletion counts too: another config file, or none,
                    // takes its place.
                    config_changed |= workspace.is_workspace_config_file(&file_event.uri);
                }
                // The base a manifest names decides how the gamemode's class
                // inherits, which the config carries.
                Some(WatchedFileType::GamemodeManifest) => {
                    config_changed |= workspace.in_workspace_folder(&file_event.uri);
                }
                Some(WatchedFileType::Localization) => {
                    if let Some(path) = uri_to_file_path(&file_event.uri)
                        && let Some(encoding) = workspace.localization_encoding(&path, &encoding)
                    {
                        localization_events.insert(path, encoding.to_owned());
                    }
                }
                None => {}
            }
        }
    } // workspace read lock released here, before any write lock
    stage("classify", &mut at);

    let Ok((lua_batch, localization_batch)) = tokio::task::spawn_blocking(move || {
        (
            read_file_events(lua_events, &encoding),
            localization_events
                .into_iter()
                .filter_map(|(path, encoding)| {
                    let text = match path.try_exists() {
                        Ok(true) => Some(read_file_with_encoding(&path, &encoding)?),
                        Ok(false) => None,
                        Err(_) => return None,
                    };
                    Some((path, text))
                })
                .collect::<Vec<_>>(),
        )
    })
    .await
    else {
        return None;
    };
    if !localization_batch.is_empty() {
        let mut analysis = context.analysis().write().await;
        let localization = analysis
            .compilation
            .get_db_mut()
            .get_localization_files_mut();
        for (path, text) in &localization_batch {
            localization.set_file(path, text.as_deref());
        }
    }

    drop(localization_guard);
    stage("read", &mut at);
    let lua_batch = without_applied_renames(&context, lua_batch).await;
    stage("renames", &mut at);
    let files = lua_batch.len();
    apply_file_system_changes(&context, lua_batch).await;
    if gmod_layout_changed {
        rescope_open_files(&context).await;
    }
    stage("apply", &mut at);
    crate::util::ls_profile::emit_ls_watched(files, &stages);

    if apply_editorconfig_updates {
        if !editorconfig_paths.is_empty() {
            let _ = tokio::task::spawn_blocking(move || {
                for path in &editorconfig_paths {
                    log::info!("update code style: {:?}", path);
                    let _ = apply_editorconfig_file(path);
                }
            })
            .await;
        }
    } else if !editorconfig_paths.is_empty() {
        log::info!(
            "skipping .editorconfig watched-file update because format.configPrecedence=preferGluarc"
        );
    }
    {
        let workspace = context.workspace_manager().read().await;
        if config_changed {
            workspace
                .schedule_config_reload(Duration::from_secs(2), context.workspace_manager_arc())
                .await;
        }
    }

    Some(())
}

/// Applies a batch of file-system changes: each URI's new text, or `None` for
/// a deletion.
pub(crate) async fn apply_file_system_changes(
    context: &ServerContextSnapshot,
    batch: Vec<(Uri, Option<String>)>,
) {
    if batch.is_empty() {
        return;
    }
    // Only the text changes under the write lock: the analyser sorts the batch
    // and keeps the last event per URI, so a delete/create pair lands as the
    // final state on disk. The re-analysis settles in the debounced loop's
    // slices, as an edit does, so requests are answered while it runs.
    let final_deleted = finally_deleted_uris(&batch);
    let waiting = crate::util::ls_profile::profile_instant();
    let (staged, wait, hold) = {
        let mut analysis = context.analysis().write().await;
        let holding = crate::util::ls_profile::profile_instant();
        let staged = analysis
            .stage_file_system_changes(batch)
            .into_iter()
            .filter_map(|file_id| Some((file_id, analysis.get_uri(file_id)?)))
            .collect::<Vec<_>>();
        let wait = waiting
            .zip(holding)
            .map(|(waiting, holding)| holding - waiting);
        (staged, wait, holding.map(|holding| holding.elapsed()))
    };
    let scheduling = crate::util::ls_profile::profile_instant();
    context
        .debounced_analysis_arc()
        .schedule_all_at_once(&staged)
        .await;
    if let (Some(wait), Some(hold), Some(scheduling)) = (wait, hold, scheduling) {
        crate::util::ls_profile::emit_ls_watched(
            staged.len(),
            &[
                ("write_wait", wait),
                ("write_hold", hold),
                ("schedule", scheduling.elapsed()),
            ],
        );
    }
    let store = context.file_diagnostic().store();
    for (file_id, uri) in staged.iter().filter(|(_, uri)| final_deleted.contains(uri)) {
        store.remove(*file_id, uri);
    }
}

/// The batch without the watcher's events for a rename `didRenameFiles`
/// already applied: events for its URIs whose change the VFS already holds.
async fn without_applied_renames(
    context: &ServerContextSnapshot,
    batch: Vec<(Uri, Option<String>)>,
) -> Vec<(Uri, Option<String>)> {
    let renamed = context.take_renamed_uris(batch.iter().map(|(uri, _)| uri));
    if renamed.is_empty() {
        return batch;
    }
    let analysis = context.analysis().read().await;
    let vfs = analysis.compilation.get_db().get_vfs();
    batch
        .into_iter()
        .filter(|(uri, text)| {
            let current = vfs
                .get_file_id(uri)
                .and_then(|file_id| vfs.latest_content(&file_id));
            !renamed.contains(uri) || current.map(String::as_str) != text.as_deref()
        })
        .collect()
}

/// URIs whose final event in the batch is a deletion.
///
/// `apply_file_system_changes` sorts the batch (a stable sort, preserving
/// event order for equal keys) and keeps only the last event per URI, so a
/// delete/create pair settles as the file's final on-disk state. Mirror that
/// last-wins fold here so clearing/forgetting diagnostics only happens for
/// URIs that are actually gone after the batch, never for ones that were
/// re-created with identical or distinct bytes.
fn finally_deleted_uris(batch: &[(Uri, Option<String>)]) -> Vec<Uri> {
    let mut final_state: HashMap<&Uri, bool> = HashMap::new();
    for (uri, text) in batch {
        final_state.insert(uri, text.is_some());
    }
    let mut deleted: Vec<Uri> = final_state
        .into_iter()
        .filter(|(_, present)| !*present)
        .map(|(uri, _)| uri.clone())
        .collect();
    deleted.sort_by_cached_key(|uri| uri.to_string());
    deleted.dedup();
    deleted
}

/// The batch's events with each folder's files in place of the folder's: a
/// created folder's files on disk as creations, and the files `indexed_under`
/// each deleted path as deletions right after it, in event order.
fn expand_folder_events(changes: Vec<FileEvent>, indexed_under: Vec<Vec<Uri>>) -> Vec<FileEvent> {
    let mut events = Vec::with_capacity(changes.len());
    for (change, indexed) in changes.into_iter().zip(indexed_under) {
        let created_dir = (change.typ == FileChangeType::CREATED)
            .then(|| uri_to_file_path(&change.uri))
            .flatten()
            .filter(|path| path.is_dir());
        match created_dir {
            Some(dir) => {
                events.extend(files_on_disk_under(&dir).into_iter().map(|uri| FileEvent {
                    uri,
                    typ: FileChangeType::CREATED,
                }))
            }
            None => events.push(change),
        }
        events.extend(indexed.into_iter().map(|uri| FileEvent {
            uri,
            typ: FileChangeType::DELETED,
        }));
    }
    events
}

/// The URIs of the files under the directory `dir` on disk, sorted.
fn files_on_disk_under(dir: &Path) -> Vec<Uri> {
    WalkDir::new(dir)
        .sort_by_file_name()
        .into_iter()
        .filter_map(Result::ok)
        .filter(|entry| entry.file_type().is_file())
        .filter_map(|entry| file_path_to_uri(&entry.into_path()))
        .collect()
}

/// Reads the text of each created or changed file, in event order, for the batch.
fn read_file_events(
    events: Vec<(Uri, FileChangeType)>,
    encoding: &str,
) -> Vec<(Uri, Option<String>)> {
    events
        .into_iter()
        .filter_map(|(uri, file_change_event)| match file_change_event {
            FileChangeType::CREATED | FileChangeType::CHANGED => {
                let path = uri_to_file_path(&uri)?;
                // Only push the file if we can actually read it. A transient read
                // failure (file locked by antivirus, editor mid-save, etc.) must NOT
                // be treated as a deletion — just skip the update for this event.
                let text = read_file_with_encoding(&path, encoding)?;
                Some((uri, Some(text)))
            }
            FileChangeType::DELETED => Some((uri, None)),
            _ => None,
        })
        .collect()
}

enum WatchedFileType {
    Lua,
    Editorconfig,
    Emmyrc,
    GamemodeManifest,
    Localization,
}

/// The documents a batch of watched-file changes can change: its own Lua
/// files, or every document (`None`) when a config or `.editorconfig` file, or
/// a path without an extension such as a folder, is among them.
pub(crate) fn watched_change_scope(params: &DidChangeWatchedFilesParams) -> Option<Vec<Uri>> {
    params
        .changes
        .iter()
        .map(|change| {
            let lua_file = matches!(get_file_type(&change.uri), Some(WatchedFileType::Lua))
                && uri_to_file_path(&change.uri).is_some_and(|path| path.extension().is_some());
            lua_file.then(|| change.uri.clone())
        })
        .collect()
}

/// Whether `path` is a `.txt` file directly in a gamemode folder, where a
/// gamemode's manifest is: `gamemodes/<name>/<file>.txt`.
pub(crate) fn is_gamemode_manifest(path: &Path) -> bool {
    path.extension()
        .is_some_and(|extension| extension.eq_ignore_ascii_case("txt"))
        && path
            .parent()
            .and_then(Path::parent)
            .and_then(Path::file_name)
            .is_some_and(|name| name.eq_ignore_ascii_case("gamemodes"))
}

fn get_file_type(uri: &Uri) -> Option<WatchedFileType> {
    let path = uri_to_file_path(uri)?;
    let file_name = path.file_name()?.to_str()?;
    match file_name {
        ".editorconfig" => Some(WatchedFileType::Editorconfig),
        ".emmyrc.json" | ".luarc.json" | ".emmyrc.lua" | ".gluarc.json" => {
            Some(WatchedFileType::Emmyrc)
        }
        _ if is_gamemode_manifest(&path) => Some(WatchedFileType::GamemodeManifest),
        _ if is_localization_file(&path) => Some(WatchedFileType::Localization),
        _ => Some(WatchedFileType::Lua),
    }
}

#[cfg(test)]
mod tests {
    use std::{str::FromStr, time::Duration};

    use super::finally_deleted_uris;
    use crate::context::diagnostic_store::Priority;
    use glua_code_analysis::{DiagnosticCode, FileId};
    use lsp_types::{NumberOrString, Uri};
    use tokio_util::sync::CancellationToken;

    fn uri(s: &str) -> Uri {
        Uri::from_str(s).expect("uri should parse")
    }

    /// A file deleted on disk while open keeps the editor's text until the
    /// document closes.
    #[test]
    fn a_watched_deletion_of_an_open_document_waits_for_its_close() {
        let runtime = tokio::runtime::Runtime::new().expect("tokio runtime should build");
        let (connection, _peer) = lsp_server::Connection::memory();
        runtime.block_on(async {
            let context = crate::context::ServerContext::new(
                connection,
                lsp_types::ClientCapabilities::default(),
            );
            let snapshot = context.snapshot();
            let workspace = crate::util::unique_temp_dir("gmod_glua_ls_watched_open_deletion");
            let data_uri = glua_code_analysis::file_path_to_uri(&workspace.join("lua/sh_data.lua"))
                .expect("data URI should parse");
            {
                let mut analysis = snapshot.analysis().write().await;
                analysis.add_main_workspace(workspace.clone());
                analysis
                    .update_file_by_uri(&data_uri, Some("Data = {}\n".to_string()))
                    .expect("data file is added");
            }
            snapshot
                .workspace_manager()
                .write()
                .await
                .current_open_files
                .insert(data_uri.clone());

            super::on_did_change_watched_files(
                snapshot.clone(),
                lsp_types::DidChangeWatchedFilesParams {
                    changes: vec![lsp_types::FileEvent {
                        uri: data_uri,
                        typ: lsp_types::FileChangeType::DELETED,
                    }],
                },
            )
            .await;

            assert!(!snapshot.debounced_analysis().is_dirty());
        });
    }

    /// Indexes `files` under `root`, registered as the main workspace the
    /// watcher admits files from, and returns their URIs in order.
    async fn index_workspace(
        snapshot: &crate::context::ServerContextSnapshot,
        root: &std::path::Path,
        files: &[(&str, &str)],
    ) -> Vec<Uri> {
        {
            let mut manager = snapshot.workspace_manager().write().await;
            manager.workspace_folders = vec![glua_code_analysis::WorkspaceFolder::new(
                root.to_path_buf(),
                false,
            )];
            manager.scoped_folders = manager.workspace_folders.clone();
        }
        let mut analysis = snapshot.analysis().write().await;
        analysis.add_main_workspace(root.to_path_buf());
        files
            .iter()
            .map(|(path, text)| {
                let uri = glua_code_analysis::file_path_to_uri(&root.join(path))
                    .expect("file URI should parse");
                analysis
                    .update_file_by_uri(&uri, Some(text.to_string()))
                    .expect("file is added");
                uri
            })
            .collect()
    }

    fn folder_event(
        root: &std::path::Path,
        folder: &str,
        typ: lsp_types::FileChangeType,
    ) -> lsp_types::FileEvent {
        lsp_types::FileEvent {
            uri: glua_code_analysis::file_path_to_uri(&root.join(folder))
                .expect("folder URI should parse"),
            typ,
        }
    }

    #[tokio::test]
    async fn configured_localization_changes_wait_for_the_initial_snapshot() {
        use lsp_types::{DidChangeWatchedFilesParams, FileChangeType};
        let (connection, _peer) = lsp_server::Connection::memory();
        let context = crate::context::ServerContext::new(connection, Default::default());
        let snapshot = context.snapshot();
        let root = crate::util::unique_temp_dir("localization_extra");
        let shared = root.join("shared");
        let project = root.join("project");
        let name = "resource/localization/en/hud.properties";
        let path = shared.join(name);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(&path, b"title=Caf\xe9").unwrap();
        index_workspace(&snapshot, &project, &[]).await;
        let lock = {
            let mut manager = snapshot.workspace_manager().write().await;
            let mut loaded = crate::context::LoadedConfig::default();
            let mut config = glua_code_analysis::Emmyrc::default();
            config
                .workspace
                .workspace_roots
                .push(shared.to_string_lossy().to_string());
            config.workspace.encoding = "windows-1252".into();
            loaded.workspace_emmyrcs.insert(project, config.into());
            let folders = manager.workspace_folders.clone();
            manager.set_scope(folders, &loaded);
            assert!(manager.external_watches.contains(&shared));
            manager.loaded_config = Some(loaded);
            manager.scope_lock()
        };
        let startup = lock.lock().await;
        let event = super::on_did_change_watched_files(
            snapshot.clone(),
            DidChangeWatchedFilesParams {
                changes: vec![folder_event(&shared, name, FileChangeType::CHANGED)],
            },
        );
        tokio::pin!(event);
        tokio::select! {
            biased;
            _ = &mut event => panic!("change applied before startup finished"),
            _ = tokio::task::yield_now() => {}
        }
        drop(startup);
        event.await.unwrap();
        assert_eq!(
            snapshot
                .analysis()
                .read()
                .await
                .compilation
                .get_db()
                .get_localization_files()
                .phrases("title")[0]
                .text,
            "Café"
        );
        std::fs::remove_dir_all(root).unwrap();
    }

    #[tokio::test]
    async fn localization_events_use_root_encoding_and_current_disk_contents() {
        use lsp_types::{DidChangeWatchedFilesParams, FileChangeType};
        let (connection, _peer) = lsp_server::Connection::memory();
        let context = crate::context::ServerContext::new(connection, Default::default());
        let snapshot = context.snapshot();
        let root = crate::util::unique_temp_dir("localization_watcher");
        index_workspace(&snapshot, &root, &[]).await;
        let mut loaded = crate::context::LoadedConfig::default();
        let mut config = glua_code_analysis::Emmyrc::default();
        config.workspace.encoding = "windows-1252".into();
        loaded.workspace_emmyrcs.insert(root.clone(), config.into());
        snapshot.workspace_manager().write().await.loaded_config = Some(loaded);
        let name = "resource/localization/en/hud.PROPERTIES";
        let path = root.join(name);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(&path, b"title=Caf\xe9").unwrap();
        let notify = |typ| {
            super::on_did_change_watched_files(
                snapshot.clone(),
                DidChangeWatchedFilesParams {
                    changes: vec![folder_event(&root, name, typ)],
                },
            )
        };
        notify(FileChangeType::CHANGED).await.unwrap();
        assert_eq!(
            snapshot
                .analysis()
                .read()
                .await
                .compilation
                .get_db()
                .get_localization_files()
                .phrases("title")[0]
                .text,
            "Café"
        );
        std::fs::remove_file(&path).unwrap();
        notify(FileChangeType::CHANGED).await.unwrap();
        assert!(
            snapshot
                .analysis()
                .read()
                .await
                .compilation
                .get_db()
                .get_localization_files()
                .phrases("title")
                .is_empty()
        );
        std::fs::remove_dir_all(root).unwrap();
    }

    /// The newest text the server holds for `uri`, staged or taken.
    async fn latest_text(
        snapshot: &crate::context::ServerContextSnapshot,
        uri: &Uri,
    ) -> Option<String> {
        let analysis = snapshot.analysis().read().await;
        let vfs = analysis.compilation.get_db().get_vfs();
        vfs.get_file_id(uri)
            .and_then(|file_id| vfs.latest_content(&file_id))
            .cloned()
    }

    /// The id of an indexed file, so a test can wait on its diagnostics.
    async fn indexed_file_id(
        snapshot: &crate::context::ServerContextSnapshot,
        uri: &Uri,
    ) -> FileId {
        snapshot
            .analysis()
            .read()
            .await
            .get_file_id(uri)
            .expect("file is indexed")
    }

    fn reports_undefined_global(diagnostics: &[lsp_types::Diagnostic]) -> bool {
        let code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedGlobal.get_name().to_string(),
        ));
        diagnostics.iter().any(|diagnostic| diagnostic.code == code)
    }

    /// A change the watcher reports is re-analysed by the debounced loop, and
    /// the file's diagnostics come up to date.
    #[test]
    fn a_watched_change_is_rediagnosed() {
        let runtime = tokio::runtime::Runtime::new().expect("tokio runtime should build");
        let (connection, _peer) = lsp_server::Connection::memory();
        runtime.block_on(async {
            let context = crate::context::ServerContext::new(
                connection,
                lsp_types::ClientCapabilities::default(),
            );
            let snapshot = context.snapshot();
            let root = crate::util::unique_temp_dir("gmod_glua_ls_watched_rediagnosed");
            let uris =
                index_workspace(&snapshot, &root, &[("lua/sh_data.lua", "local a = 1\n")]).await;
            snapshot
                .analysis()
                .write()
                .await
                .diagnostic
                .enable_only(DiagnosticCode::UndefinedGlobal);
            let data = indexed_file_id(&snapshot, &uris[0]).await;
            let store = snapshot.file_diagnostic().store();

            super::apply_file_system_changes(
                &snapshot,
                vec![(uris[0].clone(), Some("Missing()\n".to_string()))],
            )
            .await;

            let diagnosed = tokio::time::timeout(
                Duration::from_secs(60),
                store.get(data, Priority::Edited, &CancellationToken::new()),
            )
            .await
            .expect("the change is re-analysed")
            .expect("the file still has diagnostics");
            assert!(
                reports_undefined_global(&diagnosed.diagnostics),
                "expected an undefined global, got {:?}",
                diagnosed.diagnostics
            );
        });
    }

    /// A file deleted on disk is re-analysed out of the index, and the files
    /// that used what it defined are diagnosed again.
    #[test]
    fn a_watched_deletion_is_rediagnosed_in_its_dependents() {
        let runtime = tokio::runtime::Runtime::new().expect("tokio runtime should build");
        let (connection, _peer) = lsp_server::Connection::memory();
        runtime.block_on(async {
            let context = crate::context::ServerContext::new(
                connection,
                lsp_types::ClientCapabilities::default(),
            );
            let snapshot = context.snapshot();
            let root = crate::util::unique_temp_dir("gmod_glua_ls_watched_dependent_deletion");
            let uris = index_workspace(
                &snapshot,
                &root,
                &[
                    ("lua/sh_api.lua", "function Shared() end\n"),
                    ("lua/sh_consumer.lua", "Shared()\n"),
                ],
            )
            .await;
            snapshot
                .analysis()
                .write()
                .await
                .diagnostic
                .enable_only(DiagnosticCode::UndefinedGlobal);
            let consumer = indexed_file_id(&snapshot, &uris[1]).await;
            let store = snapshot.file_diagnostic().store();
            let cancel = CancellationToken::new();

            let before = tokio::time::timeout(
                Duration::from_secs(60),
                store.get(consumer, Priority::Edited, &cancel),
            )
            .await
            .expect("the consumer is diagnosed")
            .expect("the consumer has diagnostics");
            assert!(!reports_undefined_global(&before.diagnostics));

            super::apply_file_system_changes(&snapshot, vec![(uris[0].clone(), None)]).await;

            // The deletion is staged and scheduled; wait for the re-analysis
            // it scheduled before reading the dependents' diagnostics.
            let fresh = tokio::time::timeout(
                Duration::from_secs(60),
                snapshot
                    .debounced_analysis()
                    .wait_until_fresh_for(&cancel, "test"),
            )
            .await
            .expect("the deletion settles");
            assert_eq!(fresh, crate::context::Freshness::Fresh);

            let after = tokio::time::timeout(
                Duration::from_secs(60),
                store.get(consumer, Priority::Edited, &cancel),
            )
            .await
            .expect("the consumer is diagnosed again")
            .expect("the consumer has diagnostics");
            assert!(
                reports_undefined_global(&after.diagnostics),
                "expected an undefined global, got {:?}",
                after.diagnostics
            );
        });
    }

    /// A deleted folder gets one event; every file indexed under it goes
    /// with it, as if each had its own deletion.
    #[test]
    fn a_watched_folder_deletion_removes_the_files_under_it() {
        let runtime = tokio::runtime::Runtime::new().expect("tokio runtime should build");
        let (connection, _peer) = lsp_server::Connection::memory();
        runtime.block_on(async {
            let context = crate::context::ServerContext::new(
                connection,
                lsp_types::ClientCapabilities::default(),
            );
            let snapshot = context.snapshot();
            let root = crate::util::unique_temp_dir("gmod_glua_ls_watched_folder_deletion");
            let uris = index_workspace(
                &snapshot,
                &root,
                &[
                    ("lua/autorun/sh_config.lua", "Config = {}\n"),
                    ("lua/autorun/server/sv_init.lua", "Config.ready = true\n"),
                    ("lua/sh_other.lua", "Other = {}\n"),
                ],
            )
            .await;

            super::on_did_change_watched_files(
                snapshot.clone(),
                lsp_types::DidChangeWatchedFilesParams {
                    changes: vec![folder_event(
                        &root,
                        "lua/autorun",
                        lsp_types::FileChangeType::DELETED,
                    )],
                },
            )
            .await;

            assert_eq!(latest_text(&snapshot, &uris[0]).await, None);
            assert_eq!(latest_text(&snapshot, &uris[1]).await, None);
            assert_eq!(
                latest_text(&snapshot, &uris[2]).await.as_deref(),
                Some("Other = {}\n")
            );
        });
    }

    /// An open document under a deleted folder keeps the editor's text until
    /// it closes, as an open document deleted on its own does.
    #[test]
    fn a_watched_folder_deletion_keeps_an_open_document_under_it() {
        let runtime = tokio::runtime::Runtime::new().expect("tokio runtime should build");
        let (connection, _peer) = lsp_server::Connection::memory();
        runtime.block_on(async {
            let context = crate::context::ServerContext::new(
                connection,
                lsp_types::ClientCapabilities::default(),
            );
            let snapshot = context.snapshot();
            let root = crate::util::unique_temp_dir("gmod_glua_ls_watched_folder_open_deletion");
            let uris = index_workspace(
                &snapshot,
                &root,
                &[
                    ("lua/autorun/sh_config.lua", "Config = {}\n"),
                    ("lua/autorun/client/cl_hud.lua", "Hud = {}\n"),
                ],
            )
            .await;
            snapshot
                .workspace_manager()
                .write()
                .await
                .current_open_files
                .insert(uris[1].clone());

            super::on_did_change_watched_files(
                snapshot.clone(),
                lsp_types::DidChangeWatchedFilesParams {
                    changes: vec![folder_event(
                        &root,
                        "lua/autorun",
                        lsp_types::FileChangeType::DELETED,
                    )],
                },
            )
            .await;

            assert_eq!(latest_text(&snapshot, &uris[0]).await, None);
            assert_eq!(
                latest_text(&snapshot, &uris[1]).await.as_deref(),
                Some("Hud = {}\n")
            );
        });
    }

    /// A folder's deletion reaches only what lies under it, not a sibling
    /// folder whose name starts with the deleted one's.
    #[test]
    fn a_watched_folder_deletion_spares_a_sibling_sharing_its_name_prefix() {
        let runtime = tokio::runtime::Runtime::new().expect("tokio runtime should build");
        let (connection, _peer) = lsp_server::Connection::memory();
        runtime.block_on(async {
            let context = crate::context::ServerContext::new(
                connection,
                lsp_types::ClientCapabilities::default(),
            );
            let snapshot = context.snapshot();
            let root = crate::util::unique_temp_dir("gmod_glua_ls_watched_folder_prefix");
            let uris = index_workspace(
                &snapshot,
                &root,
                &[
                    ("lua/autorun/sh_config.lua", "Config = {}\n"),
                    ("lua/autorun_extra/sh_extra.lua", "Extra = {}\n"),
                ],
            )
            .await;

            super::on_did_change_watched_files(
                snapshot.clone(),
                lsp_types::DidChangeWatchedFilesParams {
                    changes: vec![folder_event(
                        &root,
                        "lua/autorun",
                        lsp_types::FileChangeType::DELETED,
                    )],
                },
            )
            .await;

            assert_eq!(latest_text(&snapshot, &uris[0]).await, None);
            assert_eq!(
                latest_text(&snapshot, &uris[1]).await.as_deref(),
                Some("Extra = {}\n")
            );
        });
    }

    /// A created folder gets one event; every Lua file the workspace collects
    /// under it is read from disk and added, and other files are not.
    #[test]
    fn a_watched_folder_creation_adds_the_files_under_it() {
        let runtime = tokio::runtime::Runtime::new().expect("tokio runtime should build");
        let (connection, _peer) = lsp_server::Connection::memory();
        runtime.block_on(async {
            let context = crate::context::ServerContext::new(
                connection,
                lsp_types::ClientCapabilities::default(),
            );
            let snapshot = context.snapshot();
            let root = crate::util::TempDir::new("gmod_glua_ls_watched_folder_creation");
            index_workspace(&snapshot, &root, &[]).await;
            let server = root.join("lua/autorun/server");
            std::fs::create_dir_all(&server).expect("folder should be created");
            std::fs::write(root.join("lua/autorun/sh_config.lua"), "Config = {}\n")
                .expect("file should be written");
            std::fs::write(server.join("sv_init.lua"), "Config.ready = true\n")
                .expect("file should be written");
            std::fs::write(server.join("notes.txt"), "not Lua\n").expect("file should be written");

            super::on_did_change_watched_files(
                snapshot.clone(),
                lsp_types::DidChangeWatchedFilesParams {
                    changes: vec![folder_event(
                        &root,
                        "lua/autorun",
                        lsp_types::FileChangeType::CREATED,
                    )],
                },
            )
            .await;

            let uri = |path: &str| {
                glua_code_analysis::file_path_to_uri(&root.join(path)).expect("URI should parse")
            };
            assert_eq!(
                latest_text(&snapshot, &uri("lua/autorun/sh_config.lua"))
                    .await
                    .as_deref(),
                Some("Config = {}\n")
            );
            assert_eq!(
                latest_text(&snapshot, &uri("lua/autorun/server/sv_init.lua"))
                    .await
                    .as_deref(),
                Some("Config.ready = true\n")
            );
            assert_eq!(
                latest_text(&snapshot, &uri("lua/autorun/server/notes.txt")).await,
                None
            );
        });
    }

    /// A folder renamed outside the editor arrives as the old folder's
    /// deletion and the new one's creation; its files move with it.
    #[test]
    fn a_watched_folder_rename_moves_the_files_under_it() {
        let runtime = tokio::runtime::Runtime::new().expect("tokio runtime should build");
        let (connection, _peer) = lsp_server::Connection::memory();
        runtime.block_on(async {
            let context = crate::context::ServerContext::new(
                connection,
                lsp_types::ClientCapabilities::default(),
            );
            let snapshot = context.snapshot();
            let root = crate::util::TempDir::new("gmod_glua_ls_watched_folder_rename");
            let uris = index_workspace(
                &snapshot,
                &root,
                &[("lua/autorun/sh_config.lua", "Config = {}\n")],
            )
            .await;
            std::fs::create_dir_all(root.join("lua/startup")).expect("folder should be created");
            std::fs::write(root.join("lua/startup/sh_config.lua"), "Config = {}\n")
                .expect("file should be written");

            super::on_did_change_watched_files(
                snapshot.clone(),
                lsp_types::DidChangeWatchedFilesParams {
                    changes: vec![
                        folder_event(&root, "lua/autorun", lsp_types::FileChangeType::DELETED),
                        folder_event(&root, "lua/startup", lsp_types::FileChangeType::CREATED),
                    ],
                },
            )
            .await;

            let moved =
                glua_code_analysis::file_path_to_uri(&root.join("lua/startup/sh_config.lua"))
                    .expect("URI should parse");
            assert_eq!(latest_text(&snapshot, &uris[0]).await, None);
            assert_eq!(
                latest_text(&snapshot, &moved).await.as_deref(),
                Some("Config = {}\n")
            );
        });
    }

    /// A file changed on disk is queued for diagnosis ahead of the files its
    /// change ripples into.
    #[test]
    fn a_file_changed_on_disk_is_diagnosed_first() {
        let runtime = tokio::runtime::Runtime::new().expect("tokio runtime should build");
        let (connection, _peer) = lsp_server::Connection::memory();
        runtime.block_on(async {
            let context = crate::context::ServerContext::new_idle(
                connection,
                lsp_types::ClientCapabilities::default(),
            );
            let snapshot = context.snapshot();
            let workspace = crate::util::unique_temp_dir("gmod_glua_ls_changed_on_disk");
            let data_uri = glua_code_analysis::file_path_to_uri(&workspace.join("lua/sh_data.lua"))
                .expect("data URI should parse");
            let data = {
                let mut analysis = snapshot.analysis().write().await;
                analysis.add_main_workspace(workspace.clone());
                analysis
                    .update_file_by_uri(&data_uri, Some("Data = {}\n".to_string()))
                    .expect("data file is added")
                    .0
            };

            super::apply_file_system_changes(
                &snapshot,
                vec![(data_uri, Some("Data = { count = 1 }\n".to_string()))],
            )
            .await;

            let priority = snapshot.file_diagnostic().store().dirty_priority(data);
            assert_eq!(
                priority,
                Some(crate::context::diagnostic_store::Priority::Edited)
            );
        });
    }

    /// A batch of Lua files keeps requests waiting on those files only; a
    /// folder among them changes files the batch does not name, so every
    /// request waits.
    #[test]
    fn a_folder_event_widens_the_change_scope_to_every_document() {
        let params = |uris: &[&str]| lsp_types::DidChangeWatchedFilesParams {
            changes: uris
                .iter()
                .map(|s| lsp_types::FileEvent {
                    uri: uri(s),
                    typ: lsp_types::FileChangeType::DELETED,
                })
                .collect(),
        };
        let files = ["file:///C:/addon/lua/autorun/sh_config.lua"];
        assert_eq!(
            super::watched_change_scope(&params(&files)),
            Some(vec![uri(files[0])])
        );
        assert_eq!(
            super::watched_change_scope(&params(&[files[0], "file:///C:/addon/lua/autorun"])),
            None
        );
    }

    #[test]
    fn deleted_then_changed_distinct_is_not_deleted() {
        let batch = vec![
            (uri("file:///a.lua"), None),
            (uri("file:///a.lua"), Some("return 1".to_string())),
        ];
        assert!(finally_deleted_uris(&batch).is_empty());
    }

    #[test]
    fn deleted_then_changed_same_bytes_is_not_deleted() {
        let batch = vec![
            (uri("file:///a.lua"), None),
            (uri("file:///a.lua"), Some("local x = 1".to_string())),
        ];
        assert!(finally_deleted_uris(&batch).is_empty());
    }

    #[test]
    fn changed_then_deleted_is_deleted() {
        let batch = vec![
            (uri("file:///a.lua"), Some("return 1".to_string())),
            (uri("file:///a.lua"), None),
        ];
        let deleted = finally_deleted_uris(&batch);
        assert_eq!(deleted, vec![uri("file:///a.lua")]);
    }

    #[test]
    fn deleted_twice_appears_once() {
        let batch = vec![(uri("file:///a.lua"), None), (uri("file:///a.lua"), None)];
        let deleted = finally_deleted_uris(&batch);
        assert_eq!(deleted, vec![uri("file:///a.lua")]);
    }

    #[test]
    fn multi_uri_result_is_sorted() {
        let batch = vec![
            (uri("file:///z.lua"), None),
            (uri("file:///b.lua"), Some("return 2".to_string())),
            (uri("file:///a.lua"), None),
            (uri("file:///m.lua"), None),
        ];
        let deleted = finally_deleted_uris(&batch);
        assert_eq!(
            deleted,
            vec![
                uri("file:///a.lua"),
                uri("file:///m.lua"),
                uri("file:///z.lua"),
            ]
        );
    }
}
