use std::{collections::HashSet, path::PathBuf};

use crate::{
    EmmyLibraryItem, Emmyrc, LuaFileInfo, vfs::loader::load_matching_files,
    vfs::loader::normalize_path_for_ordering,
};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum WorkspaceImport {
    All,
    SubPaths(Vec<PathBuf>),
    /// Registered as a root for its module paths and config, loading none of
    /// its files and none of its extra roots, libraries or package directories.
    None,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct WorkspaceFolder {
    pub root: PathBuf,
    pub import: WorkspaceImport,
    pub is_library: bool,
}

impl WorkspaceFolder {
    pub fn new(root: PathBuf, is_library: bool) -> Self {
        Self {
            root,
            import: WorkspaceImport::All,
            is_library,
        }
    }

    pub fn with_sub_paths(root: PathBuf, sub_paths: Vec<PathBuf>, is_library: bool) -> Self {
        Self {
            root,
            import: WorkspaceImport::SubPaths(sub_paths),
            is_library,
        }
    }
}

/// The folders `workspace` loads under `emmyrc`, in registration order: the
/// workspace, its extra roots, its libraries, then its package directories.
/// An extra root, library or package directory already in `configured` is left
/// to the workspace that configured it first, and a workspace that imports
/// nothing brings none of them.
pub fn workspace_collection_folders(
    workspace: Option<WorkspaceFolder>,
    emmyrc: &Emmyrc,
    configured: &mut HashSet<WorkspaceFolder>,
) -> Vec<WorkspaceFolder> {
    if let Some(workspace) = workspace
        .as_ref()
        .filter(|workspace| workspace.import == WorkspaceImport::None)
    {
        return vec![workspace.clone()];
    }
    let mut own = workspace.is_some();
    let mut workspaces = Vec::from_iter(workspace);

    for extra_root in &emmyrc.workspace.workspace_roots {
        workspaces.push(WorkspaceFolder::new(PathBuf::from(extra_root), false));
    }

    // Canonicalize the main workspace root for self-overlap detection.
    let main_root_canon = workspaces
        .first()
        .and_then(|ws| ws.root.canonicalize().ok());

    for lib in &emmyrc.workspace.library {
        let configured = lib.get_path();
        let path = PathBuf::from(configured);

        // Filter invalid library paths: empty, nonexistent, not a directory,
        // or resolves to the same path as the main workspace root (self-overlap
        // would cause a redundant full re-scan of the workspace).
        if configured.trim().is_empty() {
            log::warn!(
                "Skipping empty library path from config entry: {:?}",
                configured
            );
            continue;
        }
        if !path.exists() {
            log::warn!("Skipping library path that does not exist: {:?}", path);
            continue;
        }
        if !path.is_dir() {
            log::warn!("Skipping library path that is not a directory: {:?}", path);
            continue;
        }
        if let (Ok(lib_canon), Some(ws_canon)) = (path.canonicalize(), &main_root_canon)
            && lib_canon == *ws_canon
        {
            log::warn!(
                "Skipping library path that resolves to the workspace root (self-overlap): {:?}",
                path
            );
            continue;
        }

        workspaces.push(WorkspaceFolder::new(path, true));
    }

    for package_dir in &emmyrc.workspace.package_dirs {
        let package_path = PathBuf::from(package_dir);
        if let Some(parent) = package_path.parent() {
            if let Some(name) = package_path.file_name() {
                workspaces.push(WorkspaceFolder::with_sub_paths(
                    parent.to_path_buf(),
                    vec![PathBuf::from(name)],
                    true,
                ));
            } else {
                log::warn!("package dir {:?} has no file name", package_path);
            }
        } else {
            log::warn!("package dir {:?} has no parent", package_path);
        }
    }

    workspaces.retain(|folder| std::mem::take(&mut own) || configured.insert(folder.clone()));
    workspaces
}

#[derive(Debug)]
pub(crate) struct WorkspaceFileCandidate {
    pub workspace_priority: usize,
    pub normalized_path: String,
    pub file: LuaFileInfo,
}

pub(crate) fn dedupe_workspace_files_deterministic(
    mut candidates: Vec<WorkspaceFileCandidate>,
) -> Vec<LuaFileInfo> {
    candidates.sort_by(|a, b| {
        a.workspace_priority
            .cmp(&b.workspace_priority)
            .then_with(|| a.normalized_path.cmp(&b.normalized_path))
            .then_with(|| a.file.path.cmp(&b.file.path))
    });

    let mut loaded_paths = HashSet::new();
    let mut files = Vec::with_capacity(candidates.len());
    for candidate in candidates {
        if loaded_paths.insert(candidate.normalized_path) {
            files.push(candidate.file);
        } else {
            log::debug!("Skipping duplicate file: {:?}", candidate.file.path);
        }
    }
    files
}

pub fn collect_workspace_files(
    workspaces: &Vec<WorkspaceFolder>,
    emmyrc: &Emmyrc,
    extra_include: Option<Vec<String>>,
    extra_exclude: Option<Vec<String>>,
) -> Vec<LuaFileInfo> {
    collect_workspace_files_matching(workspaces, emmyrc, extra_include, extra_exclude, |_| false)
}

pub fn collect_workspace_files_matching(
    workspaces: &Vec<WorkspaceFolder>,
    emmyrc: &Emmyrc,
    extra_include: Option<Vec<String>>,
    extra_exclude: Option<Vec<String>>,
    also_include: fn(&std::path::Path) -> bool,
) -> Vec<LuaFileInfo> {
    let mut candidates = Vec::new();
    let (mut match_pattern, mut exclude, exclude_dir) = calculate_include_and_exclude(emmyrc);
    if let Some(extra_include) = extra_include {
        match_pattern.extend_from_slice(&extra_include);
        match_pattern.sort();
        match_pattern.dedup();
    }
    if let Some(extra_exclude) = extra_exclude {
        exclude.extend_from_slice(&extra_exclude);
        exclude.sort();
        exclude.dedup();
    }

    let encoding = &emmyrc.workspace.encoding;

    log::info!(
        "collect_files from: {:?} match_pattern: {:?} exclude: {:?}, exclude_dir: {:?}",
        workspaces,
        match_pattern,
        exclude,
        exclude_dir
    );

    for (idx, workspace) in workspaces.iter().enumerate() {
        // Build exclude_dirs for this workspace by finding child workspaces
        let mut workspace_exclude_dir = exclude_dir.clone();

        for (other_idx, other_workspace) in workspaces.iter().enumerate() {
            if idx != other_idx {
                if let Ok(relative) = other_workspace.root.strip_prefix(&workspace.root) {
                    if relative.components().count() > 0 {
                        workspace_exclude_dir.push(other_workspace.root.clone());
                        log::debug!(
                            "Excluding child workspace {:?} from parent {:?}",
                            other_workspace.root,
                            workspace.root
                        );
                    }
                }
            }
        }

        match &workspace.import {
            WorkspaceImport::All => {
                let loaded = if workspace.is_library {
                    let (lib_exclude, lib_exclude_dir) = find_library_exclude(workspace, emmyrc);
                    let mut merged_exclude = exclude.clone();
                    merged_exclude.extend(lib_exclude);
                    merged_exclude.sort();
                    merged_exclude.dedup();

                    let mut merged_exclude_dir = workspace_exclude_dir.clone();
                    merged_exclude_dir.extend(lib_exclude_dir);

                    load_matching_files(
                        &workspace.root,
                        &match_pattern,
                        &merged_exclude,
                        &merged_exclude_dir,
                        Some(encoding),
                        also_include,
                    )
                    .ok()
                } else {
                    load_matching_files(
                        &workspace.root,
                        &match_pattern,
                        &exclude,
                        &workspace_exclude_dir,
                        Some(encoding),
                        also_include,
                    )
                    .ok()
                };
                if let Some(loaded) = loaded {
                    for file in loaded {
                        candidates.push(WorkspaceFileCandidate {
                            workspace_priority: idx,
                            normalized_path: normalize_path_for_ordering(&file.path),
                            file,
                        });
                    }
                }
            }
            WorkspaceImport::SubPaths(paths) => {
                for sub in paths {
                    let target = workspace.root.join(sub);
                    let loaded = if workspace.is_library {
                        let (lib_exclude, lib_exclude_dir) =
                            find_library_exclude(workspace, emmyrc);
                        let mut merged_exclude = exclude.clone();
                        merged_exclude.extend(lib_exclude);
                        merged_exclude.sort();
                        merged_exclude.dedup();

                        let mut merged_exclude_dir = workspace_exclude_dir.clone();
                        merged_exclude_dir.extend(lib_exclude_dir);

                        load_matching_files(
                            &target,
                            &match_pattern,
                            &merged_exclude,
                            &merged_exclude_dir,
                            Some(encoding),
                            also_include,
                        )
                        .ok()
                    } else {
                        load_matching_files(
                            &target,
                            &match_pattern,
                            &exclude,
                            &workspace_exclude_dir,
                            Some(encoding),
                            also_include,
                        )
                        .ok()
                    };
                    if let Some(loaded) = loaded {
                        for file in loaded {
                            candidates.push(WorkspaceFileCandidate {
                                workspace_priority: idx,
                                normalized_path: normalize_path_for_ordering(&file.path),
                                file,
                            });
                        }
                    }
                }
            }
            WorkspaceImport::None => {}
        }
    }
    let files = dedupe_workspace_files_deterministic(candidates);

    log::info!("load files from workspace count: {:?}", files.len());

    for file in &files {
        log::debug!("loaded file: {:?}", file.path);
    }

    files
}

pub fn calculate_include_and_exclude(emmyrc: &Emmyrc) -> (Vec<String>, Vec<String>, Vec<PathBuf>) {
    let mut include = vec!["**/*.lua".to_string()];
    let mut exclude = Vec::new();
    let mut exclude_dirs = Vec::new();

    for extension in &emmyrc.runtime.extensions {
        if extension.starts_with(".") {
            include.push(format!("**/*{}", extension));
        } else if extension.starts_with("*.") {
            include.push(format!("**/{}", extension));
        } else {
            include.push(extension.clone());
        }
    }

    for ignore_glob in &emmyrc.workspace.ignore_globs {
        exclude.push(ignore_glob.clone());
    }

    for dir in &emmyrc.workspace.ignore_dir {
        exclude_dirs.push(PathBuf::from(dir));
    }

    // use_default_ignores defaults to true
    if emmyrc.workspace.use_default_ignores {
        for glob_pattern in emmyrc.workspace.resolve_ignore_dir_defaults() {
            exclude.push(glob_pattern);
        }
    }

    include.sort();
    include.dedup();

    exclude.sort();
    exclude.dedup();

    (include, exclude, exclude_dirs)
}

pub fn find_library_exclude(
    library: &WorkspaceFolder,
    emmyrc: &Emmyrc,
) -> (Vec<String>, Vec<PathBuf>) {
    let mut exclude = Vec::new();
    let mut exclude_dirs = Vec::new();

    for lib in &emmyrc.workspace.library {
        if let EmmyLibraryItem::Config(detail_config) = &lib {
            let lib_path = PathBuf::from(&detail_config.path);
            if lib_path == library.root {
                exclude = detail_config.ignore_globs.clone();
                exclude_dirs = detail_config.ignore_dir.iter().map(PathBuf::from).collect();
                break;
            }
        }
    }

    (exclude, exclude_dirs)
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;
    use std::path::PathBuf;

    use super::{
        WorkspaceFileCandidate, WorkspaceFolder, dedupe_workspace_files_deterministic,
        workspace_collection_folders,
    };
    use crate::{Emmyrc, LuaFileInfo};

    #[test]
    fn package_dirs_sharing_a_parent_are_each_collected() {
        let mut emmyrc = Emmyrc::default();
        emmyrc.workspace.package_dirs = vec!["/deps/alpha".to_string(), "/deps/beta".to_string()];

        let folders = workspace_collection_folders(None, &emmyrc, &mut HashSet::new());

        assert_eq!(
            folders,
            vec![
                WorkspaceFolder::with_sub_paths(
                    PathBuf::from("/deps"),
                    vec![PathBuf::from("alpha")],
                    true
                ),
                WorkspaceFolder::with_sub_paths(
                    PathBuf::from("/deps"),
                    vec![PathBuf::from("beta")],
                    true
                ),
            ]
        );
    }

    #[test]
    fn vfs_collect_dedupe_is_deterministic_with_workspace_priority() {
        let candidates = vec![
            WorkspaceFileCandidate {
                workspace_priority: 1,
                normalized_path: "c:/addon/lua/autorun/shared/init.lua".to_string(),
                file: LuaFileInfo {
                    path: "C:/addon/lua/autorun/shared/init.lua".to_string(),
                    content: "from workspace 1".to_string(),
                },
            },
            WorkspaceFileCandidate {
                workspace_priority: 0,
                normalized_path: "c:/addon/lua/autorun/shared/init.lua".to_string(),
                file: LuaFileInfo {
                    path: "c:\\addon\\lua\\autorun\\shared\\init.lua".to_string(),
                    content: "from workspace 0".to_string(),
                },
            },
        ];

        let deduped = dedupe_workspace_files_deterministic(candidates);
        assert_eq!(deduped.len(), 1);
        assert_eq!(deduped[0].content, "from workspace 0");
    }
}
