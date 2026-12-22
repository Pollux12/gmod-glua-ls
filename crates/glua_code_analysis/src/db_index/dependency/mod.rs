mod file_dependency_relation;
mod load_path_rename;

use crate::db_index::cow_shards::{CowCell, CowShards};
use crate::db_index::derivation::FilePosition;
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use std::hash::{Hash, Hasher};

use file_dependency_relation::FileDependencyRelation;
pub use load_path_rename::{LoadPathEdit, load_path_rename_edits};
use rowan::TextRange;

use crate::{
    FileId, GmodStateMask,
    db_index::derivation::{self, FactKey, Fingerprint},
};

use super::LuaIndex;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LuaDependencyKind {
    Require,
    Include,
    CompileFile,
    AddCSLuaFile,
    IncludeCS,
    /// A forwarded load whose reach depends on how the wrapper is called.
    Dispatched,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LuaDependencySite {
    pub source_file_id: FileId,
    pub target_file_id: Option<FileId>,
    /// Relative paths forwarded by a wrapper use the file of the primitive load.
    pub path_origin: Option<FileId>,
    pub kind: LuaDependencyKind,
    /// The realms the site's call reaches, when forwarding narrowed them.
    pub realms: Option<GmodStateMask>,
    /// Whether running this site's target gives the call a value.
    pub returns_result: bool,
    pub path: Option<String>,
    /// Resolver-equivalent path keys retained while resolved so target removal
    /// can transition this site into the reverse unresolved index without a scan.
    pub path_keys: Vec<String>,
    pub original_expr: String,
    /// Full range of the annotated load call. `range` remains the path-argument
    /// range used by load diagnostics.
    pub call_range: TextRange,
    pub range: TextRange,
}

impl Hash for LuaDependencySite {
    fn hash<H: Hasher>(&self, state: &mut H) {
        let Self {
            source_file_id,
            target_file_id,
            path_origin,
            kind,
            realms,
            returns_result,
            path,
            path_keys,
            original_expr,
            call_range,
            range,
        } = self;
        source_file_id.hash(state);
        target_file_id.hash(state);
        path_origin.hash(state);
        kind.hash(state);
        realms.hash(state);
        returns_result.hash(state);
        path.hash(state);
        path_keys.hash(state);
        original_expr.hash(state);
        call_range.hash_in_file(*source_file_id, state);
        range.hash_in_file(*source_file_id, state);
    }
}

impl LuaDependencySite {
    pub(crate) fn path_base_file(&self) -> FileId {
        self.path_origin.unwrap_or(self.source_file_id)
    }

    /// Whether `other` is the same load site, whatever each resolves to now:
    /// removing or re-indexing a target flips a site's resolution in place.
    fn is_same_site(&self, other: &Self) -> bool {
        let Self {
            source_file_id,
            target_file_id: _,
            path_origin,
            kind,
            realms,
            returns_result,
            path,
            path_keys,
            original_expr,
            call_range,
            range,
        } = self;
        *source_file_id == other.source_file_id
            && *path_origin == other.path_origin
            && *kind == other.kind
            && *realms == other.realms
            && *returns_result == other.returns_result
            && *path == other.path
            && *path_keys == other.path_keys
            && *original_expr == other.original_expr
            && *call_range == other.call_range
            && *range == other.range
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct DependencySiteLocation {
    source_file_id: FileId,
    site_index: usize,
}

#[derive(Debug, Clone)]
pub struct LuaDependencyIndex {
    dependencies: CowShards<FileId, HashSet<FileId>>,
    dependency_kinds: CowShards<FileId, HashMap<FileId, HashSet<LuaDependencyKind>>>,
    dependency_callers_by_target: CowCell<HashMap<FileId, HashSet<FileId>>>,
    dependency_sites: CowShards<FileId, Vec<LuaDependencySite>>,
    resolved_sites_by_target: CowShards<FileId, Vec<DependencySiteLocation>>,
    /// Normalized target path key -> unresolved callers.
    unresolved_dependents_by_path_key: CowShards<String, HashSet<FileId>>,
    /// The sites a file's removal unresolved, so re-indexing it can put them
    /// back. Keyed by the removed target; each entry is a flipped site's
    /// location and identity, so a relink restores only what the removal
    /// flipped, not every site sharing its source and path.
    unresolved_by_removal:
        CowCell<HashMap<FileId, Vec<(DependencySiteLocation, LuaDependencySite)>>>,
    /// The sites derivations added, per source file, so a re-run can take
    /// them back without the source layer's.
    derived_sites: CowShards<FileId, Vec<LuaDependencySite>>,
    #[cfg(test)]
    target_transition_site_visits: usize,
}

impl Default for LuaDependencyIndex {
    fn default() -> Self {
        Self::new()
    }
}

impl LuaDependencyIndex {
    pub fn new() -> Self {
        Self {
            dependencies: Default::default(),
            dependency_kinds: Default::default(),
            dependency_callers_by_target: Default::default(),
            dependency_sites: Default::default(),
            resolved_sites_by_target: Default::default(),
            unresolved_dependents_by_path_key: Default::default(),
            unresolved_by_removal: Default::default(),
            derived_sites: Default::default(),
            #[cfg(test)]
            target_transition_site_visits: 0,
        }
    }

    pub fn add_required_file(&mut self, file_id: FileId, dependency_id: FileId) {
        self.add_dependency_file(file_id, dependency_id, LuaDependencyKind::Require);
    }

    pub fn add_dependency_file(
        &mut self,
        file_id: FileId,
        dependency_id: FileId,
        kind: LuaDependencyKind,
    ) {
        derivation::note_write(|| FactKey::Dependency(file_id));
        let inserted = self
            .dependencies
            .entry(file_id)
            .or_default()
            .insert(dependency_id);
        if inserted {
            self.dependency_callers_by_target
                .entry(dependency_id)
                .or_default()
                .insert(file_id);
        }
        self.dependency_kinds
            .entry(file_id)
            .or_default()
            .entry(dependency_id)
            .or_default()
            .insert(kind);
    }

    pub fn add_dependency_site(&mut self, site: LuaDependencySite) {
        let is_new = !self
            .dependency_sites
            .get(&site.source_file_id)
            .is_some_and(|sites| sites.iter().any(|existing| existing == &site));
        if !is_new {
            return;
        }
        if !derivation::writes_source() {
            derivation::note_write(|| FactKey::LoadSites(site.source_file_id));
            self.derived_sites
                .entry(site.source_file_id)
                .or_default()
                .push(site.clone());
        }
        derivation::note_write(|| FactKey::Dependency(site.source_file_id));

        let site_index = self
            .dependency_sites
            .get(&site.source_file_id)
            .map_or(0, Vec::len);
        if let Some(target_file_id) = site.target_file_id {
            self.add_dependency_file(site.source_file_id, target_file_id, site.kind);
            self.resolved_sites_by_target
                .entry(target_file_id)
                .or_default()
                .push(DependencySiteLocation {
                    source_file_id: site.source_file_id,
                    site_index,
                });
        } else {
            Self::index_unresolved_site(&mut self.unresolved_dependents_by_path_key, &site);
        }
        self.dependency_sites
            .entry(site.source_file_id)
            .or_default()
            .push(site);
    }

    /// Drops the sites derivations found in `file_id` and rebuilds its edges
    /// from the source layer's sites.
    pub(crate) fn reset_derived_sites(&mut self, file_id: FileId) {
        let Some(mut derived) = self.derived_sites.remove(&file_id) else {
            return;
        };
        derivation::note_write(|| FactKey::Dependency(file_id));
        let sites = self.dependency_sites.remove(&file_id).unwrap_or_default();
        self.unindex_source_sites(file_id, &sites);
        self.remove_source_dependency_edges(file_id);
        for site in sites {
            if let Some(at) = derived
                .iter()
                .position(|existing| existing.is_same_site(&site))
            {
                derived.swap_remove(at);
                continue;
            }
            self.add_dependency_site(site);
        }
    }

    pub fn get_required_files(&self, file_id: &FileId) -> Option<&HashSet<FileId>> {
        derivation::note_read(|| FactKey::Dependency(*file_id));
        self.dependencies.get(file_id)
    }

    pub fn get_dependency_kinds(
        &self,
        file_id: &FileId,
        dependency_id: &FileId,
    ) -> Option<&HashSet<LuaDependencyKind>> {
        derivation::note_read(|| FactKey::Dependency(*file_id));
        self.dependency_kinds
            .get(file_id)
            .and_then(|dependencies| dependencies.get(dependency_id))
    }

    /// Whether `file_id` loads a file by a path, which it resolves from where
    /// it is.
    pub(crate) fn loads_by_path(&self, file_id: FileId) -> bool {
        self.dependency_sites
            .get(&file_id)
            .is_some_and(|sites| sites.iter().any(|site| site.path.is_some()))
    }

    pub fn get_dependency_sites(&self, file_id: &FileId) -> Option<&[LuaDependencySite]> {
        derivation::note_read(|| FactKey::Dependency(*file_id));
        self.dependency_sites.get(file_id).map(Vec::as_slice)
    }

    /// The relative load sites that may be affected by relocating their
    /// wrapper body without relocating the file which calls it.
    fn forwarded_relative_sites(&self) -> impl Iterator<Item = &LuaDependencySite> {
        self.dependency_sites
            .values()
            .flatten()
            .filter(|site| site.path_origin.is_some())
    }

    /// The sites that resolve to `target_file_id`.
    pub fn get_sites_loading(
        &self,
        target_file_id: FileId,
    ) -> impl Iterator<Item = &LuaDependencySite> {
        self.resolved_sites_by_target
            .get(&target_file_id)
            .into_iter()
            .flatten()
            .filter_map(move |location| {
                derivation::note_read(|| FactKey::Dependency(location.source_file_id));
                self.dependency_sites
                    .get(&location.source_file_id)?
                    .get(location.site_index)
                    .filter(|site| site.target_file_id == Some(target_file_id))
            })
    }

    pub fn collect_unresolved_path_dependents(
        &self,
        path_keys: impl IntoIterator<Item = String>,
    ) -> Vec<FileId> {
        let mut dependents = HashSet::default();
        for path_key in path_keys {
            if let Some(path_dependents) = self.unresolved_dependents_by_path_key.get(&path_key) {
                dependents.extend(path_dependents.iter().copied());
            }
        }

        let mut dependents = dependents.into_iter().collect::<Vec<_>>();
        dependents.sort_unstable();
        dependents
    }

    fn index_unresolved_site(
        reverse_index: &mut CowShards<String, HashSet<FileId>>,
        site: &LuaDependencySite,
    ) {
        for path_key in &site.path_keys {
            reverse_index
                .entry(path_key.clone())
                .or_default()
                .insert(site.source_file_id);
        }
    }

    fn unindex_unresolved_sites(&mut self, sites: &[LuaDependencySite]) {
        for site in sites {
            if site.target_file_id.is_some() {
                continue;
            }
            for path_key in &site.path_keys {
                // Another unresolved site of the same source can name the same
                // key; the source stays indexed while one does.
                let referenced_elsewhere = self
                    .dependency_sites
                    .get(&site.source_file_id)
                    .is_some_and(|source_sites| {
                        source_sites.iter().any(|other| {
                            other.target_file_id.is_none() && other.path_keys.contains(path_key)
                        })
                    });
                if referenced_elsewhere {
                    continue;
                }
                let should_remove = self
                    .unresolved_dependents_by_path_key
                    .get_mut(path_key)
                    .is_some_and(|dependents| {
                        dependents.remove(&site.source_file_id);
                        dependents.is_empty()
                    });
                if should_remove {
                    self.unresolved_dependents_by_path_key.remove(path_key);
                }
            }
        }
    }

    fn unindex_source_sites(&mut self, source_file_id: FileId, sites: &[LuaDependencySite]) {
        self.unindex_unresolved_sites(sites);
        let target_file_ids = sites
            .iter()
            .filter_map(|site| site.target_file_id)
            .collect::<HashSet<_>>();
        for target_file_id in target_file_ids {
            let should_remove = self
                .resolved_sites_by_target
                .get_mut(&target_file_id)
                .is_some_and(|locations| {
                    locations.retain(|location| location.source_file_id != source_file_id);
                    locations.is_empty()
                });
            if should_remove {
                self.resolved_sites_by_target.remove(&target_file_id);
            }
        }
    }

    fn remove_source_dependency_edges(&mut self, source_file_id: FileId) {
        let Some(target_file_ids) = self.dependencies.remove(&source_file_id) else {
            self.dependency_kinds.remove(&source_file_id);
            return;
        };
        self.dependency_kinds.remove(&source_file_id);
        for target_file_id in target_file_ids {
            let should_remove = self
                .dependency_callers_by_target
                .get_mut(&target_file_id)
                .is_some_and(|callers| {
                    callers.remove(&source_file_id);
                    callers.is_empty()
                });
            if should_remove {
                self.dependency_callers_by_target.remove(&target_file_id);
            }
        }
    }

    fn remove_incoming_dependency_edges(&mut self, target_file_id: FileId) {
        let Some(callers) = self.dependency_callers_by_target.remove(&target_file_id) else {
            return;
        };
        for source_file_id in callers {
            derivation::note_write(|| FactKey::Dependency(source_file_id));
            let remove_dependencies =
                self.dependencies
                    .get_mut(&source_file_id)
                    .is_some_and(|dependencies| {
                        dependencies.remove(&target_file_id);
                        dependencies.is_empty()
                    });
            if remove_dependencies {
                self.dependencies.remove(&source_file_id);
            }

            let remove_dependency_kinds = self
                .dependency_kinds
                .get_mut(&source_file_id)
                .is_some_and(|dependency_kinds| {
                    dependency_kinds.remove(&target_file_id);
                    dependency_kinds.is_empty()
                });
            if remove_dependency_kinds {
                self.dependency_kinds.remove(&source_file_id);
            }
        }
    }

    /// Forgets the sites `target_file_id`'s removal left unresolved: the file
    /// came back at another path, so the paths they name are resolved anew.
    pub fn forget_unresolved_target(&mut self, target_file_id: FileId) {
        self.unresolved_by_removal.remove(&target_file_id);
    }

    /// The exact inverse of [`transition_target_sites_to_unresolved`]: a file
    /// that is indexed again re-resolves the sites its removal unresolved.
    ///
    /// Removing a file unresolves its callers' sites in place, so a path that
    /// re-indexes the target alone would leave every includer pointing at
    /// nothing. Only the sites the removal actually flipped are restored, so
    /// this cannot resolve a site a build would have left unresolved on its
    /// own.
    ///
    /// [`transition_target_sites_to_unresolved`]: Self::transition_target_sites_to_unresolved
    pub fn relink_unresolved_target(&mut self, target_file_id: FileId) {
        let Some(unresolved_by_removal) = self.unresolved_by_removal.remove(&target_file_id) else {
            return;
        };

        let mut restored: Vec<(FileId, usize, LuaDependencySite)> = Vec::new();
        for (location, snapshot) in unresolved_by_removal {
            let Some(sites) = self.dependency_sites.get_mut(&location.source_file_id) else {
                continue;
            };
            // The flipped site at its own position, or where a re-index of
            // the source left the same site; a site only sharing its path is
            // not restored.
            let site_index = match sites.get(location.site_index) {
                Some(site) if site.target_file_id.is_none() && site.is_same_site(&snapshot) => {
                    Some(location.site_index)
                }
                _ => sites
                    .iter()
                    .enumerate()
                    .find(|(_, site)| site.target_file_id.is_none() && site.is_same_site(&snapshot))
                    .map(|(site_index, _)| site_index),
            };
            let Some(site_index) = site_index else {
                continue;
            };
            let site = &mut sites[site_index];
            derivation::note_write(|| FactKey::Dependency(location.source_file_id));
            let unresolved = site.clone();
            site.target_file_id = Some(target_file_id);
            restored.push((location.source_file_id, site_index, unresolved));
        }
        if restored.is_empty() {
            return;
        }

        let unresolved = restored
            .iter()
            .map(|(_, _, site)| site.clone())
            .collect::<Vec<_>>();
        self.unindex_unresolved_sites(&unresolved);
        for (source_file_id, site_index, site) in restored {
            self.add_dependency_file(source_file_id, target_file_id, site.kind);
            self.resolved_sites_by_target
                .entry(target_file_id)
                .or_default()
                .push(DependencySiteLocation {
                    source_file_id,
                    site_index,
                });
        }
    }

    fn transition_target_sites_to_unresolved(&mut self, target_file_id: FileId) {
        let Some(mut locations) = self.resolved_sites_by_target.remove(&target_file_id) else {
            return;
        };
        locations.sort_unstable();
        #[cfg(test)]
        let mut site_visits = 0;
        let dependency_sites = &mut self.dependency_sites;
        let unresolved_dependents_by_path_key = &mut self.unresolved_dependents_by_path_key;
        let mut flipped = Vec::new();
        for location in locations {
            #[cfg(test)]
            {
                site_visits += 1;
            }
            let Some(site) = dependency_sites
                .get_mut(&location.source_file_id)
                .and_then(|sites| sites.get_mut(location.site_index))
                .filter(|site| site.target_file_id == Some(target_file_id))
            else {
                continue;
            };
            site.target_file_id = None;
            derivation::note_write(|| FactKey::Dependency(location.source_file_id));
            Self::index_unresolved_site(unresolved_dependents_by_path_key, site);
            flipped.push((location, site.clone()));
        }
        if !flipped.is_empty() {
            self.unresolved_by_removal.insert(target_file_id, flipped);
        }
        #[cfg(test)]
        {
            self.target_transition_site_visits += site_visits;
        }
    }

    #[cfg(test)]
    fn target_transition_site_visits(&self) -> usize {
        self.target_transition_site_visits
    }

    pub fn get_file_dependencies<'a>(&'a self) -> FileDependencyRelation<'a> {
        FileDependencyRelation::new(&self.dependencies)
    }

    pub(crate) fn fact_fingerprint(&self, key: &FactKey) -> Fingerprint {
        if let FactKey::LoadSites(file_id) = key {
            return derivation::fingerprint_opt(self.derived_sites.get(file_id));
        }
        let FactKey::Dependency(file_id) = key else {
            debug_assert!(false, "{key:?} is not a dependency fact");
            return derivation::ABSENT;
        };
        let dependencies = self.dependencies.get(file_id).map(|dependencies| {
            let mut dependencies = dependencies.iter().copied().collect::<Vec<_>>();
            dependencies.sort_unstable();
            dependencies
        });
        let kinds = self.dependency_kinds.get(file_id).map(|kinds| {
            let mut kinds = kinds
                .iter()
                .map(|(dependency_id, kinds)| {
                    let mut kinds = kinds.iter().map(|kind| *kind as u8).collect::<Vec<_>>();
                    kinds.sort_unstable();
                    (*dependency_id, kinds)
                })
                .collect::<Vec<_>>();
            kinds.sort_unstable();
            kinds
        });
        let sites = self.dependency_sites.get(file_id);
        if dependencies.is_none() && kinds.is_none() && sites.is_none() {
            return derivation::ABSENT;
        }
        derivation::fingerprint_of(&(dependencies, kinds, sites))
    }
}

impl LuaIndex for LuaDependencyIndex {
    fn remove(&mut self, file_id: FileId) {
        derivation::note_write(|| FactKey::Dependency(file_id));
        self.derived_sites.remove(&file_id);
        if let Some(sites) = self.dependency_sites.remove(&file_id) {
            self.unindex_source_sites(file_id, &sites);
        }
        self.remove_source_dependency_edges(file_id);
        self.transition_target_sites_to_unresolved(file_id);
        self.remove_incoming_dependency_edges(file_id);
    }

    fn remove_files(&mut self, file_ids: &[FileId]) {
        let mut file_ids = file_ids.to_vec();
        file_ids.sort_unstable();
        file_ids.dedup();
        for file_id in file_ids {
            self.remove(file_id);
        }
    }

    fn clear(&mut self) {
        if derivation::recording() {
            for file_id in self
                .dependencies
                .keys()
                .chain(self.dependency_kinds.keys())
                .chain(self.dependency_sites.keys())
            {
                derivation::note_write(|| FactKey::Dependency(*file_id));
            }
        }
        self.dependencies.clear();
        self.dependency_kinds.clear();
        self.dependency_callers_by_target.clear();
        self.dependency_sites.clear();
        self.resolved_sites_by_target.clear();
        self.unresolved_dependents_by_path_key.clear();
        self.unresolved_by_removal.clear();
        self.derived_sites.clear();
        #[cfg(test)]
        {
            self.target_transition_site_visits = 0;
        }
    }
}

#[cfg(test)]
mod tests {
    use rowan::{TextRange, TextSize};

    use super::{LuaDependencyIndex, LuaDependencyKind, LuaDependencySite};
    use crate::{FileId, db_index::LuaIndex};

    fn site(
        source_file_id: FileId,
        target_file_id: Option<FileId>,
        kind: LuaDependencyKind,
        path: &str,
        start: u32,
        end: u32,
    ) -> LuaDependencySite {
        LuaDependencySite {
            source_file_id,
            target_file_id,
            path_origin: None,
            kind,
            realms: None,
            returns_result: true,
            path: Some(path.to_string()),
            path_keys: vec![path.to_string()],
            original_expr: format!("include(\"{path}\")"),
            call_range: TextRange::new(TextSize::new(start), TextSize::new(end)),
            range: TextRange::new(TextSize::new(start), TextSize::new(end)),
        }
    }

    #[test]
    fn batch_removal_preserves_surviving_dependency_edges() {
        let removed = FileId::new(1);
        let other_removed = FileId::new(2);
        let surviving = FileId::new(3);
        let external = FileId::new(4);
        let mut index = LuaDependencyIndex::new();
        index.add_required_file(surviving, removed);
        index.add_required_file(surviving, external);
        index.add_required_file(removed, external);
        index.add_dependency_site(LuaDependencySite {
            source_file_id: surviving,
            target_file_id: Some(removed),
            path_origin: None,
            kind: LuaDependencyKind::Include,
            realms: None,
            returns_result: true,
            path: Some("removed.lua".to_string()),
            path_keys: vec!["removed.lua".to_string()],
            original_expr: "include(\"removed\")".to_string(),
            call_range: TextRange::new(TextSize::new(0), TextSize::new(1)),
            range: TextRange::new(TextSize::new(0), TextSize::new(1)),
        });

        index.remove_files(&[other_removed, removed, other_removed]);

        assert_eq!(index.get_required_files(&surviving).unwrap().len(), 1);
        assert!(
            index
                .get_required_files(&surviving)
                .unwrap()
                .contains(&external)
        );
        assert!(index.get_required_files(&removed).is_none());
        assert_eq!(
            index.get_dependency_sites(&surviving).unwrap()[0].target_file_id,
            None
        );
        assert_eq!(
            index.collect_unresolved_path_dependents(["removed.lua".to_string()]),
            vec![surviving]
        );
    }

    #[test]
    fn unresolved_path_dependents_are_collected_deterministically() {
        let first = FileId::new(1);
        let second = FileId::new(2);
        let resolved = FileId::new(3);
        let target = FileId::new(4);
        let mut index = LuaDependencyIndex::new();
        let site = |source_file_id, target_file_id, path: Option<&str>| LuaDependencySite {
            source_file_id,
            target_file_id,
            path_origin: None,
            kind: LuaDependencyKind::Include,
            realms: None,
            returns_result: true,
            path: path.map(str::to_string),
            path_keys: path.into_iter().map(str::to_string).collect(),
            original_expr: "include(...)".to_string(),
            call_range: TextRange::new(TextSize::new(0), TextSize::new(1)),
            range: TextRange::new(TextSize::new(0), TextSize::new(1)),
        };
        index.add_dependency_site(site(second, None, Some("target.lua")));
        index.add_dependency_site(site(first, None, Some("target.lua")));
        index.add_dependency_site(site(resolved, Some(target), Some("target.lua")));
        index.add_dependency_site(site(FileId::new(5), None, Some("other.lua")));
        index.add_dependency_site(site(FileId::new(6), None, None));

        assert_eq!(
            index.collect_unresolved_path_dependents(["target.lua".to_string()]),
            vec![first, second]
        );
    }

    #[test]
    fn unresolved_reverse_index_tracks_add_update_remove_and_clear() {
        let source = FileId::new(1);
        let target = FileId::new(2);
        let site = |target_file_id, path: &str| LuaDependencySite {
            source_file_id: source,
            target_file_id,
            path_origin: None,
            kind: LuaDependencyKind::Include,
            realms: None,
            returns_result: true,
            path: Some(path.to_string()),
            path_keys: vec![path.to_string()],
            original_expr: "include(...)".to_string(),
            call_range: TextRange::new(TextSize::new(0), TextSize::new(1)),
            range: TextRange::new(TextSize::new(0), TextSize::new(1)),
        };
        let lookup = |index: &LuaDependencyIndex, path: &str| {
            index.collect_unresolved_path_dependents([path.to_string()])
        };

        let mut index = LuaDependencyIndex::new();
        index.add_dependency_site(site(None, "old.lua"));
        assert_eq!(lookup(&index, "old.lua"), vec![source]);

        index.remove(source);
        index.add_dependency_site(site(None, "new.lua"));
        assert!(lookup(&index, "old.lua").is_empty());
        assert_eq!(lookup(&index, "new.lua"), vec![source]);

        index.remove(source);
        index.add_dependency_site(site(Some(target), "resolved.lua"));
        assert!(lookup(&index, "resolved.lua").is_empty());
        index.remove(target);
        assert_eq!(lookup(&index, "resolved.lua"), vec![source]);

        index.clear();
        assert!(lookup(&index, "resolved.lua").is_empty());
    }

    #[test]
    fn unresolved_reverse_lookup_does_not_visit_unrelated_sites() {
        let mut index = LuaDependencyIndex::new();
        for id in 0..2_000 {
            let path = format!("unrelated/{id}.lua");
            index.add_dependency_site(LuaDependencySite {
                source_file_id: FileId::new(id),
                target_file_id: None,
                path_origin: None,
                kind: LuaDependencyKind::Include,
                realms: None,
                returns_result: true,
                path: Some(path.clone()),
                path_keys: vec![path],
                original_expr: "include(...)".to_string(),
                call_range: TextRange::new(TextSize::new(0), TextSize::new(1)),
                range: TextRange::new(TextSize::new(0), TextSize::new(1)),
            });
        }
        let matched = FileId::new(2_001);
        index.add_dependency_site(LuaDependencySite {
            source_file_id: matched,
            target_file_id: None,
            path_origin: None,
            kind: LuaDependencyKind::Include,
            realms: None,
            returns_result: true,
            path: Some("target.lua".to_string()),
            path_keys: vec!["target.lua".to_string()],
            original_expr: "include(...)".to_string(),
            call_range: TextRange::new(TextSize::new(0), TextSize::new(1)),
            range: TextRange::new(TextSize::new(0), TextSize::new(1)),
        });

        assert_eq!(
            index.collect_unresolved_path_dependents(["target.lua".to_string()]),
            vec![matched]
        );
    }

    #[test]
    fn a_derived_site_whose_target_was_removed_is_taken_back_with_its_derivation() {
        use crate::db_index::derivation::{self, DerivationId, DerivationKind};
        let source = FileId::new(1);
        let target = FileId::new(2);
        let mut index = LuaDependencyIndex::new();
        let _recording = derivation::begin(DerivationId::workspace(DerivationKind::GmodLoad));
        index.add_dependency_site(LuaDependencySite {
            source_file_id: source,
            target_file_id: Some(target),
            path_origin: None,
            kind: LuaDependencyKind::Include,
            realms: None,
            returns_result: true,
            path: Some("target.lua".to_string()),
            path_keys: vec!["target.lua".to_string()],
            original_expr: "MyInclude(\"target.lua\")".to_string(),
            call_range: TextRange::new(TextSize::new(0), TextSize::new(1)),
            range: TextRange::new(TextSize::new(0), TextSize::new(1)),
        });
        derivation::end();

        index.remove(target);
        index.reset_derived_sites(source);

        assert_eq!(index.get_dependency_sites(&source), None);
    }

    #[test]
    fn resolved_target_removal_visits_only_reverse_indexed_sites() {
        let mut index = LuaDependencyIndex::new();
        let range = TextRange::new(TextSize::new(0), TextSize::new(1));
        for id in 0..2_000 {
            let path = format!("unrelated/{id}.lua");
            index.add_dependency_site(LuaDependencySite {
                source_file_id: FileId::new(id),
                target_file_id: Some(FileId::new(10_000 + id)),
                path_origin: None,
                kind: LuaDependencyKind::Include,
                realms: None,
                returns_result: true,
                path: Some(path.clone()),
                path_keys: vec![path],
                original_expr: "include(...)".to_string(),
                call_range: range,
                range,
            });
        }

        let matched_source = FileId::new(2_001);
        let matched_target = FileId::new(12_001);
        index.add_dependency_site(LuaDependencySite {
            source_file_id: matched_source,
            target_file_id: Some(matched_target),
            path_origin: None,
            kind: LuaDependencyKind::CompileFile,
            realms: None,
            returns_result: true,
            path: Some("target.lua".to_string()),
            path_keys: vec!["target.lua".to_string()],
            original_expr: "CompileFile(... )()".to_string(),
            call_range: range,
            range,
        });

        index.remove(matched_target);

        assert_eq!(index.target_transition_site_visits(), 1);
        assert_eq!(
            index.get_dependency_sites(&matched_source).unwrap()[0].target_file_id,
            None
        );
        assert_eq!(
            index.get_dependency_sites(&FileId::new(1_999)).unwrap()[0].target_file_id,
            Some(FileId::new(11_999))
        );
    }

    /// A load call a config classifies as require-like records two sites at
    /// one range: the declaration walk's `Require` site, which module
    /// resolution leaves unresolved, beside the annotated `Include` site.
    /// Re-indexing the target must restore only the site its removal flipped.
    #[test]
    fn relink_restores_only_the_sites_the_removal_flipped() {
        let source = FileId::new(1);
        let target = FileId::new(2);
        let mut index = LuaDependencyIndex::new();
        index.add_dependency_site(site(
            source,
            None,
            LuaDependencyKind::Require,
            "sh_init.lua",
            8,
            21,
        ));
        index.add_dependency_site(site(
            source,
            Some(target),
            LuaDependencyKind::Include,
            "sh_init.lua",
            8,
            21,
        ));

        index.remove(target);
        index.relink_unresolved_target(target);

        let sites = index.get_dependency_sites(&source).unwrap();
        assert_eq!(sites[0].target_file_id, None);
        assert_eq!(sites[1].target_file_id, Some(target));
        assert_eq!(index.get_sites_loading(target).count(), 1);
        assert_eq!(
            index.collect_unresolved_path_dependents(["sh_init.lua".to_string()]),
            vec![source]
        );
    }

    #[test]
    fn relink_restores_each_flipped_site_sharing_a_path() {
        let source = FileId::new(1);
        let target = FileId::new(2);
        let mut index = LuaDependencyIndex::new();
        index.add_dependency_site(site(
            source,
            Some(target),
            LuaDependencyKind::Include,
            "sh_init.lua",
            8,
            21,
        ));
        index.add_dependency_site(site(
            source,
            Some(target),
            LuaDependencyKind::Include,
            "sh_init.lua",
            30,
            43,
        ));

        index.remove(target);
        index.relink_unresolved_target(target);

        let sites = index.get_dependency_sites(&source).unwrap();
        assert_eq!(sites[0].target_file_id, Some(target));
        assert_eq!(sites[1].target_file_id, Some(target));
        assert_eq!(index.get_sites_loading(target).count(), 2);
        assert!(
            index
                .collect_unresolved_path_dependents(["sh_init.lua".to_string()])
                .is_empty()
        );
    }

    /// A source re-indexed while the target is away builds its own sites;
    /// relink must not resolve them by the path the removed sites named.
    #[test]
    fn relink_ignores_sites_a_source_reindex_created_after_the_removal() {
        let source = FileId::new(1);
        let target = FileId::new(2);
        let mut index = LuaDependencyIndex::new();
        index.add_dependency_site(site(
            source,
            None,
            LuaDependencyKind::Require,
            "sh_init.lua",
            8,
            21,
        ));
        index.add_dependency_site(site(
            source,
            Some(target),
            LuaDependencyKind::Include,
            "sh_init.lua",
            8,
            21,
        ));

        index.remove(target);
        index.remove(source);
        index.add_dependency_site(site(
            source,
            None,
            LuaDependencyKind::Require,
            "sh_init.lua",
            18,
            31,
        ));
        index.add_dependency_site(site(
            source,
            None,
            LuaDependencyKind::Include,
            "sh_init.lua",
            18,
            31,
        ));

        index.relink_unresolved_target(target);

        let sites = index.get_dependency_sites(&source).unwrap();
        assert_eq!(sites[0].target_file_id, None);
        assert_eq!(sites[1].target_file_id, None);
    }

    /// Two scans can record one call as sites distinct only by their target.
    /// Relink restores the flipped one at its own position, not the first
    /// site sharing its identity.
    #[test]
    fn relink_restores_a_flipped_duplicate_at_its_own_position() {
        let source = FileId::new(1);
        let target = FileId::new(2);
        let mut index = LuaDependencyIndex::new();
        index.add_dependency_site(site(
            source,
            None,
            LuaDependencyKind::Include,
            "sh_init.lua",
            8,
            21,
        ));
        index.add_dependency_site(site(
            source,
            Some(target),
            LuaDependencyKind::Include,
            "sh_init.lua",
            8,
            21,
        ));

        index.remove(target);
        index.relink_unresolved_target(target);

        let sites = index.get_dependency_sites(&source).unwrap();
        assert_eq!(sites[0].target_file_id, None);
        assert_eq!(sites[1].target_file_id, Some(target));
    }
}

crate::db_index::cow_shards::task_fork_fields!(LuaDependencyIndex {
    dependencies,
    dependency_kinds,
    dependency_callers_by_target => |current, frozen, fork| {
        crate::db_index::cow_shards::merge_map(current, frozen, fork, crate::db_index::cow_shards::merge_set)
    },
    dependency_sites,
    resolved_sites_by_target => crate::db_index::cow_shards::merge_list,
    unresolved_dependents_by_path_key => crate::db_index::cow_shards::merge_set,
    unresolved_by_removal,
    derived_sites,
    #[cfg(test)]
    target_transition_site_visits,
});
