//! The workspace call roles and net-helper registry, folded from every file's
//! helper scan and kept per contributing file, so a re-scanned file moves only
//! the entries it contributes to.

use std::sync::Arc;

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::*;
use crate::db_index::SiteList;
use crate::db_index::cow_shards::{CowShards, ShardKey};
use crate::db_index::derivation::{self, CallRoleKey, Fingerprint};

/// Where a file's contributions rank: files merge in `Vfs::file_order_key`
/// order (load tier first, then root and relative path), so where workspaces
/// sit on disk never flips library-vs-workspace precedence.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct FileRank(Arc<(Arc<str>, u32)>);

impl FileRank {
    fn of(db: &DbIndex, file_id: FileId) -> Self {
        Self(Arc::new((
            db.get_vfs().file_order_key(&file_id),
            file_id.id,
        )))
    }

    /// Whether `file_id` still ranks as `self`: its order key is unchanged.
    fn holds(&self, db: &DbIndex, file_id: &FileId) -> bool {
        let key = db.get_vfs().file_order_key(file_id);
        Arc::ptr_eq(&key, &self.0.0) || key == self.0.0
    }
}

/// Where a helper definition ranks among those naming the same entry: by
/// file, then by body position, global name and signature position.
type DefinitionRank<'a> = (&'a FileRank, TextSize, &'a str, TextSize);

/// A helper body.
type Target = (FileId, LuaSyntaxId);

/// The file whose scan holds a helper definition, and where in it.
type DefinitionSite = (FileId, u32);

/// Every file's contributions, by the entry they contribute to.
#[derive(Default, Clone)]
struct Contributions {
    files: CowShards<FileId, (Arc<FileHelperScan>, Fingerprint, FileRank)>,
    paths: CowShards<String, Vec<(FileRank, FileId)>>,
    net_ops: HashMap<(SmolStr, NetOpDirection), Vec<(FileRank, FileId)>>,
    globals: CowShards<GlobalId, SiteList<DefinitionSite>>,
    /// Global functions by the method name their path ends in.
    methods: CowShards<SmolStr, SiteList<DefinitionSite>>,
    /// Functions stored on a local table, by member name: a method name's
    /// fallback when no global function ends in it.
    local_methods: CowShards<SmolStr, SiteList<DefinitionSite>>,
    signatures: CowShards<LuaSignatureId, SiteList<DefinitionSite>>,
    forwarded_call_files: HashSet<FileId>,
    class_loader_files: HashSet<FileId>,
}

impl AnnotatedGmodGlobalCallRoleMap {
    /// Files `path` under its method name while it has roles, and takes it out
    /// when it has none.
    fn set_receiver_path(&mut self, path: &str) {
        let Some(name) = method_name(path) else {
            return;
        };
        if self.roles_by_path.contains_key(path) {
            self.receiver_paths
                .entry(name)
                .or_default()
                .insert(path.to_string());
        } else if let Some(paths) = self.receiver_paths.get_mut(&name) {
            paths.remove(path);
            if paths.is_empty() {
                self.receiver_paths.remove(&name);
            }
        }
    }
}

/// The entries a fold step may have moved.
#[derive(Default)]
struct Touched {
    paths: HashSet<String>,
    net_ops: HashSet<(SmolStr, NetOpDirection)>,
    globals: HashSet<GlobalId>,
    methods: HashSet<SmolStr>,
    signatures: HashSet<LuaSignatureId>,
    /// Whether a file's forwarded calls moved.
    forwarded_calls: bool,
    /// Whether a file's class loader specs or slot getters moved.
    class_loaders: bool,
}

impl Touched {
    fn keys(&self) -> Vec<CallRoleKey> {
        let paths = self
            .paths
            .iter()
            .map(|path| CallRoleKey::Path(SmolStr::new(path)));
        let receiver_methods = self
            .paths
            .iter()
            .filter_map(|path| method_name(path).map(CallRoleKey::ReceiverMethod))
            .collect::<HashSet<_>>()
            .into_iter();
        let globals = self.globals.iter().cloned().map(CallRoleKey::Global);
        let methods = self.methods.iter().cloned().map(CallRoleKey::Method);
        let signatures = self.signatures.iter().copied().map(CallRoleKey::Signature);
        let mut keys = paths
            .chain(receiver_methods)
            .chain(globals)
            .chain(methods)
            .chain(signatures)
            .collect::<Vec<_>>();
        keys.sort_by(|a, b| key_order(a).cmp(&key_order(b)));
        keys
    }
}

/// A total order over call-role keys, so their writes do not follow hash order.
fn key_order(key: &CallRoleKey) -> (u8, &str, Option<(FileId, TextSize)>) {
    match key {
        CallRoleKey::Path(path) => (0, path.as_str(), None),
        CallRoleKey::ReceiverMethod(method) => (1, method.as_str(), None),
        CallRoleKey::Global(global_id) => (2, global_id.get_name(), None),
        CallRoleKey::Method(method) => (3, method.as_str(), None),
        CallRoleKey::Signature(signature_id) => (
            4,
            "",
            Some((signature_id.get_file_id(), signature_id.get_position())),
        ),
        CallRoleKey::ClassLoader(path) => (5, path.as_str(), None),
    }
}

/// The method name a global function path ends in, if it names a method.
pub(super) fn method_name(path: &str) -> Option<SmolStr> {
    let (_, method) = glua_parser::split_last_path_segment(path)?;
    Some(
        glua_parser::path_segment_string_key(method)
            .map_or_else(|| SmolStr::new(method), SmolStr::from),
    )
}

impl Contributions {
    fn add(
        &mut self,
        file_id: FileId,
        scan: Arc<FileHelperScan>,
        fingerprint: Fingerprint,
        rank: FileRank,
        touched: &mut Touched,
    ) {
        let role_map = &scan.role_map;
        if !scan.forwarded_calls.is_empty() {
            touched.forwarded_calls = true;
            self.forwarded_call_files.insert(file_id);
        }
        if !scan.class_loader_specs.is_empty() || !scan.slot_getters.is_empty() {
            touched.class_loaders = true;
            self.class_loader_files.insert(file_id);
        }
        for path in role_map.roles_by_path.keys() {
            self.paths
                .entry(path.clone())
                .or_default()
                .push((rank.clone(), file_id));
            touched.paths.insert(path.clone());
        }
        for key in role_map.canonical_net_ops.keys() {
            self.net_ops
                .entry(key.clone())
                .or_default()
                .push((rank.clone(), file_id));
            touched.net_ops.insert(key.clone());
        }
        for (at, (signature_id, _, _, global_id, local_member)) in (0..).zip(&scan.definitions) {
            let definition = (file_id, at);
            self.signatures
                .entry(*signature_id)
                .or_default()
                .push(definition);
            touched.signatures.insert(*signature_id);
            let method = match global_id {
                Some(global_id) => {
                    method_name(global_id.get_name()).map(|name| (&mut self.methods, name))
                }
                None => local_member
                    .clone()
                    .map(|name| (&mut self.local_methods, name)),
            };
            if let Some((methods, method)) = method {
                methods.entry(method.clone()).or_default().push(definition);
                touched.methods.insert(method);
            }
            let Some(global_id) = global_id else {
                continue;
            };
            self.globals
                .entry(global_id.clone())
                .or_default()
                .push(definition);
            touched.globals.insert(global_id.clone());
        }
        self.files.insert(file_id, (scan, fingerprint, rank));
    }

    fn remove(&mut self, file_id: FileId, touched: &mut Touched) {
        let Some((scan, ..)) = self.files.remove(&file_id) else {
            return;
        };
        fn retract<K: ShardKey + Clone>(
            map: &mut CowShards<K, SiteList<DefinitionSite>>,
            key: &K,
            file_id: FileId,
        ) {
            if let Some(contributors) = map.get_mut(key) {
                contributors.retain(|(file, _)| *file != file_id);
                if contributors.is_empty() {
                    map.remove(key);
                }
            }
        }
        let role_map = &scan.role_map;
        if !scan.forwarded_calls.is_empty() {
            touched.forwarded_calls = true;
            self.forwarded_call_files.remove(&file_id);
        }
        if !scan.class_loader_specs.is_empty() || !scan.slot_getters.is_empty() {
            touched.class_loaders = true;
            self.class_loader_files.remove(&file_id);
        }
        for path in role_map.roles_by_path.keys() {
            if let Some(contributors) = self.paths.get_mut(path) {
                contributors.retain(|(_, file)| *file != file_id);
                if contributors.is_empty() {
                    self.paths.remove(path);
                }
            }
            touched.paths.insert(path.clone());
        }
        for key in role_map.canonical_net_ops.keys() {
            if let Some(contributors) = self.net_ops.get_mut(key) {
                contributors.retain(|(_, file)| *file != file_id);
                if contributors.is_empty() {
                    self.net_ops.remove(key);
                }
            }
            touched.net_ops.insert(key.clone());
        }
        for (signature_id, _, _, global_id, local_member) in &scan.definitions {
            retract(&mut self.signatures, signature_id, file_id);
            touched.signatures.insert(*signature_id);
            let method = match global_id {
                Some(global_id) => {
                    method_name(global_id.get_name()).map(|name| (&mut self.methods, name))
                }
                None => local_member
                    .clone()
                    .map(|name| (&mut self.local_methods, name)),
            };
            if let Some((methods, method)) = method {
                retract(methods, &method, file_id);
                touched.methods.insert(method);
            }
            let Some(global_id) = global_id else {
                continue;
            };
            retract(&mut self.globals, global_id, file_id);
            touched.globals.insert(global_id.clone());
        }
    }

    /// The scan of the file that wins `path`.
    fn path_winner(&self, path: &str) -> Option<&FileHelperScan> {
        let (_, file_id) = self.paths.get(path)?.iter().min()?;
        self.files.get(file_id).map(|(scan, ..)| &**scan)
    }

    fn definition(&self, (file_id, at): DefinitionSite) -> Option<(DefinitionRank<'_>, Target)> {
        let (scan, _, rank) = self.files.get(&file_id)?;
        let (signature_id, body_file, syntax_id, global_id, _) =
            scan.definitions.get(at as usize)?;
        let rank = (
            rank,
            syntax_id.get_range().start(),
            global_id.as_ref().map_or("", |id| id.get_name()),
            signature_id.get_position(),
        );
        Some((rank, (*body_file, *syntax_id)))
    }

    fn first_definition(&self, sites: Option<&SiteList<DefinitionSite>>) -> Option<Target> {
        sites?
            .iter()
            .filter_map(|site| self.definition(*site))
            .min_by(|left, right| left.0.cmp(&right.0))
            .map(|(_, target)| target)
    }

    /// The canonical op `key` resolves to: the lowest rank, the first file on
    /// a tie.
    fn net_op_winner(
        &self,
        key: &(SmolStr, NetOpDirection),
    ) -> Option<&(CanonicalNetOpRank, crate::db_index::CanonicalNetOp)> {
        self.net_ops
            .get(key)?
            .iter()
            .filter_map(|(rank, file_id)| {
                let candidate = self
                    .files
                    .get(file_id)?
                    .0
                    .role_map
                    .canonical_net_ops
                    .get(key)?;
                Some(((&candidate.0, rank), candidate))
            })
            .min_by(|left, right| left.0.cmp(&right.0))
            .map(|(_, candidate)| candidate)
    }
}

/// The workspace call roles and net-helper registry, folded from every file's
/// helper scan.
#[derive(Default, Clone)]
pub(crate) struct GmodCallRoles {
    pub(super) registry: Arc<HelperRegistry>,
    pub(super) roles: Arc<AnnotatedGmodGlobalCallRoleMap>,
    class_loaders: Arc<HashMap<String, FileScopedClassLoaderSpec>>,
    slot_getters: Arc<HashMap<SmolStr, Vec<String>>>,
    contributions: Arc<Contributions>,
    /// The paths whose roles come from the calls their function forwards
    /// rather than from a file's own contribution.
    forwarded_paths: HashSet<String>,
    /// The sum of every entry's [`entry_term`], kept as entries move.
    entries_fingerprint: Fingerprint,
}

/// One entry's share of the call roles' fingerprint.
fn entry_term(key: &CallRoleKey, fingerprint: Fingerprint) -> Fingerprint {
    if fingerprint == derivation::ABSENT {
        0
    } else {
        derivation::fingerprint_of(&(key, fingerprint))
    }
}

/// What a fold step moved besides the call-role entries.
pub(super) struct CallRoleChanges {
    /// The entries that may have moved.
    pub keys: Vec<CallRoleKey>,
    /// Whether a net-op role or canonical op may have moved.
    pub net_ops: bool,
}

impl GmodCallRoles {
    /// Folds in the current helper scan of every file, re-folding only the
    /// files whose scan differs or that moved since the last step. An equal
    /// scan stored anew takes the folded one's place, so later steps tell it
    /// unchanged by its pointer.
    pub(super) fn fold(&mut self, db: &DbIndex) -> CallRoleChanges {
        let scans = db
            .helper_scan_files()
            .into_iter()
            .filter_map(|file_id| {
                let (scan, fingerprint) =
                    db.get_helper_scan_with_fingerprint::<FileHelperScan>(file_id)?;
                Some((file_id, scan, fingerprint))
            })
            .collect::<Vec<_>>();
        let mut replaced = Vec::new();
        let mut rebind = Vec::new();
        for (file_id, (folded, folded_fingerprint, rank)) in self.contributions.files.iter() {
            let Ok(at) = scans.binary_search_by_key(file_id, |(file_id, ..)| *file_id) else {
                replaced.push(*file_id);
                continue;
            };
            let (_, scan, fingerprint) = &scans[at];
            if !rank.holds(db, file_id) {
                replaced.push(*file_id);
            } else if Arc::ptr_eq(scan, folded) {
                continue;
            } else if fingerprint == folded_fingerprint && **scan == **folded {
                rebind.push((*file_id, Arc::clone(scan)));
            } else {
                replaced.push(*file_id);
            }
        }
        let has_added = scans
            .iter()
            .any(|(file_id, ..)| !self.contributions.files.contains_key(file_id));
        if !rebind.is_empty() {
            let contributions = Arc::make_mut(&mut self.contributions);
            for (file_id, scan) in rebind {
                if let Some((folded, ..)) = contributions.files.get_mut(&file_id) {
                    *folded = scan;
                }
            }
        }
        if replaced.is_empty() && !has_added {
            return CallRoleChanges {
                net_ops: false,
                keys: Vec::new(),
            };
        }
        replaced.sort_unstable();
        let contributions = Arc::make_mut(&mut self.contributions);
        let mut touched = Touched::default();
        for file_id in replaced {
            contributions.remove(file_id, &mut touched);
        }
        for (file_id, scan, fingerprint) in scans {
            if !contributions.files.contains_key(&file_id) {
                let rank = FileRank::of(db, file_id);
                contributions.add(file_id, scan, fingerprint, rank, &mut touched);
            }
        }

        let net_ops = !touched.net_ops.is_empty() || !touched.paths.is_empty();
        let mut keys = self.apply_moving_fingerprint(touched.keys(), |roles| roles.apply(&touched));
        if touched.forwarded_calls || !touched.paths.is_empty() {
            let desired = self.derive_forwarded_roles();
            let moved = self.forwarded_changes(&desired);
            keys.extend(self.apply_moving_fingerprint(moved.keys(), |roles| {
                roles.apply_forwarded(&moved, &desired)
            }));
            keys.sort_by(|a, b| key_order(a).cmp(&key_order(b)));
            keys.dedup_by(|a, b| key_order(a) == key_order(b));
        }
        if touched.class_loaders {
            keys.extend(self.rebuild_class_loaders());
        }
        CallRoleChanges { net_ops, keys }
    }

    pub(super) fn class_loader(
        &self,
        path: &str,
    ) -> Option<(&FileScopedClassLoaderSpec, &[String])> {
        derivation::note_read(|| {
            derivation::FactKey::call_role(CallRoleKey::ClassLoader(SmolStr::new(path)))
        });
        self.class_loader_entry(path)
    }

    fn class_loader_entry(&self, path: &str) -> Option<(&FileScopedClassLoaderSpec, &[String])> {
        let spec = self.class_loaders.get(path)?;
        let getters = self
            .slot_getters
            .get(&spec.slot_name)
            .map(Vec::as_slice)
            .unwrap_or_default();
        Some((spec, getters))
    }

    fn rebuild_class_loaders(&mut self) -> Vec<CallRoleKey> {
        let mut files = self
            .contributions
            .class_loader_files
            .iter()
            .filter_map(|file_id| self.contributions.files.get(file_id))
            .collect::<Vec<_>>();
        files.sort_by(|left, right| left.2.cmp(&right.2));
        let mut loaders: HashMap<String, FileScopedClassLoaderSpec> = HashMap::default();
        let mut getters: HashMap<SmolStr, Vec<String>> = HashMap::default();
        for (scan, ..) in files {
            for spec in &scan.class_loader_specs {
                loaders
                    .entry(spec.wrapper_path.clone())
                    .or_insert_with(|| spec.clone());
            }
            for (getter_path, slot_name) in &scan.slot_getters {
                let entry = getters.entry(slot_name.clone()).or_default();
                if !entry.contains(getter_path) {
                    entry.push(getter_path.clone());
                }
            }
        }
        for paths in getters.values_mut() {
            paths.sort();
        }
        let mut paths = self
            .class_loaders
            .keys()
            .chain(loaders.keys())
            .collect::<Vec<_>>();
        paths.sort_unstable();
        paths.dedup();
        let keys = paths
            .into_iter()
            .map(|path| CallRoleKey::ClassLoader(SmolStr::new(path)))
            .collect();
        self.apply_moving_fingerprint(keys, |roles| {
            roles.class_loaders = Arc::new(loaders);
            roles.slot_getters = Arc::new(getters);
        })
    }

    /// Applies the changes to `keys`, keeping the sum of entry terms.
    /// Returns the keys the step may have moved.
    fn apply_moving_fingerprint(
        &mut self,
        keys: Vec<CallRoleKey>,
        apply: impl FnOnce(&mut Self),
    ) -> Vec<CallRoleKey> {
        let before = keys
            .iter()
            .map(|key| entry_term(key, self.unmapped_entry_fingerprint(key)))
            .fold(0, Fingerprint::wrapping_add);
        apply(self);
        let after = keys
            .iter()
            .map(|key| entry_term(key, self.unmapped_entry_fingerprint(key)))
            .fold(0, Fingerprint::wrapping_add);
        self.entries_fingerprint = self
            .entries_fingerprint
            .wrapping_sub(before)
            .wrapping_add(after);
        keys
    }

    /// The roles of every function that registers a panel by passing its
    /// parameters on, for the paths no file contributes roles for. Wrappers of
    /// wrappers settle round by round.
    fn derive_forwarded_roles(&self) -> HashMap<String, (AnnotatedGmodCallRoles, Fingerprint)> {
        let contributions = &*self.contributions;
        let mut files = contributions
            .forwarded_call_files
            .iter()
            .filter_map(|file_id| contributions.files.get(file_id))
            .collect::<Vec<_>>();
        files.sort_by(|left, right| left.2.cmp(&right.2));
        let forwarded_calls = files
            .iter()
            .flat_map(|(scan, ..)| scan.forwarded_calls.iter())
            .collect::<Vec<_>>();

        let mut derived: HashMap<String, AnnotatedGmodCallRoles> = HashMap::default();
        let callee_roles = |derived: &HashMap<String, AnnotatedGmodCallRoles>,
                            forward: &ForwardedCall| {
            let callee = forward
                .callee_path
                .strip_prefix("_G.")
                .unwrap_or(&forward.callee_path)
                .to_string();
            derived.get(&callee).cloned().or_else(|| {
                contributions
                    .path_winner(&callee)
                    .and_then(|_| self.roles.roles_by_path.get(&callee).cloned())
            })
        };
        loop {
            let mut grew = false;
            for forward in &forwarded_calls {
                let path = &forward.wrapper_path;
                if contributions.path_winner(path).is_some() {
                    continue;
                }
                let Some(inner) = callee_roles(&derived, forward) else {
                    continue;
                };
                if let Some(roles) = inner.forwarded_vgui_panel_registration(forward) {
                    match derived.get_mut(path) {
                        Some(existing) => grew |= existing.add_vgui_panel_registration(roles),
                        None => {
                            derived.insert(path.clone(), roles);
                            grew = true;
                        }
                    }
                }
                if let Some(roles) = inner.forwarded_load(forward) {
                    match derived.get_mut(path) {
                        Some(existing) => grew |= existing.add_loads(roles),
                        None => {
                            derived.insert(path.clone(), roles);
                            grew = true;
                        }
                    }
                }
            }
            if !grew {
                break;
            }
        }
        derived
            .into_iter()
            .map(|(path, roles)| {
                let fingerprint = derivation::fingerprint_of(&roles);
                (path, (roles, fingerprint))
            })
            .collect()
    }

    /// The paths whose forwarded roles differ from those in place.
    fn forwarded_changes(
        &self,
        desired: &HashMap<String, (AnnotatedGmodCallRoles, Fingerprint)>,
    ) -> Touched {
        let mut moved = Touched::default();
        for path in &self.forwarded_paths {
            if !desired.contains_key(path) {
                moved.paths.insert(path.clone());
            }
        }
        for (path, (_, fingerprint)) in desired {
            if self.roles.path_fingerprints.get(path) != Some(fingerprint) {
                moved.paths.insert(path.clone());
            }
        }
        moved
    }

    /// Puts the forwarded roles of the paths in `moved` in place, or takes the
    /// ones that no longer hold out, unless a file now contributes the path.
    fn apply_forwarded(
        &mut self,
        moved: &Touched,
        desired: &HashMap<String, (AnnotatedGmodCallRoles, Fingerprint)>,
    ) {
        let contributions = &*self.contributions;
        let roles = Arc::make_mut(&mut self.roles);
        for path in &moved.paths {
            match desired.get(path) {
                Some((path_roles, fingerprint)) => {
                    roles.roles_by_path.insert(path.clone(), path_roles.clone());
                    roles.path_fingerprints.insert(path.clone(), *fingerprint);
                    self.forwarded_paths.insert(path.clone());
                }
                None => {
                    if contributions.path_winner(path).is_none() {
                        roles.roles_by_path.remove(path);
                        roles.path_fingerprints.remove(path);
                    }
                    self.forwarded_paths.remove(path);
                }
            }
            roles.set_receiver_path(path);
        }
    }

    /// Re-picks the winner of every touched entry.
    fn apply(&mut self, touched: &Touched) {
        let contributions = &*self.contributions;
        if !touched.paths.is_empty() || !touched.net_ops.is_empty() {
            let roles = Arc::make_mut(&mut self.roles);
            for path in &touched.paths {
                match contributions.path_winner(path) {
                    Some(scan) => {
                        if let Some(path_roles) = scan.role_map.roles_by_path.get(path) {
                            roles.roles_by_path.insert(path.clone(), path_roles.clone());
                        }
                        match scan.role_map.path_fingerprints.get(path) {
                            Some(fingerprint) => {
                                roles.path_fingerprints.insert(path.clone(), *fingerprint);
                            }
                            None => {
                                roles.path_fingerprints.remove(path);
                            }
                        }
                    }
                    None => {
                        roles.roles_by_path.remove(path);
                        roles.path_fingerprints.remove(path);
                    }
                }
                roles.set_receiver_path(path);
            }
            for key in &touched.net_ops {
                match contributions.net_op_winner(key) {
                    Some(candidate) => {
                        roles
                            .canonical_net_ops
                            .insert(key.clone(), candidate.clone());
                    }
                    None => {
                        roles.canonical_net_ops.remove(key);
                    }
                }
            }
        }
        if !touched.globals.is_empty()
            || !touched.methods.is_empty()
            || !touched.signatures.is_empty()
        {
            let registry = Arc::make_mut(&mut self.registry);
            for global_id in &touched.globals {
                match contributions.first_definition(contributions.globals.get(global_id)) {
                    Some(target) => registry.globals.insert(global_id.clone(), target),
                    None => registry.globals.remove(global_id),
                };
            }
            for method in &touched.methods {
                let definitions = contributions
                    .methods
                    .get(method)
                    .or_else(|| contributions.local_methods.get(method));
                let target = match definitions.map(|sites| &**sites) {
                    Some([site]) => contributions.definition(*site),
                    _ => None,
                };
                match target {
                    Some((_, target)) => registry.methods.insert(method.clone(), target),
                    None => registry.methods.remove(method),
                };
            }
            for signature_id in &touched.signatures {
                match contributions.first_definition(contributions.signatures.get(signature_id)) {
                    Some(target) => registry.signatures.insert(*signature_id, target),
                    None => registry.signatures.remove(signature_id),
                };
            }
        }
    }

    fn unmapped_entry_fingerprint(&self, key: &CallRoleKey) -> Fingerprint {
        derivation::unmapped(|| derivation::CallRoles::entry_fingerprint(self, key))
    }
}

impl derivation::DerivedFact for GmodCallRoles {
    /// The sum of every entry's term; recomputed when edits are mapped back,
    /// since the kept sum names positions as they stand.
    fn fingerprint(&self) -> Fingerprint {
        if !derivation::mapping_back() {
            return self.entries_fingerprint;
        }
        derivation::CallRoles::entries(self)
            .iter()
            .map(|key| entry_term(key, derivation::CallRoles::entry_fingerprint(self, key)))
            .fold(0, Fingerprint::wrapping_add)
    }
}

impl derivation::CallRoles for GmodCallRoles {
    fn entries(&self) -> Vec<CallRoleKey> {
        let paths = self
            .roles
            .roles_by_path
            .keys()
            .map(|path| CallRoleKey::Path(SmolStr::new(path)));
        let receiver_methods = self
            .roles
            .receiver_paths
            .keys()
            .cloned()
            .map(CallRoleKey::ReceiverMethod);
        let globals = self
            .registry
            .globals
            .keys()
            .cloned()
            .map(CallRoleKey::Global);
        let methods = self
            .registry
            .methods
            .keys()
            .cloned()
            .map(CallRoleKey::Method);
        let signatures = self
            .registry
            .signatures
            .keys()
            .copied()
            .map(CallRoleKey::Signature);
        let loaders = self
            .class_loaders
            .keys()
            .map(|path| CallRoleKey::ClassLoader(SmolStr::new(path)));
        paths
            .chain(loaders)
            .chain(receiver_methods)
            .chain(globals)
            .chain(methods)
            .chain(signatures)
            .collect()
    }

    fn entry_fingerprint(&self, key: &CallRoleKey) -> Fingerprint {
        use derivation::fingerprint_opt;
        let site =
            |(file_id, syntax_id): &(FileId, LuaSyntaxId)| InFiled::new(*file_id, *syntax_id);
        match key {
            CallRoleKey::ClassLoader(path) => {
                fingerprint_opt(self.class_loader_entry(path).as_ref())
            }
            CallRoleKey::ReceiverMethod(name) => self
                .roles
                .receiver_paths
                .get(name)
                .map_or(derivation::ABSENT, |_| {
                    derivation::fingerprint_of(&self.roles.receiver_presence_value(name))
                }),
            CallRoleKey::Path(path) if !derivation::mapping_back() => self
                .roles
                .path_fingerprints
                .get(path.as_str())
                .copied()
                .unwrap_or(derivation::ABSENT),
            CallRoleKey::Path(path) => fingerprint_opt(self.roles.roles_by_path.get(path.as_str())),
            CallRoleKey::Global(global_id) => {
                fingerprint_opt(self.registry.globals.get(global_id).map(site).as_ref())
            }
            CallRoleKey::Method(name) => {
                fingerprint_opt(self.registry.methods.get(name).map(site).as_ref())
            }
            CallRoleKey::Signature(signature_id) => fingerprint_opt(
                self.registry
                    .signatures
                    .get(signature_id)
                    .map(site)
                    .as_ref(),
            ),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::VirtualWorkspace;

    /// Drops `file_id`'s scan and stores an equal one anew.
    fn store_scan_anew(db: &mut DbIndex, file_id: FileId) -> Arc<FileHelperScan> {
        let stored = |db: &DbIndex| {
            db.get_helper_scan_with_fingerprint::<FileHelperScan>(file_id)
                .unwrap()
        };
        let (before, _) = stored(db);
        let scan = compute_helper_scan(db, file_id);
        db.remove_helper_scan(file_id);
        apply_helper_scan(db, file_id, scan);
        let (after, _) = stored(db);
        assert!(!Arc::ptr_eq(&before, &after));
        assert!(*before == *after);
        after
    }

    #[test]
    fn an_equal_scan_stored_anew_moves_no_entry() {
        let mut ws = VirtualWorkspace::new();
        let kept = ws.def_file(
            "lua/autorun/sh_kept.lua",
            "function KeptHelper(name) net.Start(name) end\n",
        );
        let dropped = ws.def_file(
            "lua/autorun/sh_dropped.lua",
            "function DroppedHelper(name) net.Start(name) end\n",
        );
        let db = ws.get_db_mut();
        let mut roles = GmodCallRoles::default();
        assert!(!roles.fold(db).keys.is_empty());
        let global = |name: &str| CallRoleKey::Global(GlobalId::new(name));

        let stored = store_scan_anew(db, kept);
        assert!(roles.fold(db).keys.is_empty());
        let (folded, ..) = roles.contributions.files.get(&kept).unwrap();
        assert!(Arc::ptr_eq(folded, &stored));

        let stored = store_scan_anew(db, kept);
        db.remove_helper_scan(dropped);
        let keys = roles.fold(db).keys;
        assert!(keys.contains(&global("DroppedHelper")));
        assert!(!keys.contains(&global("KeptHelper")));
        let (folded, ..) = roles.contributions.files.get(&kept).unwrap();
        assert!(Arc::ptr_eq(folded, &stored));
    }
}
