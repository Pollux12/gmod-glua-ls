mod class_load_projection;

use class_load_projection::LoaderClassProjection;
pub(crate) use class_load_projection::{
    LoaderClassContribution, LoaderClassSelection, LoaderClassShape,
};

use crate::db_index::cow_shards::{CowCell, CowShards};
use crate::db_index::derivation::hash_local;
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use std::collections::BTreeMap;
use std::hash::{Hash, Hasher};
use std::sync::{Arc, OnceLock};

use glua_parser::LuaSyntaxId;
use rowan::{TextRange, TextSize};
use smol_str::SmolStr;

use super::{GmodLoadIndex, GmodLoadStatus, GmodStateMask, LuaIndex};
use crate::{
    FileId, InFiled, LuaDeclId, LuaMemberId,
    db_index::derivation::{self, FactKey, Fingerprint},
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum GmodRealm {
    Client,
    Server,
    Shared,
    Menu,
    Unknown,
}

impl GmodRealm {
    pub fn state_mask(self) -> GmodStateMask {
        GmodStateMask::from_realm(self)
    }

    pub fn is_compatible_with(self, other: Self) -> bool {
        self.state_mask().is_compatible_with(other.state_mask())
    }

    pub fn is_strictly_incompatible_with(self, other: Self) -> bool {
        self.state_mask()
            .is_strictly_incompatible_with(other.state_mask())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum GmodHookKind {
    Add,
    GamemodeMethod,
    Emit,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum GmodHookNameIssue {
    Empty,
    NonStringLiteral,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum GmodConVarKind {
    Server,
    Client,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum GmodTimerKind {
    Create,
    Simple,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GmodHookSiteMetadata {
    pub syntax_id: LuaSyntaxId,
    pub kind: GmodHookKind,
    pub hook_name: Option<String>,
    pub name_range: Option<TextRange>,
    pub name_issue: Option<GmodHookNameIssue>,
    pub callback_arg_idx: Option<usize>,
    pub callback_params: Vec<String>,
}

impl Hash for GmodHookSiteMetadata {
    fn hash<H: Hasher>(&self, state: &mut H) {
        let Self {
            syntax_id,
            kind,
            hook_name,
            name_range,
            name_issue,
            callback_arg_idx,
            callback_params,
        } = self;
        hash_local(syntax_id, state);
        kind.hash(state);
        hook_name.hash(state);
        hash_local(name_range, state);
        name_issue.hash(state);
        callback_arg_idx.hash(state);
        callback_params.hash(state);
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GmodNamedSiteMetadata {
    pub syntax_id: LuaSyntaxId,
    pub name: Option<String>,
    pub name_range: Option<TextRange>,
}

impl Hash for GmodNamedSiteMetadata {
    fn hash<H: Hasher>(&self, state: &mut H) {
        let Self {
            syntax_id,
            name,
            name_range,
        } = self;
        hash_local(syntax_id, state);
        name.hash(state);
        hash_local(name_range, state);
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct GmodCallbackSiteMetadata {
    pub syntax_id: Option<LuaSyntaxId>,
    pub callback_range: Option<TextRange>,
}

impl Hash for GmodCallbackSiteMetadata {
    fn hash<H: Hasher>(&self, state: &mut H) {
        let Self {
            syntax_id,
            callback_range,
        } = self;
        hash_local(syntax_id, state);
        hash_local(callback_range, state);
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GmodNetReceiveSiteMetadata {
    pub syntax_id: LuaSyntaxId,
    pub message_name: Option<String>,
    pub name_range: Option<TextRange>,
    pub callback: GmodCallbackSiteMetadata,
}

impl Hash for GmodNetReceiveSiteMetadata {
    fn hash<H: Hasher>(&self, state: &mut H) {
        let Self {
            syntax_id,
            message_name,
            name_range,
            callback,
        } = self;
        hash_local(syntax_id, state);
        message_name.hash(state);
        hash_local(name_range, state);
        callback.hash(state);
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GmodConcommandSiteMetadata {
    pub syntax_id: LuaSyntaxId,
    pub command_name: Option<String>,
    pub name_range: Option<TextRange>,
    pub callback: GmodCallbackSiteMetadata,
}

impl Hash for GmodConcommandSiteMetadata {
    fn hash<H: Hasher>(&self, state: &mut H) {
        let Self {
            syntax_id,
            command_name,
            name_range,
            callback,
        } = self;
        hash_local(syntax_id, state);
        command_name.hash(state);
        hash_local(name_range, state);
        callback.hash(state);
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GmodConVarSiteMetadata {
    pub syntax_id: LuaSyntaxId,
    pub kind: GmodConVarKind,
    pub convar_name: Option<String>,
    pub name_range: Option<TextRange>,
}

impl Hash for GmodConVarSiteMetadata {
    fn hash<H: Hasher>(&self, state: &mut H) {
        let Self {
            syntax_id,
            kind,
            convar_name,
            name_range,
        } = self;
        hash_local(syntax_id, state);
        kind.hash(state);
        convar_name.hash(state);
        hash_local(name_range, state);
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GmodTimerSiteMetadata {
    pub syntax_id: LuaSyntaxId,
    pub kind: GmodTimerKind,
    pub timer_name: Option<String>,
    pub name_range: Option<TextRange>,
    pub callback: GmodCallbackSiteMetadata,
}

impl Hash for GmodTimerSiteMetadata {
    fn hash<H: Hasher>(&self, state: &mut H) {
        let Self {
            syntax_id,
            kind,
            timer_name,
            name_range,
            callback,
        } = self;
        hash_local(syntax_id, state);
        kind.hash(state);
        timer_name.hash(state);
        hash_local(name_range, state);
        callback.hash(state);
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GmodRegistrySiteMetadata {
    pub syntax_id: LuaSyntaxId,
    pub domain: &'static str,
    pub definition: bool,
    pub name: String,
    pub name_range: TextRange,
}

impl Hash for GmodRegistrySiteMetadata {
    fn hash<H: Hasher>(&self, state: &mut H) {
        let Self {
            syntax_id,
            domain,
            definition,
            name,
            name_range,
        } = self;
        hash_local(syntax_id, state);
        domain.hash(state);
        definition.hash(state);
        name.hash(state);
        hash_local(name_range, state);
    }
}

/// Where a string registry's name is registered: the name's range and the
/// registering call.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GmodRegistryDefinition {
    pub spelling: SmolStr,
    pub file_id: FileId,
    pub name_range: TextRange,
    pub call: LuaSyntaxId,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Hash)]
pub struct GmodHookFileMetadata {
    pub sites: Vec<GmodHookSiteMetadata>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Hash)]
pub struct GmodSystemFileMetadata {
    pub net_add_string_calls: Vec<GmodNamedSiteMetadata>,
    pub net_start_calls: Vec<GmodNamedSiteMetadata>,
    pub net_receive_calls: Vec<GmodNetReceiveSiteMetadata>,
    pub concommand_add_calls: Vec<GmodConcommandSiteMetadata>,
    pub convar_create_calls: Vec<GmodConVarSiteMetadata>,
    pub timer_calls: Vec<GmodTimerSiteMetadata>,
    pub registry_sites: Vec<GmodRegistrySiteMetadata>,
}

#[derive(Debug, Default, Clone)]
pub struct GmodSystemAggregate {
    known_net_messages: HashSet<String>,
    net_registration_count: HashMap<String, usize>,
    concommand_registration_count: HashMap<String, usize>,
    convar_registration_count: HashMap<String, usize>,
    duplicate_registrations:
        HashMap<(GmodSystemRegistrationKind, String), Vec<GmodSystemRegistration>>,
    /// Every string registry's names by domain, sorted, with where each is
    /// registered.
    registry_definitions: HashMap<&'static str, BTreeMap<String, Vec<GmodRegistryDefinition>>>,
    registry_references: HashMap<&'static str, HashMap<String, Vec<InFiled<TextRange>>>>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum GmodSystemRegistrationKind {
    NetMessage,
    Concommand,
    Convar,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GmodSystemRegistration {
    pub kind: GmodSystemRegistrationKind,
    pub convar_kind: Option<GmodConVarKind>,
    pub name: String,
    pub file_id: FileId,
    pub name_range: TextRange,
}

/// Records a read of the registrations of `kind` under `name`.
fn note_system_read(kind: GmodSystemRegistrationKind, name: &str) {
    derivation::note_read(|| FactKey::GmodSystem(kind, name.into()));
}

/// Records writes of the `hook.Add` registrations `sites` make.
fn note_hook_add_writes(sites: &[GmodHookSiteMetadata]) {
    for site in sites {
        if site.kind == GmodHookKind::Add
            && site.callback_arg_idx.is_some()
            && let Some(name) = site.hook_name.as_deref()
        {
            derivation::note_write(|| FactKey::GmodHookAdds(name.into()));
        }
    }
}

/// Records writes of the registrations `metadata` makes.
fn note_system_writes(metadata: &GmodSystemFileMetadata) {
    let names = metadata
        .net_add_string_calls
        .iter()
        .map(|site| (GmodSystemRegistrationKind::NetMessage, site.name.as_deref()))
        .chain(metadata.concommand_add_calls.iter().map(|site| {
            (
                GmodSystemRegistrationKind::Concommand,
                site.command_name.as_deref(),
            )
        }))
        .chain(metadata.convar_create_calls.iter().map(|site| {
            (
                GmodSystemRegistrationKind::Convar,
                site.convar_name.as_deref(),
            )
        }));
    for (kind, name) in names {
        if let Some(name) = normalize_system_name(name) {
            derivation::note_write(|| FactKey::GmodSystem(kind, name.into()));
        }
    }
}

impl GmodSystemAggregate {
    /// The names registered in the string registry `domain`, sorted, with
    /// where each is registered.
    pub fn registry_definitions(
        &self,
        domain: &str,
    ) -> Option<&BTreeMap<String, Vec<GmodRegistryDefinition>>> {
        derivation::note_read(|| FactKey::GmodInferScan);
        self.registry_definitions.get(domain)
    }

    pub fn registry_references(
        &self,
        registry: &crate::GmodStringRegistry,
        name: &str,
    ) -> &[InFiled<TextRange>] {
        derivation::note_read(|| FactKey::GmodInferScan);
        self.registry_references
            .get(registry.domain)
            .and_then(|names| names.get(registry.key(name).as_ref()))
            .map_or(&[], Vec::as_slice)
    }

    fn add_registry_definition(
        &mut self,
        domain: &'static str,
        name: Option<&str>,
        file_id: FileId,
        name_range: Option<TextRange>,
        call: LuaSyntaxId,
    ) {
        if let (Some(name), Some(name_range), Some(registry)) = (
            normalize_system_name(name),
            name_range,
            crate::gmod_string_registry(domain),
        ) {
            self.registry_definitions
                .entry(domain)
                .or_default()
                .entry(registry.key(name).into_owned())
                .or_default()
                .push(GmodRegistryDefinition {
                    spelling: SmolStr::new(name),
                    file_id,
                    name_range,
                    call,
                });
        }
    }

    pub fn is_known_net_message(&self, name: &str) -> bool {
        note_system_read(GmodSystemRegistrationKind::NetMessage, name);
        self.known_net_messages.contains(name)
    }

    pub fn net_registration_count(&self, name: &str) -> usize {
        note_system_read(GmodSystemRegistrationKind::NetMessage, name);
        self.net_registration_count.get(name).copied().unwrap_or(0)
    }

    pub fn concommand_registration_count(&self, name: &str) -> usize {
        note_system_read(GmodSystemRegistrationKind::Concommand, name);
        self.concommand_registration_count
            .get(name)
            .copied()
            .unwrap_or(0)
    }

    pub fn convar_registration_count(&self, name: &str) -> usize {
        note_system_read(GmodSystemRegistrationKind::Convar, name);
        self.convar_registration_count
            .get(name)
            .copied()
            .unwrap_or(0)
    }

    /// The fingerprint of the registrations of `kind` under `name`.
    fn entry_fingerprint(&self, kind: GmodSystemRegistrationKind, name: &str) -> Fingerprint {
        let count = match kind {
            GmodSystemRegistrationKind::NetMessage => self.net_registration_count.get(name),
            GmodSystemRegistrationKind::Concommand => self.concommand_registration_count.get(name),
            GmodSystemRegistrationKind::Convar => self.convar_registration_count.get(name),
        };
        let registrations = self
            .duplicate_registrations
            .get(&(kind, name.to_string()))
            .map(|registrations| {
                registrations
                    .iter()
                    .map(|registration| {
                        (
                            registration.convar_kind,
                            InFiled::new(registration.file_id, registration.name_range),
                        )
                    })
                    .collect::<Vec<_>>()
            });
        if count.is_none() && registrations.is_none() {
            return derivation::ABSENT;
        }
        derivation::fingerprint_of(&(count, registrations))
    }

    pub fn convar_registrations(&self, name: &str) -> &[GmodSystemRegistration] {
        self.registrations(GmodSystemRegistrationKind::Convar, name)
    }

    fn add_registration(
        &mut self,
        kind: GmodSystemRegistrationKind,
        convar_kind: Option<GmodConVarKind>,
        name: &str,
        file_id: FileId,
        name_range: TextRange,
    ) {
        let registrations = self
            .duplicate_registrations
            .entry((kind, name.to_string()))
            .or_default();
        registrations.push(GmodSystemRegistration {
            kind,
            convar_kind,
            name: name.to_string(),
            file_id,
            name_range,
        });
        // Which registration a duplicate report calls the original is read off
        // this list, so it has to come from source position rather than from
        // the order the files happened to be analysed in.
        registrations
            .sort_by_key(|registration| (registration.file_id, registration.name_range.start()));
    }

    pub fn registrations(
        &self,
        kind: GmodSystemRegistrationKind,
        name: &str,
    ) -> &[GmodSystemRegistration] {
        note_system_read(kind, name);
        self.duplicate_registrations
            .get(&(kind, name.to_string()))
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }
}

/// A range within a file that has a narrowed realm (from `if CLIENT then` etc).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GmodRealmRange {
    pub range: TextRange,
    pub realm: GmodRealm,
}

impl Hash for GmodRealmRange {
    fn hash<H: Hasher>(&self, state: &mut H) {
        let Self { range, realm } = self;
        hash_local(range, state);
        realm.hash(state);
    }
}

/// A file's own realm evidence, before the workspace load graph combines it.
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash)]
pub struct GmodRealmInputs {
    pub branch_realm_ranges: Vec<GmodRealmRange>,
    pub annotation_realm: Option<GmodRealm>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct GmodRealmFileMetadata {
    pub inferred_realm: GmodRealm,
    pub load_realm: Option<GmodRealm>,
    pub load_status: Option<GmodLoadStatus>,
    pub load_state_mask: GmodStateMask,
    pub filename_hint: Option<GmodRealm>,
    pub dependency_hints: Vec<GmodRealm>,
    /// Realm set explicitly via `---@realm client|server|shared`.
    pub annotation_realm: Option<GmodRealm>,
    /// Block-level realm narrowing from `if CLIENT then`/`if SERVER then`.
    pub branch_realm_ranges: Vec<GmodRealmRange>,
}

impl Default for GmodRealmFileMetadata {
    fn default() -> Self {
        Self {
            inferred_realm: GmodRealm::Unknown,
            load_realm: None,
            load_status: None,
            load_state_mask: GmodStateMask::empty(),
            filename_hint: None,
            dependency_hints: Vec::new(),
            annotation_realm: None,
            branch_realm_ranges: Vec::new(),
        }
    }
}

/// Cached scoped class detection result and its configured semantic metadata.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct GmodScopedClassInfo {
    pub class_name: String,
    pub global_name: String,
    pub is_global_singleton: bool,
    pub aliases: Vec<String>,
    pub super_types: Vec<String>,
    /// The scope's `classNamePrefix` (if any), cached so downstream synthesis
    /// (e.g. parent-name alias for gamemodes) can strip it back off without a
    /// second path scan.
    pub class_name_prefix: Option<String>,
}

/// The target file's exact interpretation of a loaded class. Unlike
/// primary expression/decl type caches, only that target's GmodPre writes it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct LoaderClassBinding {
    pub(crate) class: crate::LuaTypeDeclId,
    pub(crate) slot: String,
    /// Where the file has put a value of its own in the slot, if it does: what
    /// starts there or later no longer sees the loaded class through it.
    pub(crate) replaced_at: Option<TextSize>,
    pub(crate) getter_calls: Vec<LuaSyntaxId>,
    /// Sorted identities of immutable locals holding this exact prototype.
    pub(crate) prototype_locals: Vec<LuaDeclId>,
}

impl Hash for LoaderClassBinding {
    fn hash<H: Hasher>(&self, state: &mut H) {
        let Self {
            class,
            slot,
            replaced_at,
            getter_calls,
            prototype_locals,
        } = self;
        class.hash(state);
        slot.hash(state);
        replaced_at.is_some().hash(state);
        if let Some(position) = replaced_at {
            hash_local(position, state);
        }
        getter_calls.len().hash(state);
        for syntax in getter_calls {
            hash_local(syntax, state);
        }
        prototype_locals.len().hash(state);
        for decl in prototype_locals {
            // The enclosing binding is already keyed by the file. Source
            // position identifies the local without hashing its workspace id.
            decl.position.hash(state);
        }
    }
}

/// Reverse index from hook name to that hook's `hook.Add` callback sites.
type HookAddsByName = HashMap<SmolStr, Vec<(FileId, LuaSyntaxId, usize)>>;

#[derive(Debug, Default, Clone)]
pub struct GmodInferIndex {
    hook_file_metadata: CowShards<FileId, GmodHookFileMetadata>,
    /// Fast per-file lookup for `GmodHookKind::Emit` sites that carry a
    /// literal hook name, populated only for files that have emit sites.
    hook_emit_sites: CowShards<FileId, HashMap<LuaSyntaxId, SmolStr>>,
    /// Reverse index from hook name -> sorted `hook.Add` callback sites.
    hook_adds_cache: OnceLock<Arc<HookAddsByName>>,
    system_file_metadata: CowShards<FileId, GmodSystemFileMetadata>,
    system_aggregate_cache: OnceLock<Arc<GmodSystemAggregate>>,
    realm_file_metadata: CowShards<FileId, GmodRealmFileMetadata>,
    /// Each file's own realm evidence: `if CLIENT`/`if SERVER` block ranges
    /// and its `---@realm` annotation. The workspace realm derivation reads
    /// these to produce `realm_file_metadata`.
    realm_inputs: CowShards<FileId, GmodRealmInputs>,
    gm_method_realm_annotations: CowShards<FileId, Vec<(String, GmodRealm)>>,
    /// Per-file `---@realm` ranges over function decls (sorted, O(log n) lookup).
    member_realm_ranges: CowShards<FileId, Vec<GmodRealmRange>>,
    /// Pre-indexed @fileparam annotations per file: (param_name_lowercase, type_text)
    fileparam_index: CowCell<HashMap<FileId, Vec<(String, String)>>>,
    /// Cached scoped class detection results, computed once during gmod_pre.
    scoped_class_info: CowCell<HashMap<FileId, GmodScopedClassInfo>>,
    /// Last published loader plans survive temporary source/target reindex.
    loader_class_projection: CowCell<LoaderClassProjection>,
    loader_class_bindings: CowShards<FileId, LoaderClassBinding>,
    /// Incremental multiset fingerprint of the hook sites, system sites and
    /// gamemode-method realm annotations of every file.
    scan_fingerprint: Fingerprint,
}

impl GmodInferIndex {
    pub fn new() -> Self {
        Self {
            hook_file_metadata: Default::default(),
            hook_emit_sites: Default::default(),
            hook_adds_cache: Default::default(),
            system_file_metadata: Default::default(),
            system_aggregate_cache: Default::default(),
            realm_file_metadata: Default::default(),
            realm_inputs: Default::default(),
            gm_method_realm_annotations: Default::default(),
            member_realm_ranges: Default::default(),
            fileparam_index: Default::default(),
            scoped_class_info: Default::default(),
            loader_class_projection: Default::default(),
            loader_class_bindings: Default::default(),
            scan_fingerprint: 0,
        }
    }

    pub(crate) fn fact_fingerprint(&self, key: &FactKey) -> Fingerprint {
        match key {
            FactKey::GmodLoaderClassPlan(file_id) => {
                derivation::fingerprint_opt(self.loader_class_projection.folded(*file_id))
            }
            FactKey::GmodLoaderBindings(file_id) => self
                .loader_class_bindings
                .get(file_id)
                .map(|binding| {
                    derivation::in_file(Some(*file_id), || derivation::fingerprint_of(binding))
                })
                .unwrap_or(derivation::ABSENT),
            FactKey::GmodInferFile(file_id) => {
                let slots = (
                    self.hook_file_metadata.get(file_id),
                    self.system_file_metadata.get(file_id),
                    self.realm_inputs.get(file_id),
                    self.gm_method_realm_annotations.get(file_id),
                    self.fileparam_index.get(file_id),
                    self.scoped_class_info.get(file_id),
                );
                if slots.0.is_none()
                    && slots.1.is_none()
                    && slots.2.is_none()
                    && slots.3.is_none()
                    && slots.4.is_none()
                    && slots.5.is_none()
                {
                    derivation::ABSENT
                } else {
                    derivation::fingerprint_of(&slots)
                }
            }
            FactKey::GmodRealm(file_id) => {
                derivation::fingerprint_opt(self.realm_file_metadata.get(file_id))
            }
            FactKey::GmodRealmInputs(file_id) => {
                derivation::fingerprint_opt(self.realm_inputs.get(file_id))
            }
            FactKey::GmodHookEmits(file_id) => {
                let Some(emits) = self.hook_emit_sites.get(file_id) else {
                    return derivation::ABSENT;
                };
                if emits.is_empty() {
                    return derivation::ABSENT;
                }
                derivation::in_file(Some(*file_id), || {
                    emits
                        .iter()
                        .fold(0u64, |sum, (syntax_id, name)| {
                            sum.wrapping_add(derivation::fingerprint_of(&(
                                derivation::Local(syntax_id),
                                name.as_str(),
                            )))
                        })
                        .max(1)
                })
            }
            FactKey::GmodHookAdds(name) => {
                let Some(adds) = self.get_hook_adds().get(name.as_str()) else {
                    return derivation::ABSENT;
                };
                if adds.is_empty() {
                    return derivation::ABSENT;
                }
                adds.iter()
                    .fold(0u64, |sum, (file_id, syntax_id, callback_idx)| {
                        let element = derivation::in_file(Some(*file_id), || {
                            derivation::fingerprint_of(&(
                                *file_id,
                                derivation::Local(syntax_id),
                                *callback_idx,
                            ))
                        });
                        sum.wrapping_add(element)
                    })
                    .max(1)
            }
            FactKey::GmodMemberRealmAt(file_id, offset) => derivation::fingerprint_of(
                &member_realm_at(self.member_realm_ranges.get(file_id), *offset),
            ),
            FactKey::GmodRealmAt(file_id, offset) => {
                let metadata = self.realm_file_metadata.get(file_id);
                derivation::fingerprint_of(&(
                    realm_at(metadata, *offset),
                    state_mask_at(metadata, *offset),
                ))
            }
            FactKey::GmodInferScan if derivation::mapping_back() => {
                self.recomputed_scan_fingerprint()
            }
            FactKey::GmodInferScan => self.scan_fingerprint,
            FactKey::GmodSystem(kind, name) => {
                self.get_system_aggregate().entry_fingerprint(*kind, name)
            }
            _ => {
                debug_assert!(false, "{key:?} is not a gmod infer fact");
                derivation::ABSENT
            }
        }
    }

    /// The scan fingerprint summed afresh from its elements, which is what
    /// the incremental `scan_fingerprint` sum holds.
    fn recomputed_scan_fingerprint(&self) -> Fingerprint {
        let hooks = self
            .hook_file_metadata
            .iter()
            .map(|(file_id, metadata)| hook_scan_fingerprint(*file_id, metadata));
        let systems = self
            .system_file_metadata
            .iter()
            .map(|(file_id, metadata)| system_scan_fingerprint(*file_id, metadata));
        let methods = self
            .gm_method_realm_annotations
            .iter()
            .map(|(file_id, method_realms)| gm_method_scan_fingerprint(*file_id, method_realms));
        hooks
            .chain(systems)
            .chain(methods)
            .fold(0, Fingerprint::wrapping_add)
    }

    fn note_scan_write(&mut self, file_id: FileId, added: Fingerprint, removed: Fingerprint) {
        derivation::note_write(|| FactKey::GmodInferFile(file_id));
        derivation::note_write(|| FactKey::GmodInferScan);
        self.scan_fingerprint = self
            .scan_fingerprint
            .wrapping_add(added)
            .wrapping_sub(removed);
    }

    fn invalidate_system_aggregate_cache(&mut self) {
        let _ = self.system_aggregate_cache.take();
    }

    fn invalidate_hook_adds_cache(&mut self) {
        let _ = self.hook_adds_cache.take();
    }

    fn invalidate_caches(&mut self) {
        self.invalidate_system_aggregate_cache();
        self.invalidate_hook_adds_cache();
    }

    fn build_hook_adds(&self) -> HookAddsByName {
        let mut by_name: HookAddsByName = HashMap::default();
        for (file_id, metadata) in &self.hook_file_metadata {
            for site in &metadata.sites {
                let (GmodHookKind::Add, Some(name), Some(callback_idx)) =
                    (site.kind, site.hook_name.as_deref(), site.callback_arg_idx)
                else {
                    continue;
                };
                by_name.entry(SmolStr::new(name)).or_default().push((
                    *file_id,
                    site.syntax_id,
                    callback_idx,
                ));
            }
        }
        for sites in by_name.values_mut() {
            sites.sort_unstable_by_key(|(file_id, syntax_id, callback_idx)| {
                (
                    *file_id,
                    syntax_id.get_range().start(),
                    syntax_id.get_range().end(),
                    *callback_idx,
                )
            });
        }
        by_name
    }

    fn get_hook_adds(&self) -> &HookAddsByName {
        self.hook_adds_cache
            .get_or_init(|| Arc::new(self.build_hook_adds()))
    }

    fn build_system_aggregate(&self) -> GmodSystemAggregate {
        let mut aggregate = GmodSystemAggregate::default();

        for (file_id, metadata) in &self.system_file_metadata {
            for site in &metadata.net_add_string_calls {
                if let Some(name) = normalize_system_name(site.name.as_deref()) {
                    aggregate.known_net_messages.insert(name.to_string());
                    *aggregate
                        .net_registration_count
                        .entry(name.to_string())
                        .or_insert(0) += 1;
                    if let Some(name_range) = site.name_range {
                        aggregate.add_registration(
                            GmodSystemRegistrationKind::NetMessage,
                            None,
                            name,
                            *file_id,
                            name_range,
                        );
                    }
                }
            }

            for site in &metadata.registry_sites {
                if site.definition {
                    aggregate.add_registry_definition(
                        site.domain,
                        Some(&site.name),
                        *file_id,
                        Some(site.name_range),
                        site.syntax_id,
                    );
                } else if let Some(registry) = crate::gmod_string_registry(site.domain) {
                    aggregate
                        .registry_references
                        .entry(site.domain)
                        .or_default()
                        .entry(registry.key(&site.name).into_owned())
                        .or_default()
                        .push(InFiled::new(*file_id, site.name_range));
                }
            }

            for site in &metadata.timer_calls {
                aggregate.add_registry_definition(
                    crate::GMOD_DOMAIN_TIMER,
                    site.timer_name.as_deref(),
                    *file_id,
                    site.name_range,
                    site.syntax_id,
                );
            }

            for site in &metadata.concommand_add_calls {
                aggregate.add_registry_definition(
                    crate::GMOD_DOMAIN_CONCOMMAND,
                    site.command_name.as_deref(),
                    *file_id,
                    site.name_range,
                    site.syntax_id,
                );
                if let Some(name) = normalize_system_name(site.command_name.as_deref()) {
                    *aggregate
                        .concommand_registration_count
                        .entry(name.to_string())
                        .or_insert(0) += 1;
                    if let Some(name_range) = site.name_range {
                        aggregate.add_registration(
                            GmodSystemRegistrationKind::Concommand,
                            None,
                            name,
                            *file_id,
                            name_range,
                        );
                    }
                }
            }

            for site in &metadata.convar_create_calls {
                aggregate.add_registry_definition(
                    crate::GMOD_DOMAIN_CONVAR,
                    site.convar_name.as_deref(),
                    *file_id,
                    site.name_range,
                    site.syntax_id,
                );
                if let Some(name) = normalize_system_name(site.convar_name.as_deref()) {
                    *aggregate
                        .convar_registration_count
                        .entry(name.to_string())
                        .or_insert(0) += 1;
                    if let Some(name_range) = site.name_range {
                        aggregate.add_registration(
                            GmodSystemRegistrationKind::Convar,
                            Some(site.kind),
                            name,
                            *file_id,
                            name_range,
                        );
                    }
                }
            }
        }

        for definitions in aggregate.registry_definitions.values_mut() {
            for sites in definitions.values_mut() {
                sites.sort_by_key(|site| (site.file_id, site.name_range.start()));
            }
        }
        aggregate
    }

    pub fn add_hook_site(&mut self, file_id: FileId, site: GmodHookSiteMetadata) {
        self.note_scan_write(file_id, scan_element(HOOK_SITE, file_id, &site), 0);
        if site.kind == GmodHookKind::Emit
            && let Some(name) = site.hook_name.as_deref()
        {
            self.hook_emit_sites
                .entry(file_id)
                .or_default()
                .insert(site.syntax_id, SmolStr::new(name));
        } else if site.kind == GmodHookKind::Add
            && site.callback_arg_idx.is_some()
            && let Some(name) = site.hook_name.as_deref()
        {
            derivation::note_write(|| FactKey::GmodHookAdds(name.into()));
            self.invalidate_hook_adds_cache();
        }
        self.hook_file_metadata
            .entry(file_id)
            .or_default()
            .sites
            .push(site);
    }

    /// Bulk-add hook sites collected for a file (preserving order). Used by the
    /// parallel gmod-pre collection, which gathers a file's sites off-thread and
    /// merges them sequentially. No-op when `sites` is empty.
    pub fn add_hook_sites(&mut self, file_id: FileId, sites: Vec<GmodHookSiteMetadata>) {
        if sites.is_empty() {
            return;
        }
        let added = sites.iter().fold(0, |sum: Fingerprint, site| {
            sum.wrapping_add(scan_element(HOOK_SITE, file_id, site))
        });
        self.note_scan_write(file_id, added, 0);
        let mut has_add = false;
        for site in &sites {
            if site.kind == GmodHookKind::Emit
                && let Some(name) = site.hook_name.as_deref()
            {
                self.hook_emit_sites
                    .entry(file_id)
                    .or_default()
                    .insert(site.syntax_id, SmolStr::new(name));
            } else if site.kind == GmodHookKind::Add
                && site.callback_arg_idx.is_some()
                && let Some(name) = site.hook_name.as_deref()
            {
                derivation::note_write(|| FactKey::GmodHookAdds(name.into()));
                has_add = true;
            }
        }
        if has_add {
            self.invalidate_hook_adds_cache();
        }
        self.hook_file_metadata
            .entry(file_id)
            .or_default()
            .sites
            .extend(sites);
    }

    /// Replace a file's collected system metadata (net/concommand/convar/timer
    /// sites) wholesale. Used by the parallel gmod-pre collection. Invalidates
    /// the system aggregate cache since registration counts may change.
    pub fn set_system_file_metadata(&mut self, file_id: FileId, metadata: GmodSystemFileMetadata) {
        if let Some(previous) = self.system_file_metadata.get(&file_id) {
            note_system_writes(previous);
        }
        note_system_writes(&metadata);
        let removed = self
            .system_file_metadata
            .get(&file_id)
            .map_or(0, |previous| system_scan_fingerprint(file_id, previous));
        self.note_scan_write(
            file_id,
            system_scan_fingerprint(file_id, &metadata),
            removed,
        );
        if metadata == GmodSystemFileMetadata::default() {
            if self.system_file_metadata.remove(&file_id).is_some() {
                self.invalidate_system_aggregate_cache();
            }
            return;
        }
        self.invalidate_system_aggregate_cache();
        self.system_file_metadata.insert(file_id, metadata);
    }

    pub fn get_hook_file_metadata(&self, file_id: &FileId) -> Option<&GmodHookFileMetadata> {
        derivation::note_file_fact_read(derivation::FileFact::GmodInferFile, *file_id);
        self.hook_file_metadata.get(file_id)
    }

    /// The literal hook name emitted by `syntax_id` in `file_id`, if any.
    pub fn hook_emit_name(&self, file_id: &FileId, syntax_id: LuaSyntaxId) -> Option<&str> {
        derivation::note_file_fact_read(derivation::FileFact::GmodHookEmits, *file_id);
        self.hook_emit_sites
            .get(file_id)?
            .get(&syntax_id)
            .map(SmolStr::as_str)
    }

    /// Every `hook.Add` callback site registered under `hook_name`, across files.
    pub fn hook_add_sites(&self, hook_name: &str) -> &[(FileId, LuaSyntaxId, usize)] {
        derivation::note_read(|| FactKey::GmodHookAdds(hook_name.into()));
        self.get_hook_adds()
            .get(hook_name)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    pub fn iter_hook_file_metadata(
        &self,
    ) -> impl Iterator<Item = (&FileId, &GmodHookFileMetadata)> {
        derivation::note_read(|| FactKey::GmodInferScan);
        self.hook_file_metadata.iter()
    }

    pub fn add_net_message_registration(&mut self, file_id: FileId, site: GmodNamedSiteMetadata) {
        self.note_scan_write(file_id, scan_element(NET_ADD_STRING, file_id, &site), 0);
        self.invalidate_system_aggregate_cache();
        self.system_file_metadata
            .entry(file_id)
            .or_default()
            .net_add_string_calls
            .push(site);
    }

    pub fn add_net_start_site(&mut self, file_id: FileId, site: GmodNamedSiteMetadata) {
        self.note_scan_write(file_id, scan_element(NET_START, file_id, &site), 0);
        self.system_file_metadata
            .entry(file_id)
            .or_default()
            .net_start_calls
            .push(site);
    }

    pub fn add_net_receive_site(&mut self, file_id: FileId, site: GmodNetReceiveSiteMetadata) {
        self.note_scan_write(file_id, scan_element(NET_RECEIVE, file_id, &site), 0);
        self.system_file_metadata
            .entry(file_id)
            .or_default()
            .net_receive_calls
            .push(site);
    }

    pub fn add_concommand_site(&mut self, file_id: FileId, site: GmodConcommandSiteMetadata) {
        self.note_scan_write(file_id, scan_element(CONCOMMAND, file_id, &site), 0);
        self.invalidate_system_aggregate_cache();
        self.system_file_metadata
            .entry(file_id)
            .or_default()
            .concommand_add_calls
            .push(site);
    }

    pub fn add_convar_site(&mut self, file_id: FileId, site: GmodConVarSiteMetadata) {
        self.note_scan_write(file_id, scan_element(CONVAR, file_id, &site), 0);
        self.invalidate_system_aggregate_cache();
        self.system_file_metadata
            .entry(file_id)
            .or_default()
            .convar_create_calls
            .push(site);
    }

    pub fn add_timer_site(&mut self, file_id: FileId, site: GmodTimerSiteMetadata) {
        self.note_scan_write(file_id, scan_element(TIMER, file_id, &site), 0);
        self.system_file_metadata
            .entry(file_id)
            .or_default()
            .timer_calls
            .push(site);
    }

    pub fn get_system_file_metadata(&self, file_id: &FileId) -> Option<&GmodSystemFileMetadata> {
        derivation::note_file_fact_read(derivation::FileFact::GmodInferFile, *file_id);
        self.system_file_metadata.get(file_id)
    }

    pub fn iter_system_file_metadata(
        &self,
    ) -> impl Iterator<Item = (&FileId, &GmodSystemFileMetadata)> {
        derivation::note_read(|| FactKey::GmodInferScan);
        self.system_file_metadata.iter()
    }

    /// The system registrations across files, read by kind and name.
    pub fn get_system_aggregate(&self) -> &GmodSystemAggregate {
        self.system_aggregate_cache
            .get_or_init(|| Arc::new(self.build_system_aggregate()))
    }

    pub fn has_compatible_duplicate_registration(
        &self,
        load_index: &GmodLoadIndex,
        kind: GmodSystemRegistrationKind,
        name: &str,
        file_id: &FileId,
        name_range: TextRange,
    ) -> bool {
        self.get_system_aggregate()
            .registrations(kind, name)
            .iter()
            .any(|registration| {
                (registration.file_id != *file_id || registration.name_range != name_range)
                    && !load_index.files_are_mutually_exclusive_by_load_shadowing(
                        *file_id,
                        registration.file_id,
                    )
                    && self.are_offsets_compatible(
                        file_id,
                        name_range.start(),
                        &registration.file_id,
                        registration.name_range.start(),
                    )
            })
    }

    pub fn get_realm_file_metadata(&self, file_id: &FileId) -> Option<&GmodRealmFileMetadata> {
        derivation::note_file_fact_read(derivation::FileFact::GmodRealm, *file_id);
        self.realm_file_metadata.get(file_id)
    }

    /// Get the effective realm at a specific text offset within a file.
    /// If the offset is inside a branch-narrowed block, returns that block's realm.
    /// Otherwise returns the file-level inferred realm, or annotation realm if inferred is Unknown.
    pub fn get_realm_at_offset(&self, file_id: &FileId, offset: rowan::TextSize) -> GmodRealm {
        derivation::note_realm_at_read(*file_id, offset);
        realm_at(self.realm_file_metadata.get(file_id), offset)
    }

    pub fn get_state_mask_at_offset(
        &self,
        file_id: &FileId,
        offset: rowan::TextSize,
    ) -> GmodStateMask {
        derivation::note_realm_at_read(*file_id, offset);
        state_mask_at(self.realm_file_metadata.get(file_id), offset)
    }

    pub fn are_state_masks_compatible(left: GmodStateMask, right: GmodStateMask) -> bool {
        left.is_compatible_with(right)
    }

    pub fn are_realms_compatible(left: GmodRealm, right: GmodRealm) -> bool {
        left.is_compatible_with(right)
    }

    pub fn are_offsets_compatible(
        &self,
        left_file_id: &FileId,
        left_offset: rowan::TextSize,
        right_file_id: &FileId,
        right_offset: rowan::TextSize,
    ) -> bool {
        Self::are_state_masks_compatible(
            self.get_state_mask_at_offset(left_file_id, left_offset),
            self.get_state_mask_at_offset(right_file_id, right_offset),
        )
    }

    pub fn set_all_realm_file_metadata(
        &mut self,
        metadata: HashMap<FileId, GmodRealmFileMetadata>,
    ) {
        if derivation::recording() {
            for file_id in self.realm_file_metadata.keys().chain(metadata.keys()) {
                derivation::note_write(|| FactKey::GmodRealm(*file_id));
            }
        }
        self.realm_file_metadata = metadata.into();
    }

    /// Stores `file_id`'s realm evidence. The load fold copies it into the
    /// file's realm metadata (none for a `meta` file), which a re-indexed file
    /// keeps until the fold runs again, so the kept copy is refreshed here.
    pub fn set_realm_inputs(&mut self, file_id: FileId, inputs: GmodRealmInputs, meta: bool) {
        derivation::note_write(|| FactKey::GmodInferFile(file_id));
        if let Some(metadata) = self.realm_file_metadata.get_mut(&file_id) {
            let branch_realm_ranges = if meta {
                Vec::new()
            } else {
                inputs.branch_realm_ranges.clone()
            };
            if metadata.branch_realm_ranges != branch_realm_ranges
                || metadata.annotation_realm != inputs.annotation_realm
            {
                metadata.branch_realm_ranges = branch_realm_ranges;
                metadata.annotation_realm = inputs.annotation_realm;
                derivation::rehoming(|| derivation::note_write(|| FactKey::GmodRealm(file_id)));
            }
        }
        self.realm_inputs.insert(file_id, inputs);
    }

    /// Moves the realm branch ranges of `remap`'s file to where the edit put
    /// them; a range the edit destroyed is dropped, and the file's realm
    /// inputs, which no longer hold, fold it again.
    pub(crate) fn remap_realm_ranges(&mut self, remap: &crate::FileRemap) {
        let Some(metadata) = self.realm_file_metadata.get_mut(&remap.file_id) else {
            return;
        };
        let before = metadata.branch_realm_ranges.clone();
        metadata.branch_realm_ranges.retain_mut(|branch| {
            remap
                .map
                .map_range(branch.range)
                .map(|range| branch.range = range)
                .is_some()
        });
        if metadata.branch_realm_ranges != before {
            derivation::note_write(|| FactKey::GmodRealm(remap.file_id));
        }
    }

    pub fn get_realm_inputs(&self, file_id: &FileId) -> Option<&GmodRealmInputs> {
        derivation::note_realm_inputs_read(*file_id);
        self.realm_inputs.get(file_id)
    }

    pub fn set_gm_method_realm_annotations(
        &mut self,
        file_id: FileId,
        method_realms: Vec<(String, GmodRealm)>,
    ) {
        let removed = self
            .gm_method_realm_annotations
            .get(&file_id)
            .map_or(0, |previous| gm_method_scan_fingerprint(file_id, previous));
        self.note_scan_write(
            file_id,
            gm_method_scan_fingerprint(file_id, &method_realms),
            removed,
        );
        if method_realms.is_empty() {
            self.gm_method_realm_annotations.remove(&file_id);
            return;
        }

        self.gm_method_realm_annotations
            .insert(file_id, method_realms);
    }

    pub fn iter_gm_method_realm_annotations(
        &self,
    ) -> impl Iterator<Item = (&FileId, &Vec<(String, GmodRealm)>)> {
        derivation::note_read(|| FactKey::GmodInferScan);
        self.gm_method_realm_annotations.iter()
    }

    /// Records this file's `---@realm` decl ranges, sorted.
    ///
    /// An empty vector is recorded rather than dropped: the entry is what says
    /// the file was scanned, and a file with no annotation is the common case,
    /// not an absent answer. Dropping it made
    /// [`has_member_realm_ranges`](Self::has_member_realm_ranges) report the
    /// scanned-and-empty file as never scanned, which is the one thing it exists
    /// to tell apart. Removal of the file's entries is
    /// [`LuaIndex::remove`](crate::LuaIndex::remove)'s job. The file's source
    /// layer writes them, so its own derivations read them without a record.
    pub fn set_member_realm_ranges(&mut self, file_id: FileId, mut ranges: Vec<GmodRealmRange>) {
        derivation::note_write(|| FactKey::DeclTree(file_id));
        ranges.sort_by_key(|r| r.range.start());
        self.member_realm_ranges.insert(file_id, ranges);
    }

    /// Whether the file's source layer recorded its `---@realm` ranges, an
    /// empty list included.
    pub fn has_member_realm_ranges(&self, file_id: &FileId) -> bool {
        derivation::note_file_fact_read(derivation::FileFact::DeclTree, *file_id);
        self.member_realm_ranges.contains_key(file_id)
    }

    /// `---@realm` covering decl at `offset`. O(log n).
    pub fn get_member_annotation_realm_at_offset(
        &self,
        file_id: &FileId,
        offset: rowan::TextSize,
    ) -> Option<GmodRealm> {
        derivation::note_member_realm_at_read(*file_id, offset);
        member_realm_at(self.member_realm_ranges.get(file_id), offset)
    }

    /// `---@realm` covering the member `id`, part of its
    /// [`FactKey::MemberObject`].
    pub fn get_member_annotation_realm(&self, id: LuaMemberId) -> Option<GmodRealm> {
        if !derivation::evaluates_file(id.file_id) {
            derivation::note_member_object_read(id);
        }
        self.annotated_member_realm(id)
    }

    pub(crate) fn annotated_member_realm(&self, id: LuaMemberId) -> Option<GmodRealm> {
        member_realm_at(self.member_realm_ranges.get(&id.file_id), id.get_position())
    }

    pub fn set_file_params(&mut self, file_id: FileId, params: Vec<(String, String)>) {
        if !params.is_empty() {
            derivation::note_write(|| FactKey::GmodInferFile(file_id));
            self.fileparam_index.insert(file_id, params);
        }
    }

    /// O(1) lookup for a @fileparam type text by file and parameter name.
    pub fn get_file_param_type_text(&self, file_id: &FileId, name_lowercase: &str) -> Option<&str> {
        derivation::note_file_fact_read(derivation::FileFact::GmodInferFile, *file_id);
        let params = self.fileparam_index.get(file_id)?;
        params
            .iter()
            .find(|(n, _)| n == name_lowercase)
            .map(|(_, t)| t.as_str())
    }

    pub(crate) fn has_loader_class_source(&self, file: FileId) -> bool {
        self.loader_class_projection.has_source(file)
    }

    pub(crate) fn has_loader_class_target(&self, file: FileId) -> bool {
        self.loader_class_projection.folded(file).is_some()
    }

    /// Publishes a whole source's load-site plan. Register all keys the
    /// source contributes, even when their target fingerprints do not move.
    pub(crate) fn publish_loader_class_plans(
        &mut self,
        source: FileId,
        rows: Vec<LoaderClassContribution>,
    ) {
        for row in &rows {
            derivation::note_write(|| FactKey::GmodLoaderClassPlan(row.target));
        }
        for target in self.loader_class_projection.replace(source, rows) {
            derivation::note_write(|| FactKey::GmodLoaderClassPlan(target));
        }
    }

    pub(crate) fn loader_class_plan(
        &self,
        target: FileId,
        realm: GmodStateMask,
    ) -> LoaderClassSelection {
        self.observe_loader_class_plan(target);
        self.loader_class_projection.select(target, realm.bits())
    }

    pub(crate) fn observe_loader_class_plan(&self, target: FileId) {
        derivation::note_read(|| FactKey::GmodLoaderClassPlan(target));
    }

    pub(crate) fn has_loader_class_binding(&self, file: FileId) -> bool {
        self.loader_class_bindings.contains_key(&file)
    }

    pub(crate) fn publish_loader_class_binding(
        &mut self,
        file: FileId,
        binding: Option<LoaderClassBinding>,
    ) {
        derivation::note_write(|| FactKey::GmodLoaderBindings(file));
        if let Some(binding) = binding {
            self.loader_class_bindings.insert(file, binding);
        } else {
            self.loader_class_bindings.remove(&file);
        }
    }

    /// The class the loader put in the global `name`, as `file` reads it at
    /// `position`.
    pub(crate) fn loader_binding_for_slot(
        &self,
        file: FileId,
        name: &str,
        position: TextSize,
    ) -> Option<&crate::LuaTypeDeclId> {
        derivation::note_file_fact_read(derivation::FileFact::GmodLoaderBindings, file);
        let binding = self.loader_class_bindings.get(&file)?;
        (binding.slot == name && binding.replaced_at.is_none_or(|end| position < end))
            .then_some(&binding.class)
    }

    pub(crate) fn loader_binding_for_call(
        &self,
        file: FileId,
        syntax: LuaSyntaxId,
    ) -> Option<&crate::LuaTypeDeclId> {
        derivation::note_file_fact_read(derivation::FileFact::GmodLoaderBindings, file);
        let binding = self.loader_class_bindings.get(&file)?;
        binding
            .getter_calls
            .contains(&syntax)
            .then_some(&binding.class)
    }

    /// The class whose prototype the receiver local directly names. Record
    /// absence as well so authoring writes settle after a new loader plan.
    pub(crate) fn loader_prototype_locals(
        &self,
        file: FileId,
    ) -> Option<(&crate::LuaTypeDeclId, &[LuaDeclId])> {
        derivation::note_file_fact_read(derivation::FileFact::GmodLoaderBindings, file);
        let binding = self.loader_class_bindings.get(&file)?;
        (!binding.prototype_locals.is_empty())
            .then_some((&binding.class, binding.prototype_locals.as_slice()))
    }

    /// Only for actual path removal/replacement, not ordinary file indexing.
    /// The caller is responsible for queuing these unchanged source loaders
    /// to resolve their annotated paths against the new workspace.
    pub(crate) fn withdraw_loader_class_target(&mut self, target: FileId) -> Vec<FileId> {
        let callers = self.loader_class_projection.withdraw_target(target);
        if !callers.is_empty() {
            derivation::note_write(|| FactKey::GmodLoaderClassPlan(target));
        }
        callers
    }

    pub fn set_scoped_class_info(&mut self, file_id: FileId, info: GmodScopedClassInfo) {
        derivation::note_write(|| FactKey::GmodInferFile(file_id));
        self.scoped_class_info.insert(file_id, info);
    }

    pub fn get_scoped_class_info(&self, file_id: &FileId) -> Option<&GmodScopedClassInfo> {
        derivation::note_file_fact_read(derivation::FileFact::GmodInferFile, *file_id);
        self.scoped_class_info.get(file_id)
    }

    /// Drops what a file's gmod pre-analysis derived, before it runs again:
    /// everything but the source layer's scoped-class info and the realms
    /// the load graph decided.
    pub(crate) fn reset_file_metadata(&mut self, file_id: FileId) {
        if let Some(previous) = self.system_file_metadata.get(&file_id) {
            note_system_writes(previous);
        }
        let previous_hooks = self.hook_file_metadata.remove(&file_id);
        if let Some(previous) = &previous_hooks {
            note_hook_add_writes(&previous.sites);
        }
        self.hook_emit_sites.remove(&file_id);
        let removed = previous_hooks
            .map_or(0, |metadata| hook_scan_fingerprint(file_id, &metadata))
            .wrapping_add(
                self.system_file_metadata
                    .remove(&file_id)
                    .map_or(0, |metadata| system_scan_fingerprint(file_id, &metadata)),
            )
            .wrapping_add(
                self.gm_method_realm_annotations
                    .get(&file_id)
                    .map_or(0, |method_realms| {
                        gm_method_scan_fingerprint(file_id, method_realms)
                    }),
            );
        self.note_scan_write(file_id, 0, removed);
        self.invalidate_caches();
        derivation::note_write(|| FactKey::GmodInferFile(file_id));
        self.realm_inputs.remove(&file_id);
        self.gm_method_realm_annotations.remove(&file_id);
        self.fileparam_index.remove(&file_id);
    }
}

impl LuaIndex for GmodInferIndex {
    /// Keeps the load fold's realm metadata of `file_id`: the fold replaces
    /// it whole when it runs again.
    fn remove(&mut self, file_id: FileId) {
        self.reset_file_metadata(file_id);
        if self.member_realm_ranges.remove(&file_id).is_some() {
            derivation::note_write(|| FactKey::DeclTree(file_id));
        }
        self.scoped_class_info.remove(&file_id);
        if self.loader_class_bindings.remove(&file_id).is_some() {
            derivation::note_write(|| FactKey::GmodLoaderBindings(file_id));
        }
    }

    fn clear(&mut self) {
        if derivation::recording() {
            for file_id in self
                .hook_file_metadata
                .keys()
                .chain(self.system_file_metadata.keys())
                .chain(self.realm_file_metadata.keys())
                .chain(self.gm_method_realm_annotations.keys())
                .chain(self.fileparam_index.keys())
                .chain(self.scoped_class_info.keys())
            {
                derivation::note_write(|| FactKey::GmodInferFile(*file_id));
                derivation::note_write(|| FactKey::GmodRealm(*file_id));
            }
            for file_id in self.member_realm_ranges.keys() {
                derivation::note_write(|| FactKey::DeclTree(*file_id));
            }
        }
        derivation::note_write(|| FactKey::GmodInferScan);
        for metadata in self.hook_file_metadata.values() {
            note_hook_add_writes(&metadata.sites);
        }
        for metadata in self.system_file_metadata.values() {
            note_system_writes(metadata);
        }
        self.scan_fingerprint = 0;
        self.hook_file_metadata.clear();
        self.hook_emit_sites.clear();
        self.system_file_metadata.clear();
        self.invalidate_caches();
        self.realm_file_metadata.clear();
        self.realm_inputs.clear();
        self.gm_method_realm_annotations.clear();
        self.member_realm_ranges.clear();
        self.fileparam_index.clear();
        self.scoped_class_info.clear();
        if derivation::recording() {
            for target in self.loader_class_projection.targets() {
                derivation::note_write(|| FactKey::GmodLoaderClassPlan(target));
            }
        }
        self.loader_class_projection = Default::default();
        if derivation::recording() {
            for file in self.loader_class_bindings.keys() {
                derivation::note_write(|| FactKey::GmodLoaderBindings(*file));
            }
        }
        self.loader_class_bindings.clear();
    }
}

fn file_state_mask(metadata: &GmodRealmFileMetadata) -> GmodStateMask {
    if let Some(annotation_realm) = metadata.annotation_realm {
        return annotation_realm.state_mask();
    }
    if !metadata.load_state_mask.is_empty() {
        return metadata.load_state_mask;
    }
    if metadata.inferred_realm != GmodRealm::Unknown {
        return metadata.inferred_realm.state_mask();
    }

    GmodStateMask::empty()
}

const HOOK_SITE: u8 = 0;
const NET_ADD_STRING: u8 = 1;
const NET_START: u8 = 2;
const NET_RECEIVE: u8 = 3;
const CONCOMMAND: u8 = 4;
const CONVAR: u8 = 5;
const TIMER: u8 = 6;
const GM_METHOD_REALM: u8 = 7;
const REGISTRY_SITE: u8 = 8;

/// One element of the [`FactKey::GmodInferScan`] multiset.
fn scan_element<T: std::hash::Hash>(tag: u8, file_id: FileId, value: &T) -> Fingerprint {
    derivation::in_file(Some(file_id), || {
        derivation::fingerprint_of(&(tag, file_id, value))
    })
}

fn scan_elements<T: std::hash::Hash>(tag: u8, file_id: FileId, values: &[T]) -> Fingerprint {
    values.iter().fold(0, |sum: Fingerprint, value| {
        sum.wrapping_add(scan_element(tag, file_id, value))
    })
}

fn hook_scan_fingerprint(file_id: FileId, metadata: &GmodHookFileMetadata) -> Fingerprint {
    scan_elements(HOOK_SITE, file_id, &metadata.sites)
}

fn system_scan_fingerprint(file_id: FileId, metadata: &GmodSystemFileMetadata) -> Fingerprint {
    scan_elements(NET_ADD_STRING, file_id, &metadata.net_add_string_calls)
        .wrapping_add(scan_elements(NET_START, file_id, &metadata.net_start_calls))
        .wrapping_add(scan_elements(
            NET_RECEIVE,
            file_id,
            &metadata.net_receive_calls,
        ))
        .wrapping_add(scan_elements(
            CONCOMMAND,
            file_id,
            &metadata.concommand_add_calls,
        ))
        .wrapping_add(scan_elements(
            CONVAR,
            file_id,
            &metadata.convar_create_calls,
        ))
        .wrapping_add(scan_elements(TIMER, file_id, &metadata.timer_calls))
        .wrapping_add(scan_elements(
            REGISTRY_SITE,
            file_id,
            &metadata.registry_sites,
        ))
}

fn gm_method_scan_fingerprint(
    file_id: FileId,
    method_realms: &[(String, GmodRealm)],
) -> Fingerprint {
    scan_elements(GM_METHOD_REALM, file_id, method_realms)
}

/// The `---@realm` among a file's sorted member realm `ranges` covering
/// `offset`.
fn member_realm_at(
    ranges: Option<&Vec<GmodRealmRange>>,
    offset: rowan::TextSize,
) -> Option<GmodRealm> {
    let ranges = ranges?;
    let idx = match ranges.binary_search_by_key(&offset, |r| r.range.start()) {
        Ok(i) => i,
        Err(i) => i.saturating_sub(1),
    };
    [idx, idx.saturating_sub(1)]
        .into_iter()
        .filter_map(|i| ranges.get(i))
        .find(|r| r.range.contains(offset))
        .map(|r| r.realm)
}

/// The realm at `offset` of a file with realm `metadata`: its branch's when
/// the offset sits in a branch-narrowed block, else the file's inferred realm,
/// else its annotation realm.
fn realm_at(metadata: Option<&GmodRealmFileMetadata>, offset: rowan::TextSize) -> GmodRealm {
    let Some(metadata) = metadata else {
        return GmodRealm::Unknown;
    };
    if let Some(range) = metadata
        .branch_realm_ranges
        .iter()
        .find(|range| range.range.contains(offset))
    {
        return range.realm;
    }
    if metadata.inferred_realm != GmodRealm::Unknown {
        return metadata.inferred_realm;
    }
    metadata.annotation_realm.unwrap_or(GmodRealm::Unknown)
}

/// The state mask at `offset` of a file with realm `metadata`: the
/// intersection of every branch-narrowed block containing the offset, within
/// the file's states when they are known, else the file's. An empty mask with
/// no containing block is unknown; with one it is proved unreachable.
fn state_mask_at(
    metadata: Option<&GmodRealmFileMetadata>,
    offset: rowan::TextSize,
) -> GmodStateMask {
    let Some(metadata) = metadata else {
        return GmodStateMask::empty();
    };
    let file_mask = file_state_mask(metadata);
    let mut containing = metadata
        .branch_realm_ranges
        .iter()
        .filter(|range| range.range.contains(offset))
        .map(|range| range.realm.state_mask());
    let Some(first) = containing.next() else {
        return file_mask;
    };
    let branch_mask = containing.fold(first, |acc, mask| acc.intersection(mask));
    if file_mask.is_empty() {
        branch_mask
    } else {
        branch_mask.intersection(file_mask)
    }
}

fn normalize_system_name(name: Option<&str>) -> Option<&str> {
    let name = name?;
    let trimmed = name.trim();
    if trimmed.is_empty() {
        None
    } else {
        Some(trimmed)
    }
}

crate::db_index::cow_shards::task_fork_fields!(GmodInferIndex {
    hook_file_metadata,
    hook_emit_sites,
    hook_adds_cache,
    system_file_metadata,
    system_aggregate_cache,
    realm_file_metadata,
    realm_inputs,
    gm_method_realm_annotations,
    member_realm_ranges,
    fileparam_index => |current, frozen, fork| {
        crate::db_index::cow_shards::merge_map(current, frozen, fork, crate::db_index::cow_shards::refuse)
    },
    scoped_class_info,
    // Load-plan folds publish serially; target-owned bindings merge by file.
    loader_class_projection,
    loader_class_bindings,
    scan_fingerprint => crate::db_index::cow_shards::merge_sum,
} then invalidate_caches);
