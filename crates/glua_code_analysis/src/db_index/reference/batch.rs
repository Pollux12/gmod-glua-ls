use std::hash::Hash;

use glua_parser::LuaSyntaxId;
use rowan::{TextRange, TextSize};
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::{
    DeclReferenceCell, FileCallers, FileReference, StringReference, colon_call_fingerprint,
    decl_reference_fingerprint, global_reference_fingerprint, index_reference_fingerprint,
    member_key_name, string_reference_fingerprint,
};
use crate::{
    FileId,
    db_index::{
        LuaDeclId, LuaMemberKey, SiteList,
        derivation::{FactKey, Fingerprint, HashedKey},
        intern::InternedName,
    },
};

/// The sites under one name and their fingerprints' sum.
pub(super) struct NameSites<K> {
    pub(super) name: K,
    pub(super) sites: HashSet<LuaSyntaxId>,
    pub(super) fingerprint: Fingerprint,
}

/// Name-keyed sites in the order each name first appears.
pub(super) struct OrderedNameSites<K> {
    slots: HashMap<K, usize>,
    pub(super) entries: Vec<NameSites<K>>,
}

impl<K> Default for OrderedNameSites<K> {
    fn default() -> Self {
        Self {
            slots: HashMap::default(),
            entries: Vec::new(),
        }
    }
}

impl<K: Clone + Eq + Hash> OrderedNameSites<K> {
    /// Files `syntax_id` under `name`. Returns whether the site is new.
    fn insert(&mut self, name: K, syntax_id: LuaSyntaxId, fingerprint: Fingerprint) -> bool {
        let slot = match self.slots.get(&name) {
            Some(slot) => *slot,
            None => {
                let slot = self.entries.len();
                self.slots.insert(name.clone(), slot);
                self.entries.push(NameSites {
                    name,
                    sites: HashSet::default(),
                    fingerprint: 0,
                });
                slot
            }
        };
        let entry = &mut self.entries[slot];
        let inserted = entry.sites.insert(syntax_id);
        if inserted {
            entry.fingerprint = entry.fingerprint.wrapping_add(fingerprint);
        }
        inserted
    }

    fn into_filed(self) -> Vec<FiledName<K>> {
        self.entries
            .into_iter()
            .map(|entry| {
                let mut sites = entry.sites.into_iter().collect::<Vec<_>>();
                sites.sort_unstable();
                FiledName {
                    name: entry.name,
                    sites: sites.into(),
                    fingerprint: entry.fingerprint,
                }
            })
            .collect()
    }
}

/// One file's sites under one name, in source order, and their fingerprints'
/// sum.
pub(super) struct FiledName<K> {
    pub(super) name: K,
    pub(super) sites: SiteList<LuaSyntaxId>,
    pub(super) fingerprint: Fingerprint,
}

/// What a [`FileReferenceBatch`] adds to the entries other files share, filed
/// by [`NameReferences::file`](super::NameReferences::file).
#[derive(Default)]
pub(crate) struct FileNameReferences {
    pub(super) globals: Vec<FiledName<InternedName>>,
    pub(super) indexes: Vec<FiledName<LuaMemberKey>>,
    pub(super) colon_calls: Vec<FiledName<InternedName>>,
    pub(super) strings: Vec<(InternedName, Fingerprint)>,
}

impl FileNameReferences {
    /// The facts filing these writes, for the file's source evaluation to
    /// record.
    pub(crate) fn written_keys(&self) -> Vec<HashedKey> {
        let key = |name: &str| HashedKey::new(FactKey::ReferencesByName(name.into()));
        self.globals
            .iter()
            .chain(&self.colon_calls)
            .map(|entry| key(entry.name.as_str()))
            .chain(
                self.indexes
                    .iter()
                    .map(|entry| key(member_key_name(&entry.name).as_str())),
            )
            .chain(self.strings.iter().map(|(string, _)| key(string.as_str())))
            .collect()
    }
}

/// The references one file's source layer indexes, collected without touching
/// the workspace-wide index. `LuaReferenceIndex::file_batch` files the file's
/// own entries and `NameReferences::file` those under names. Together they
/// leave the index exactly as the same calls to `add_decl_reference`,
/// `add_global_reference`, `add_index_reference` and `add_string_reference`
/// would, made in order on a file with no references.
pub struct FileReferenceBatch {
    file_id: FileId,
    pub(super) decl_references: HashMap<LuaDeclId, (Vec<DeclReferenceCell>, bool)>,
    references_to_decl: HashMap<TextRange, LuaDeclId>,
    pub(super) globals: OrderedNameSites<InternedName>,
    pub(super) indexes: OrderedNameSites<LuaMemberKey>,
    colon_calls: OrderedNameSites<InternedName>,
    strings: HashMap<InternedName, Vec<TextRange>>,
    string_fingerprints: HashMap<InternedName, Fingerprint>,
    pub(super) callers: FileCallers,
    pub(super) fingerprint: Fingerprint,
    pub(super) fingerprinted: bool,
    pub(super) revisions: u64,
}

impl FileReferenceBatch {
    pub fn new(file_id: FileId) -> Self {
        Self {
            file_id,
            decl_references: HashMap::default(),
            references_to_decl: HashMap::default(),
            globals: OrderedNameSites::default(),
            indexes: OrderedNameSites::default(),
            colon_calls: OrderedNameSites::default(),
            strings: HashMap::default(),
            string_fingerprints: HashMap::default(),
            callers: FileCallers::default(),
            fingerprint: 0,
            fingerprinted: false,
            revisions: 0,
        }
    }

    pub(super) fn file_id(&self) -> FileId {
        self.file_id
    }

    pub fn get_decl_id(&self, range: &TextRange) -> Option<LuaDeclId> {
        self.references_to_decl.get(range).copied()
    }

    pub(crate) fn has_decl_write_before(&self, decl: LuaDeclId, position: TextSize) -> bool {
        self.decl_references
            .get(&decl)
            .is_some_and(|(cells, mutable)| {
                *mutable
                    && cells.iter().any(|cell| {
                        let start = cell.range.start();
                        cell.is_write && decl.position < start && start < position
                    })
            })
    }

    /// Takes out what the batch files under names. Runs once the file's
    /// references are all collected and its named functions set.
    pub(crate) fn take_names(&mut self) -> FileNameReferences {
        FileNameReferences {
            globals: std::mem::take(&mut self.globals).into_filed(),
            indexes: std::mem::take(&mut self.indexes).into_filed(),
            colon_calls: std::mem::take(&mut self.colon_calls).into_filed(),
            strings: std::mem::take(&mut self.string_fingerprints)
                .into_iter()
                .collect(),
        }
    }

    pub(super) fn take_file_reference_and_strings(&mut self) -> (FileReference, StringReference) {
        let file_reference = FileReference::from_parts(
            self.file_id,
            std::mem::take(&mut self.decl_references),
            std::mem::take(&mut self.references_to_decl),
        );
        let strings = StringReference::from_parts(std::mem::take(&mut self.strings));
        (file_reference, strings)
    }

    fn add_fingerprint(&mut self, fingerprint: Fingerprint) {
        self.fingerprint = self.fingerprint.wrapping_add(fingerprint);
        self.fingerprinted = true;
    }

    pub fn add_decl_reference(&mut self, decl_id: LuaDeclId, range: TextRange, is_write: bool) {
        if let std::collections::hash_map::Entry::Vacant(slot) =
            self.references_to_decl.entry(range)
        {
            slot.insert(decl_id);
            let (cells, mutable) = self.decl_references.entry(decl_id).or_default();
            if is_write {
                *mutable = true;
            }
            cells.push(DeclReferenceCell { range, is_write });
            self.add_fingerprint(decl_reference_fingerprint(
                self.file_id,
                decl_id,
                range,
                is_write,
            ));
        }
        self.revisions += 1;
    }

    pub fn add_global_reference(&mut self, name: &str, syntax_id: LuaSyntaxId) {
        let name = InternedName::new(name);
        let fingerprint = global_reference_fingerprint(self.file_id, &name, &syntax_id);
        if self.globals.insert(name, syntax_id, fingerprint) {
            self.add_fingerprint(fingerprint);
        }
        self.revisions += 1;
    }

    pub fn add_index_reference(&mut self, key: LuaMemberKey, syntax_id: LuaSyntaxId) {
        let fingerprint = index_reference_fingerprint(self.file_id, &key, &syntax_id);
        if self.indexes.insert(key, syntax_id, fingerprint) {
            self.add_fingerprint(fingerprint);
        }
        self.revisions += 1;
    }

    pub fn add_colon_call_reference(&mut self, name: &str, syntax_id: LuaSyntaxId) {
        let name = InternedName::new(name);
        let fingerprint = colon_call_fingerprint(self.file_id, &name, &syntax_id);
        self.colon_calls.insert(name, syntax_id, fingerprint);
    }

    pub fn add_string_reference(&mut self, string: &str, range: TextRange) {
        let fingerprint = string_reference_fingerprint(self.file_id, string, &range);
        self.add_fingerprint(fingerprint);
        let key = InternedName::new(string);
        let slot = self.string_fingerprints.entry(key.clone()).or_default();
        *slot = slot.wrapping_add(fingerprint);
        self.strings.entry(key).or_default().push(range);
    }
}
