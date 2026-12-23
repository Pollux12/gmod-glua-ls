use std::sync::Arc;

use rowan::{TextRange, TextSize};
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use smol_str::SmolStr;

use super::{FileReferenceBatch, LuaReferenceIndex};
use crate::{
    FileId,
    db_index::{
        LuaDeclId, LuaMemberKey,
        cow_shards::{CowCell, CowFileMap},
        derivation::{self, FactKey},
        intern::InternedName,
    },
};

/// A function and the name it is written under.
pub(crate) struct NamedFunction {
    pub range: TextRange,
    pub name: SmolStr,
    /// The local the function is bound to, if it is bound to one.
    pub local: Option<LuaDeclId>,
}

/// Which names a file's named functions refer to. A reference belongs to the
/// innermost named function around it.
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash)]
pub(super) struct FileCallers {
    functions: Box<[Caller]>,
    /// The names referred to inside a named function, sorted, each with the
    /// end of its run in `sites`.
    names: Box<[(InternedName, u32)]>,
    /// The functions referring to each name.
    sites: Box<[u32]>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct Caller {
    name: InternedName,
    /// The functions that read the local this one is bound to.
    readers: Box<[u32]>,
}

/// The innermost function around each position, as the positions where it
/// changes.
struct Innermost(Vec<(TextSize, Option<u32>)>);

impl Innermost {
    /// `functions` in source order, an outer one before those it contains.
    fn new(functions: &[NamedFunction]) -> Self {
        let mut changes = Vec::with_capacity(functions.len() * 2);
        let mut open: Vec<u32> = Vec::new();
        let close_until = |open: &mut Vec<u32>, changes: &mut Vec<_>, position: TextSize| {
            while let Some(&inner) = open.last()
                && functions[inner as usize].range.end() <= position
            {
                open.pop();
                changes.push((functions[inner as usize].range.end(), open.last().copied()));
            }
        };
        for (at, function) in (0u32..).zip(functions) {
            close_until(&mut open, &mut changes, function.range.start());
            open.push(at);
            changes.push((function.range.start(), Some(at)));
        }
        close_until(&mut open, &mut changes, TextSize::new(u32::MAX));
        Self(changes)
    }

    fn at(&self, position: TextSize) -> Option<u32> {
        let after = self.0.partition_point(|(start, _)| *start <= position);
        self.0[..after].last().and_then(|(_, function)| *function)
    }
}

impl FileCallers {
    pub(super) fn is_empty(&self) -> bool {
        self.functions.is_empty()
    }

    fn of_name(&self, name: &str) -> &[u32] {
        let Ok(at) = self
            .names
            .binary_search_by(|(held, _)| held.as_str().cmp(name))
        else {
            return &[];
        };
        let start = at.checked_sub(1).map_or(0, |before| self.names[before].1);
        &self.sites[start as usize..self.names[at].1 as usize]
    }

    /// Whether a reference to `name` reaches a function named `reached`.
    fn leads(&self, name: &InternedName, reached: &InternedName) -> bool {
        let mut functions = self.of_name(name).to_vec();
        let mut visited = HashSet::default();
        while let Some(function) = functions.pop() {
            if !visited.insert(function) {
                continue;
            }
            let caller = &self.functions[function as usize];
            if caller.name == *reached {
                return true;
            }
            functions.extend_from_slice(&caller.readers);
        }
        false
    }
}

impl FileReferenceBatch {
    /// Files which of `functions` refer to which names. Runs once the file's
    /// references are all collected; `functions` are in source order.
    pub(crate) fn set_named_functions(&mut self, functions: Vec<NamedFunction>) {
        let innermost = Innermost::new(&functions);
        let mut sites = Vec::new();
        for entry in &self.globals.entries {
            for site in &entry.sites {
                if let Some(function) = innermost.at(site.get_range().start()) {
                    sites.push((entry.name.clone(), function));
                }
            }
        }
        for entry in &self.indexes.entries {
            let LuaMemberKey::Name(name) = &entry.name else {
                continue;
            };
            for site in &entry.sites {
                if let Some(function) = innermost.at(site.get_range().start()) {
                    sites.push((InternedName(name.clone()), function));
                }
            }
        }
        sites.sort_unstable_by(|(left, left_at), (right, right_at)| {
            (left.as_str(), left_at).cmp(&(right.as_str(), right_at))
        });
        sites.dedup();

        let mut names: Vec<(InternedName, u32)> = Vec::new();
        for (end, (name, _)) in (1u32..).zip(&sites) {
            match names.last_mut() {
                Some((held, held_end)) if held == name => *held_end = end,
                _ => names.push((name.clone(), end)),
            }
        }
        self.callers = FileCallers {
            functions: functions
                .iter()
                .map(|function| Caller {
                    name: InternedName::new(&function.name),
                    readers: function
                        .local
                        .map(|decl_id| self.functions_reading(decl_id, &innermost))
                        .unwrap_or_default(),
                })
                .collect(),
            names: names.into(),
            sites: sites.into_iter().map(|(_, function)| function).collect(),
        };
    }

    fn functions_reading(&self, decl_id: LuaDeclId, innermost: &Innermost) -> Box<[u32]> {
        let mut readers = self
            .decl_references
            .get(&decl_id)
            .into_iter()
            .flat_map(|(cells, _)| cells)
            .filter(|cell| !cell.is_write)
            .filter_map(|cell| innermost.at(cell.range.start()))
            .collect::<Vec<_>>();
        readers.sort_unstable();
        readers.dedup();
        readers.into()
    }
}

impl LuaReferenceIndex {
    pub(super) fn set_file_callers(&mut self, file_id: FileId, callers: FileCallers) {
        if callers.is_empty() {
            return;
        }
        derivation::note_write(|| FactKey::NamedCallers);
        self.callers_fingerprint.insert(&callers);
        self.file_callers.insert(file_id, callers);
    }

    pub(super) fn remove_file_callers(&mut self, file_id: FileId) {
        if let Some(callers) = self.file_callers.remove(&file_id) {
            derivation::note_write(|| FactKey::NamedCallers);
            self.callers_fingerprint.remove(&*callers);
        }
    }

    /// Brings `names` up to `seeds` and the references as they stand, and
    /// returns the names that joined or left it.
    pub(crate) fn refresh_names_reaching(
        &self,
        names: &mut NamesReaching,
        seeds: Arc<HashSet<SmolStr>>,
    ) -> Vec<SmolStr> {
        derivation::note_read(|| FactKey::NamedCallers);
        let before = std::mem::replace(&mut names.callers, self.file_callers.clone());
        let mut search = Search {
            index: self,
            visited: HashMap::default(),
            joined: Vec::new(),
        };
        if names.seeds != seeds {
            let held = std::mem::take(&mut names.reached);
            for seed in seeds.iter() {
                search.reach(&mut names.reached, InternedName::new(seed), None);
            }
            names.seeds = seeds;
            search.follow(&mut names.reached);
            let reached = &names.reached;
            return held
                .keys()
                .filter(|name| !reached.contains_key(*name))
                .chain(reached.keys().filter(|name| !held.contains_key(*name)))
                .map(|name| SmolStr::clone(name))
                .collect();
        }

        let mut rescanned = names.callers.changed_files(&before);
        let gone = names.retract_through(&rescanned);
        if !gone.is_empty() {
            rescanned.extend(
                self.file_callers
                    .iter()
                    .filter(|(_, callers)| {
                        callers
                            .functions
                            .iter()
                            .any(|function| gone.contains(&function.name))
                    })
                    .map(|(file_id, _)| file_id),
            );
        }
        for file_id in rescanned {
            let Some(callers) = self.file_callers.get(&file_id) else {
                continue;
            };
            for (name, _) in &callers.names {
                if names.reached.contains_key(name) {
                    search.visit(&mut names.reached, name, file_id, callers);
                }
            }
        }
        search.follow(&mut names.reached);

        let joined = search.joined.iter().filter(|name| !gone.contains(*name));
        let left = gone
            .iter()
            .filter(|name| !names.reached.contains_key(*name));
        joined
            .chain(left)
            .map(|name| SmolStr::clone(name))
            .collect()
    }
}

/// The names a set of seed names can be reached by: each seed, and the name
/// of every function with a reference to a name reached so far or to a local
/// bound to a function reached so far.
#[derive(Debug, Clone, Default)]
pub(crate) struct NamesReaching {
    seeds: Arc<HashSet<SmolStr>>,
    /// The callers the names were found by.
    callers: CowFileMap<FileCallers>,
    reached: CowCell<Reached>,
}

/// Each name with the reference it was reached through, `None` for a seed.
/// Following the references from any name ends at a seed.
type Reached = HashMap<InternedName, Option<Through>>;

/// A name referred to in a function of a file.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Through {
    name: InternedName,
    file_id: FileId,
}

impl NamesReaching {
    pub(crate) fn contains(&self, name: &str) -> bool {
        self.reached.contains_key(name)
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = &str> {
        self.reached.keys().map(|name| name.as_str())
    }

    /// Takes out the names reached through a reference `files`, in order, no
    /// longer have, with those reached through them.
    fn retract_through(&mut self, files: &[FileId]) -> HashSet<InternedName> {
        let mut gone = self
            .reached
            .iter()
            .filter(|(name, through)| {
                through.as_ref().is_some_and(|through| {
                    files.binary_search(&through.file_id).is_ok()
                        && !self
                            .callers
                            .get(&through.file_id)
                            .is_some_and(|callers| callers.leads(&through.name, name))
                })
            })
            .map(|(name, _)| name.clone())
            .collect::<HashSet<_>>();
        if gone.is_empty() {
            return gone;
        }
        let mut onwards: HashMap<&InternedName, Vec<&InternedName>> = HashMap::default();
        for (name, through) in self.reached.iter() {
            if let Some(through) = through {
                onwards.entry(&through.name).or_default().push(name);
            }
        }
        let mut pending = gone.iter().cloned().collect::<Vec<_>>();
        while let Some(name) = pending.pop() {
            for next in onwards.get(&name).into_iter().flatten() {
                if gone.insert((*next).clone()) {
                    pending.push((*next).clone());
                }
            }
        }
        self.reached.retain(|name, _| !gone.contains(name));
        gone
    }
}

/// A search extending a [`Reached`] along the references of `index`.
struct Search<'a> {
    index: &'a LuaReferenceIndex,
    visited: HashMap<FileId, HashSet<u32>>,
    joined: Vec<InternedName>,
}

impl Search<'_> {
    fn reach(
        &mut self,
        reached: &mut CowCell<Reached>,
        name: InternedName,
        through: Option<Through>,
    ) {
        if reached.contains_key(&name) {
            return;
        }
        self.joined.push(name.clone());
        reached.insert(name, through);
    }

    /// Reaches the functions of `file_id` that `name` leads to.
    fn visit(
        &mut self,
        reached: &mut CowCell<Reached>,
        name: &InternedName,
        file_id: FileId,
        callers: &FileCallers,
    ) {
        let mut functions = callers.of_name(name).to_vec();
        while let Some(function) = functions.pop() {
            if !self.visited.entry(file_id).or_default().insert(function) {
                continue;
            }
            let caller = &callers.functions[function as usize];
            functions.extend_from_slice(&caller.readers);
            let through = Through {
                name: name.clone(),
                file_id,
            };
            self.reach(reached, caller.name.clone(), Some(through));
        }
    }

    /// Reaches every function the joined names lead to.
    fn follow(&mut self, reached: &mut CowCell<Reached>) {
        let index = self.index;
        let mut at = 0;
        while let Some(name) = self.joined.get(at).cloned() {
            at += 1;
            let index_files = index
                .index_reference
                .get(&LuaMemberKey::Name(name.0.clone()));
            let global_files = index.global_references.get(name.as_str());
            for file_id in [index_files, global_files]
                .into_iter()
                .flatten()
                .flat_map(|sites| sites.iter().map(|(file_id, _)| file_id))
            {
                if let Some(callers) = index.file_callers.get(file_id) {
                    self.visit(reached, &name, *file_id, callers);
                }
            }
        }
    }
}
