use rowan::{TextRange, TextSize};
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use smol_str::SmolStr;

use super::{FileReferenceBatch, LuaReferenceIndex};
use crate::{
    FileId,
    db_index::{
        LuaDeclId, LuaMemberKey,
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

    /// The names `seeds` can be reached by: each name itself, and the name of
    /// every function with a reference to a name reached so far or to a local
    /// bound to a function reached so far.
    pub(crate) fn names_reaching(&self, seeds: &HashSet<SmolStr>) -> HashSet<SmolStr> {
        derivation::note_read(|| FactKey::NamedCallers);
        let mut reached: HashSet<SmolStr> = seeds.clone();
        let mut pending: Vec<InternedName> =
            seeds.iter().map(|name| InternedName::new(name)).collect();
        let mut visited: HashMap<FileId, HashSet<u32>> = HashMap::default();
        let mut functions: Vec<u32> = Vec::new();
        while let Some(name) = pending.pop() {
            let index_files = self
                .index_reference
                .get(&LuaMemberKey::Name(name.0.clone()));
            let global_files = self.global_references.get(name.as_str());
            for file_id in [index_files, global_files]
                .into_iter()
                .flatten()
                .flat_map(HashMap::keys)
            {
                let Some(callers) = self.file_callers.get(file_id) else {
                    continue;
                };
                functions.extend_from_slice(callers.of_name(&name));
                if functions.is_empty() {
                    continue;
                }
                let visited = visited.entry(*file_id).or_default();
                while let Some(function) = functions.pop() {
                    if !visited.insert(function) {
                        continue;
                    }
                    let caller = &callers.functions[function as usize];
                    functions.extend_from_slice(&caller.readers);
                    if reached.insert(SmolStr::clone(&caller.name)) {
                        pending.push(caller.name.clone());
                    }
                }
            }
        }
        reached
    }
}
