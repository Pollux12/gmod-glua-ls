use rowan::{TextRange, TextSize};
use rustc_hash::FxHashMap as HashMap;

use crate::FileId;
use crate::db_index::{LuaDeclId, SiteList};

#[derive(Debug, Clone)]
pub struct FileReference {
    file_id: FileId,
    decl_references: HashMap<LuaDeclId, DeclReference>,
    /// Sorted by `(range.start(), range.end())`; every target decl belongs to `file_id`.
    references_to_decl: Vec<(TextRange, TextSize)>,
}

impl Default for FileReference {
    fn default() -> Self {
        Self::new()
    }
}

impl FileReference {
    pub fn new() -> Self {
        Self {
            file_id: FileId::new(0),
            decl_references: HashMap::default(),
            references_to_decl: Vec::new(),
        }
    }

    pub(super) fn from_parts(
        file_id: FileId,
        decl_references: HashMap<LuaDeclId, (Vec<DeclReferenceCell>, bool)>,
        references_to_decl: HashMap<TextRange, LuaDeclId>,
    ) -> Self {
        let mut compacted =
            HashMap::with_capacity_and_hasher(decl_references.len(), Default::default());
        for (decl_id, (cells, mutable)) in decl_references {
            compacted.insert(
                decl_id,
                DeclReference {
                    cells: SiteList::from(cells),
                    mutable,
                },
            );
        }
        compacted.shrink_to_fit();
        let mut refs_to_decl = references_to_decl
            .into_iter()
            .map(|(range, decl_id)| {
                debug_assert_eq!(decl_id.file_id, file_id);
                (range, decl_id.position)
            })
            .collect::<Vec<_>>();
        refs_to_decl.sort_unstable_by_key(|(range, _)| (range.start(), range.end()));
        refs_to_decl.shrink_to_fit();
        Self {
            file_id,
            decl_references: compacted,
            references_to_decl: refs_to_decl,
        }
    }

    pub fn add_decl_reference(&mut self, decl_id: LuaDeclId, range: TextRange, is_write: bool) {
        let key = (range.start(), range.end());
        let Err(at) = self
            .references_to_decl
            .binary_search_by_key(&key, |(r, _)| (r.start(), r.end()))
        else {
            return;
        };
        if self.references_to_decl.is_empty() {
            self.file_id = decl_id.file_id;
        } else {
            debug_assert_eq!(self.file_id, decl_id.file_id);
        }
        self.references_to_decl
            .insert(at, (range, decl_id.position));
        let decl_ref = DeclReferenceCell { range, is_write };

        self.decl_references
            .entry(decl_id)
            .or_default()
            .add_cell(decl_ref);
    }

    pub fn get_decl_references(&self, decl_id: &LuaDeclId) -> Option<&DeclReference> {
        self.decl_references.get(decl_id)
    }

    pub fn get_decl_references_map(&self) -> &HashMap<LuaDeclId, DeclReference> {
        &self.decl_references
    }

    pub fn get_decl_id(&self, range: &TextRange) -> Option<LuaDeclId> {
        let key = (range.start(), range.end());
        let idx = self
            .references_to_decl
            .binary_search_by_key(&key, |(r, _)| (r.start(), r.end()))
            .ok()?;
        Some(LuaDeclId::new(self.file_id, self.references_to_decl[idx].1))
    }

    /// Entries of the range → decl inverse map, in range order.
    pub fn iter_references_to_decl(&self) -> impl Iterator<Item = (TextRange, LuaDeclId)> + '_ {
        let file_id = self.file_id;
        self.references_to_decl
            .iter()
            .map(move |&(range, position)| (range, LuaDeclId::new(file_id, position)))
    }
}

#[derive(Debug, Copy, Clone, Eq, PartialEq, Hash)]
pub struct DeclReferenceCell {
    pub range: TextRange,
    pub is_write: bool,
}

#[derive(Debug, Clone, Eq, PartialEq)]
pub struct DeclReference {
    pub cells: SiteList<DeclReferenceCell>,
    pub mutable: bool,
}

impl Default for DeclReference {
    fn default() -> Self {
        Self::new()
    }
}

impl DeclReference {
    pub fn new() -> Self {
        Self {
            cells: SiteList::default(),
            mutable: false,
        }
    }

    pub fn add_cell(&mut self, cell: DeclReferenceCell) {
        if cell.is_write {
            self.mutable = true;
        }

        self.cells.push(cell);
    }

    /// Whether anything but its declaration at `decl_position` writes the
    /// variable.
    pub fn is_written_after_declaration(&self, decl_position: TextSize) -> bool {
        self.cells
            .iter()
            .any(|cell| cell.is_write && cell.range.start() != decl_position)
    }
}
