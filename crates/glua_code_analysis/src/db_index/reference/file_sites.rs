use glua_parser::LuaSyntaxId;

use crate::{FileId, db_index::SiteList};

/// The sites a name is referenced at: each file's in source order, the files
/// in id order.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct FileSites {
    files: Vec<(FileId, SiteList<LuaSyntaxId>)>,
}

impl FileSites {
    fn find(&self, file_id: FileId) -> Result<usize, usize> {
        match self.files.last() {
            Some((last, _)) if *last < file_id => Err(self.files.len()),
            _ => self.files.binary_search_by_key(&file_id, |(file, _)| *file),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.files.is_empty()
    }

    pub fn get(&self, file_id: &FileId) -> Option<&SiteList<LuaSyntaxId>> {
        let at = self.find(*file_id).ok()?;
        Some(&self.files[at].1)
    }

    pub fn iter(&self) -> FileSitesIter<'_> {
        FileSitesIter(self.files.iter())
    }

    /// The sites of `file_id`, and whether it had none before.
    pub(super) fn file_mut(&mut self, file_id: FileId) -> (&mut SiteList<LuaSyntaxId>, bool) {
        let (at, is_new) = match self.find(file_id) {
            Ok(at) => (at, false),
            Err(at) => {
                let len = self.files.len();
                if len == self.files.capacity() {
                    self.files.reserve_exact(len / 8 + 1);
                }
                self.files.insert(at, (file_id, SiteList::default()));
                (at, true)
            }
        };
        (&mut self.files[at].1, is_new)
    }

    /// Takes out the sites of `file_ids`, which are sorted, passing each to
    /// `removed`.
    pub(super) fn remove_files(
        &mut self,
        file_ids: &[FileId],
        mut removed: impl FnMut(FileId, &LuaSyntaxId),
    ) {
        let mut remove = |file_id: FileId, sites: &SiteList<LuaSyntaxId>| {
            for site in sites {
                removed(file_id, site);
            }
        };
        if let [file_id] = file_ids {
            if let Ok(at) = self.find(*file_id) {
                let (file_id, sites) = self.files.remove(at);
                remove(file_id, &sites);
            }
            return;
        }
        self.files.retain(|(file_id, sites)| {
            let gone = file_ids.binary_search(file_id).is_ok();
            if gone {
                remove(*file_id, sites);
            }
            !gone
        });
    }
}

pub struct FileSitesIter<'a>(std::slice::Iter<'a, (FileId, SiteList<LuaSyntaxId>)>);

impl<'a> Iterator for FileSitesIter<'a> {
    type Item = (&'a FileId, &'a SiteList<LuaSyntaxId>);

    fn next(&mut self) -> Option<Self::Item> {
        self.0.next().map(|(file_id, sites)| (file_id, sites))
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.0.size_hint()
    }
}

impl<'a> IntoIterator for &'a FileSites {
    type Item = (&'a FileId, &'a SiteList<LuaSyntaxId>);
    type IntoIter = FileSitesIter<'a>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}
