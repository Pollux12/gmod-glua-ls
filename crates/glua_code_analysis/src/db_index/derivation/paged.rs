/// A vector in fixed-size pages: it grows a page at a time, never copying what
/// it holds and never reserving more than one page beyond its length.
#[derive(Debug, Clone)]
pub(super) struct Paged<T> {
    pages: Vec<Vec<T>>,
    len: usize,
}

pub(super) const PAGE: usize = 1 << 16;

impl<T> Default for Paged<T> {
    fn default() -> Self {
        Self {
            pages: Vec::new(),
            len: 0,
        }
    }
}

impl<T> Paged<T> {
    pub(super) fn len(&self) -> usize {
        self.len
    }

    pub(super) fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub(super) fn capacity(&self) -> usize {
        self.pages.len() * PAGE
    }

    /// Appends `value`, returning its index.
    pub(super) fn push(&mut self, value: T) -> usize {
        if self.len == self.capacity() {
            self.pages.push(Vec::with_capacity(PAGE));
        }
        self.pages.last_mut().expect("a page with room").push(value);
        self.len += 1;
        self.len - 1
    }

    pub(super) fn get(&self, index: usize) -> Option<&T> {
        (index < self.len).then(|| &self[index])
    }

    /// The pages, each holding [`PAGE`] consecutive indices.
    pub(super) fn pages(&self) -> &[Vec<T>] {
        &self.pages
    }

    /// The pages, each holding [`PAGE`] consecutive indices.
    pub(super) fn pages_mut(&mut self) -> &mut [Vec<T>] {
        &mut self.pages
    }

    pub(super) fn iter(&self) -> impl Iterator<Item = &T> {
        self.pages.iter().flatten()
    }
}

impl<T> std::ops::Index<usize> for Paged<T> {
    type Output = T;

    fn index(&self, index: usize) -> &T {
        &self.pages[index / PAGE][index % PAGE]
    }
}

impl<T> std::ops::IndexMut<usize> for Paged<T> {
    fn index_mut(&mut self, index: usize) -> &mut T {
        &mut self.pages[index / PAGE][index % PAGE]
    }
}

/// Page size for sparse per-slot tables (`1024 * 16 B = 16 KiB` for `SlotStamps`).
pub(super) const SPARSE_PAGE: usize = 1 << 10;

/// A sparse vector in fixed-size pages: pages are allocated lazily on first
/// write so incremental edits touching a small set of slots do not materialize
/// the entire workspace table.
#[derive(Debug, Clone)]
pub(super) struct SparsePaged<T> {
    pages: Vec<Box<[T]>>,
}

impl<T> Default for SparsePaged<T> {
    fn default() -> Self {
        Self { pages: Vec::new() }
    }
}

impl<T> SparsePaged<T> {
    pub(super) fn is_empty(&self) -> bool {
        self.pages.is_empty()
    }

    pub(super) fn clear_and_free(&mut self) {
        self.pages = Vec::new();
    }

    #[inline]
    pub(super) fn get(&self, index: usize) -> Option<&T> {
        let page = self.pages.get(index / SPARSE_PAGE)?;
        page.get(index % SPARSE_PAGE)
    }

    #[inline]
    pub(super) fn get_mut(&mut self, index: usize) -> Option<&mut T> {
        let page = self.pages.get_mut(index / SPARSE_PAGE)?;
        page.get_mut(index % SPARSE_PAGE)
    }

    #[inline]
    pub(super) fn slot_mut(&mut self, index: usize) -> &mut T
    where
        T: Default + Clone,
    {
        let page_idx = index / SPARSE_PAGE;
        if page_idx >= self.pages.len() {
            self.pages.resize_with(page_idx + 1, Box::default);
        }
        let page = &mut self.pages[page_idx];
        if page.is_empty() {
            *page = vec![T::default(); SPARSE_PAGE].into_boxed_slice();
        }
        &mut page[index % SPARSE_PAGE]
    }

    pub(super) fn par_update_sorted<I>(
        &mut self,
        sorted_indices: &[I],
        index_of: impl Fn(&I) -> usize + Sync,
        apply: impl Fn(&mut T) + Sync,
    ) where
        T: Default + Clone + Send,
        I: Sync,
    {
        use rayon::prelude::*;
        let Some(last) = sorted_indices.last() else {
            return;
        };
        let needed_pages = index_of(last) / SPARSE_PAGE + 1;
        if self.pages.len() < needed_pages {
            self.pages.resize_with(needed_pages, Box::default);
        }
        let mut groups = Vec::new();
        let mut start = 0;
        while start < sorted_indices.len() {
            let page_idx = index_of(&sorted_indices[start]) / SPARSE_PAGE;
            let end = start
                + sorted_indices[start..]
                    .partition_point(|item| index_of(item) / SPARSE_PAGE == page_idx);
            groups.push((page_idx, start..end));
            start = end;
        }
        let mut groups = groups.into_iter().peekable();
        let reached = self
            .pages
            .iter_mut()
            .enumerate()
            .filter_map(|(page_idx, page)| {
                groups
                    .next_if(|(target, _)| *target == page_idx)
                    .map(|(_, range)| (page, range))
            })
            .collect::<Vec<_>>();
        reached.into_par_iter().for_each(|(page, range)| {
            if page.is_empty() {
                *page = vec![T::default(); SPARSE_PAGE].into_boxed_slice();
            }
            for item in &sorted_indices[range] {
                apply(&mut page[index_of(item) % SPARSE_PAGE]);
            }
        });
    }

    pub(super) fn heap_bytes(&self) -> usize {
        self.pages.capacity() * std::mem::size_of::<Box<[T]>>()
            + self
                .pages
                .iter()
                .map(|page| page.len() * std::mem::size_of::<T>())
                .sum::<usize>()
    }
}

/// A thread-safe sparse vector in fixed-size pages (`SPARSE_PAGE` slots per
/// page): pages are initialized lazily on first access through `&self` via
/// `OnceLock`, so incremental edits touching a small set of slots only
/// materialize the few pages they hit instead of the entire workspace table.
#[derive(Debug)]
pub(super) struct AtomicSparsePaged<T> {
    pages: Vec<std::sync::OnceLock<Box<[T]>>>,
    len: usize,
}

impl<T> Default for AtomicSparsePaged<T> {
    fn default() -> Self {
        Self {
            pages: Vec::new(),
            len: 0,
        }
    }
}

impl<T: Clone> Clone for AtomicSparsePaged<T> {
    fn clone(&self) -> Self {
        let pages = self
            .pages
            .iter()
            .map(|cell| {
                let next = std::sync::OnceLock::new();
                if let Some(page) = cell.get() {
                    let _ = next.set(page.clone());
                }
                next
            })
            .collect();
        Self {
            pages,
            len: self.len,
        }
    }
}

impl<T> AtomicSparsePaged<T> {
    pub(super) fn is_empty(&self) -> bool {
        self.pages.is_empty()
    }

    pub(super) fn ensure_len(&mut self, len: usize) {
        self.len = self.len.max(len);
        let needed = self.len.div_ceil(SPARSE_PAGE);
        if self.pages.len() < needed {
            self.pages.resize_with(needed, std::sync::OnceLock::new);
        }
    }

    pub(super) fn clear_and_free(&mut self) {
        self.pages = Vec::new();
        self.len = 0;
    }

    #[inline]
    pub(super) fn get_existing(&self, index: usize) -> Option<&T> {
        let page = self.pages.get(index / SPARSE_PAGE)?.get()?;
        page.get(index % SPARSE_PAGE)
    }

    #[inline]
    pub(super) fn get_or_init(&self, index: usize) -> Option<&T>
    where
        T: Default + Clone,
    {
        if index >= self.len {
            return None;
        }
        let cell = self.pages.get(index / SPARSE_PAGE)?;
        let page = cell.get_or_init(|| vec![T::default(); SPARSE_PAGE].into_boxed_slice());
        page.get(index % SPARSE_PAGE)
    }

    pub(super) fn iter_existing(&self) -> impl Iterator<Item = (usize, &T)> {
        let len = self.len;
        self.pages
            .iter()
            .enumerate()
            .filter_map(|(page_idx, cell)| Some((page_idx, cell.get()?)))
            .flat_map(move |(page_idx, page)| {
                let base = page_idx * SPARSE_PAGE;
                let take = (len.saturating_sub(base)).min(page.len());
                page[..take]
                    .iter()
                    .enumerate()
                    .map(move |(offset, item)| (base + offset, item))
            })
    }

    pub(super) fn heap_bytes(&self) -> usize {
        self.pages.capacity() * std::mem::size_of::<std::sync::OnceLock<Box<[T]>>>()
            + self
                .pages
                .iter()
                .filter_map(|cell| cell.get())
                .map(|page| page.len() * std::mem::size_of::<T>())
                .sum::<usize>()
    }
}
