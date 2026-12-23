//! A hash map whose clones share what neither side writes.

use std::borrow::Borrow;
use std::hash::{BuildHasher, Hash};
use std::sync::{Arc, OnceLock};

use rustc_hash::{FxBuildHasher, FxHashMap};

use super::cow_shards::{MapOf, Merged, changed_entries};

type Page<K, V> = FxHashMap<K, V>;

/// The most entries a page holds on average before the pages double.
const PAGE_ENTRIES: usize = 48;

/// The most entries a map holds whole.
const WHOLE_ENTRIES: usize = 2 * PAGE_ENTRIES;

/// A map cloned to change a few of its entries. A small one is cloned whole;
/// a larger one is split into hash pages, and a clone copies only the pages
/// it writes.
///
/// Iteration order is unspecified; callers that need a stable order sort.
#[derive(Clone)]
pub enum CowMap<K, V> {
    Whole(Page<K, V>),
    Split(Box<Split<K, V>>),
}

const _: () = assert!(std::mem::size_of::<CowMap<u64, u64>>() == 32);

/// A power of two of pages, and how many entries they hold together.
#[derive(Clone)]
pub struct Split<K, V> {
    pages: Vec<Arc<Page<K, V>>>,
    len: usize,
}

fn splits() -> bool {
    static ENABLED: OnceLock<bool> = OnceLock::new();
    *ENABLED.get_or_init(|| cfg!(test) || std::env::var_os("EXP_SPLIT_MAPS").is_some())
}

/// The page of `pages` that holds `key`, from hash bits a page's own table
/// uses for neither its buckets nor its control bytes.
fn page_of<Q: Hash + ?Sized>(key: &Q, pages: usize) -> usize {
    (FxBuildHasher.hash_one(key) >> 40) as usize & (pages - 1)
}

impl<K: Eq + Hash + Clone, V: Clone> Split<K, V> {
    fn new(entries: impl IntoIterator<Item = (K, V)>, len: usize, pages: usize) -> Self {
        let mut split = vec![Page::default(); pages];
        for page in &mut split {
            page.reserve(len / pages);
        }
        for (key, value) in entries {
            split[page_of(&key, pages)].insert(key, value);
        }
        Self {
            pages: split.into_iter().map(Arc::new).collect(),
            len,
        }
    }

    fn page<Q>(&self, key: &Q) -> &Page<K, V>
    where
        K: Borrow<Q>,
        Q: Eq + Hash + ?Sized,
    {
        &self.pages[page_of(key, self.pages.len())]
    }

    fn page_mut<Q>(&mut self, key: &Q) -> &mut Page<K, V>
    where
        K: Borrow<Q>,
        Q: Eq + Hash + ?Sized,
    {
        let at = page_of(key, self.pages.len());
        Arc::make_mut(&mut self.pages[at])
    }

    fn grow(&mut self) {
        let pages = std::mem::take(&mut self.pages);
        let doubled = pages.len() * 2;
        let entries = pages.into_iter().flat_map(Arc::unwrap_or_clone);
        *self = Self::new(entries, self.len, doubled);
    }
}

impl<K, V> Default for CowMap<K, V> {
    fn default() -> Self {
        Self::Whole(Page::default())
    }
}

impl<K, V> CowMap<K, V> {
    pub(crate) fn len(&self) -> usize {
        match self {
            Self::Whole(map) => map.len(),
            Self::Split(split) => split.len,
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub(crate) fn iter(&self) -> Iter<'_, K, V> {
        let left = self.len();
        match self {
            Self::Whole(map) => Iter {
                page: map.iter(),
                pages: Default::default(),
                left,
            },
            Self::Split(split) => Iter {
                page: Default::default(),
                pages: split.pages.iter(),
                left,
            },
        }
    }

    pub(crate) fn keys(&self) -> impl Iterator<Item = &K> {
        self.iter().map(|(key, _)| key)
    }

    pub(crate) fn values(&self) -> impl Iterator<Item = &V> {
        self.iter().map(|(_, value)| value)
    }
}

impl<K: Eq + Hash + Clone, V: Clone> CowMap<K, V> {
    pub(crate) fn get<Q>(&self, key: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
        Q: Eq + Hash + ?Sized,
    {
        match self {
            Self::Whole(map) => map.get(key),
            Self::Split(split) => split.page(key).get(key),
        }
    }

    pub(crate) fn contains_key<Q>(&self, key: &Q) -> bool
    where
        K: Borrow<Q>,
        Q: Eq + Hash + ?Sized,
    {
        self.get(key).is_some()
    }

    pub(crate) fn get_mut<Q>(&mut self, key: &Q) -> Option<&mut V>
    where
        K: Borrow<Q>,
        Q: Eq + Hash + ?Sized,
    {
        match self {
            Self::Whole(map) => map.get_mut(key),
            Self::Split(split) => {
                if !split.page(key).contains_key(key) {
                    return None;
                }
                split.page_mut(key).get_mut(key)
            }
        }
    }

    /// The value at `key`, put there as the default if there is none.
    pub(crate) fn get_or_default(&mut self, key: K) -> &mut V
    where
        V: Default,
    {
        self.make_room(&key);
        match self {
            Self::Whole(map) => map.entry(key).or_default(),
            Self::Split(split) => {
                let Split { pages, len } = &mut **split;
                let at = page_of(&key, pages.len());
                Arc::make_mut(&mut pages[at]).entry(key).or_insert_with(|| {
                    *len += 1;
                    V::default()
                })
            }
        }
    }

    pub(crate) fn insert(&mut self, key: K, value: V) -> Option<V> {
        self.make_room(&key);
        match self {
            Self::Whole(map) => map.insert(key, value),
            Self::Split(split) => {
                let was = split.page_mut(&key).insert(key, value);
                split.len += usize::from(was.is_none());
                was
            }
        }
    }

    pub(crate) fn remove<Q>(&mut self, key: &Q) -> Option<V>
    where
        K: Borrow<Q>,
        Q: Eq + Hash + ?Sized,
    {
        match self {
            Self::Whole(map) => map.remove(key),
            Self::Split(split) => {
                if !split.page(key).contains_key(key) {
                    return None;
                }
                let was = split.page_mut(key).remove(key);
                split.len -= usize::from(was.is_some());
                was
            }
        }
    }

    pub(crate) fn into_entries(self) -> impl Iterator<Item = (K, V)> {
        let (map, pages) = match self {
            Self::Whole(map) => (map, Vec::new()),
            Self::Split(split) => (Page::default(), split.pages),
        };
        map.into_iter()
            .chain(pages.into_iter().flat_map(Arc::unwrap_or_clone))
    }

    pub(crate) fn iter_mut(&mut self) -> impl Iterator<Item = (&K, &mut V)> {
        self.pages_mut().into_iter().flat_map(Page::iter_mut)
    }

    pub(crate) fn retain(&mut self, mut keep: impl FnMut(&K, &mut V) -> bool) {
        let mut len = 0;
        for page in self.pages_mut() {
            page.retain(|key, value| keep(key, value));
            len += page.len();
        }
        if let Self::Split(split) = self {
            split.len = len;
        }
    }

    fn pages_mut(&mut self) -> Vec<&mut Page<K, V>> {
        match self {
            Self::Whole(map) => vec![map],
            Self::Split(split) => split.pages.iter_mut().map(Arc::make_mut).collect(),
        }
    }

    /// Splits the map further if `key` is new and leaves its pages too full.
    fn make_room(&mut self, key: &K) {
        match self {
            Self::Whole(map) => {
                if map.len() < WHOLE_ENTRIES || !splits() || map.contains_key(key) {
                    return;
                }
                let len = map.len();
                let pages = (2 * len / PAGE_ENTRIES).next_power_of_two();
                let split = Split::new(std::mem::take(map), len, pages);
                *self = Self::Split(Box::new(split));
            }
            Self::Split(split) => {
                if split.len >= split.pages.len() * PAGE_ENTRIES
                    && !split.page(key).contains_key(key)
                {
                    split.grow();
                }
            }
        }
    }
}

pub struct Iter<'a, K, V> {
    page: std::collections::hash_map::Iter<'a, K, V>,
    pages: std::slice::Iter<'a, Arc<Page<K, V>>>,
    left: usize,
}

impl<'a, K, V> Iterator for Iter<'a, K, V> {
    type Item = (&'a K, &'a V);

    fn next(&mut self) -> Option<Self::Item> {
        loop {
            if let Some(entry) = self.page.next() {
                self.left -= 1;
                return Some(entry);
            }
            self.page = self.pages.next()?.iter();
        }
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.left, Some(self.left))
    }
}

impl<K, V> ExactSizeIterator for Iter<'_, K, V> {}

impl<'a, K, V> IntoIterator for &'a CowMap<K, V> {
    type Item = (&'a K, &'a V);
    type IntoIter = Iter<'a, K, V>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<K: std::fmt::Debug, V: std::fmt::Debug> std::fmt::Debug for CowMap<K, V> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_map().entries(self.iter()).finish()
    }
}

/// Maps are equal when they hold the same entries, however each is split.
impl<K: Eq + Hash + Clone, V: Clone + PartialEq> PartialEq for CowMap<K, V> {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Split(a), Self::Split(b)) if a.pages.len() == b.pages.len() => {
                a.len == b.len
                    && a.pages
                        .iter()
                        .zip(&b.pages)
                        .all(|(a, b)| Arc::ptr_eq(a, b) || a == b)
            }
            _ => {
                self.len() == other.len()
                    && self
                        .iter()
                        .all(|(key, value)| other.get(key) == Some(value))
            }
        }
    }
}

impl<K: Eq + Hash + Clone, V: Clone + Eq> Eq for CowMap<K, V> {}

impl<K: Eq + Hash + Clone, V: Clone + PartialEq> MapOf for CowMap<K, V> {
    type Key = K;
    type Value = V;

    fn iter_of(&self) -> impl Iterator<Item = (&K, &V)> {
        self.iter()
    }

    fn len_of(&self) -> usize {
        self.len()
    }

    fn entry_of(&self, key: &K) -> Option<&V> {
        self.get(key)
    }

    fn put_entry(&mut self, key: K, value: V) {
        self.insert(key, value);
    }

    fn take_entry(&mut self, key: &K) -> Option<V> {
        self.remove(key)
    }

    fn drop_entry(&mut self, key: &K) {
        self.remove(key);
    }

    fn is_empty(&self) -> bool {
        CowMap::is_empty(self)
    }

    fn changed(
        frozen: Option<&Self>,
        fork: Option<&Self>,
        mut visit: impl FnMut(&K, Option<&V>, Option<&V>) -> Merged,
    ) -> Merged {
        match (frozen, fork) {
            (Some(Self::Split(frozen)), Some(Self::Split(fork)))
                if frozen.pages.len() == fork.pages.len() =>
            {
                for (was, now) in frozen.pages.iter().zip(&fork.pages) {
                    if !Arc::ptr_eq(was, now) {
                        changed_entries(Some(&**was), Some(&**now), &mut visit)?;
                    }
                }
                Ok(())
            }
            _ => changed_entries(frozen, fork, visit),
        }
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use super::*;
    use crate::db_index::cow_shards::{merge_map, refuse};

    fn map_of(keys: std::ops::Range<u32>) -> CowMap<u32, u32> {
        let mut map = CowMap::default();
        for key in keys {
            map.insert(key, key);
        }
        map
    }

    fn sorted(map: &CowMap<u32, u32>) -> BTreeMap<u32, u32> {
        map.iter().map(|(key, value)| (*key, *value)).collect()
    }

    fn shared_pages(a: &CowMap<u32, u32>, b: &CowMap<u32, u32>) -> (usize, usize) {
        let (CowMap::Split(a), CowMap::Split(b)) = (a, b) else {
            panic!("maps large enough to split");
        };
        let shared = a
            .pages
            .iter()
            .zip(&b.pages)
            .filter(|(a, b)| Arc::ptr_eq(a, b))
            .count();
        (shared, a.pages.len())
    }

    #[test]
    fn a_map_holds_what_a_plain_map_holds_through_every_size() {
        let mut map = CowMap::<u32, u32>::default();
        let mut plain = BTreeMap::<u32, u32>::new();
        let mut state = 7u32;
        for step in 0..20_000u32 {
            state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
            let key = (state >> 8) % (1 + step / 8);
            match state >> 29 {
                0 | 1 => assert_eq!(map.remove(&key), plain.remove(&key)),
                2 => {
                    *map.get_or_default(key) += 1;
                    *plain.entry(key).or_default() += 1;
                }
                3 => {
                    if let Some(value) = map.get_mut(&key) {
                        *value += 3;
                    }
                    if let Some(value) = plain.get_mut(&key) {
                        *value += 3;
                    }
                }
                _ => assert_eq!(map.insert(key, step), plain.insert(key, step)),
            }
            assert_eq!(map.len(), plain.len());
        }
        assert!(matches!(map, CowMap::Split(_)));
        assert_eq!(sorted(&map), plain);

        map.retain(|key, _| key % 3 == 0);
        plain.retain(|key, _| key % 3 == 0);
        assert_eq!(map.len(), plain.len());
        assert_eq!(sorted(&map), plain);
        assert_eq!(map.into_entries().collect::<BTreeMap<_, _>>(), plain);
    }

    #[test]
    fn a_clone_copies_only_the_pages_it_writes() {
        let map = map_of(0..5_000);
        let mut clone = map.clone();
        clone.remove(&9_999);
        assert_eq!(clone.get_mut(&9_999), None);
        let (shared, pages) = shared_pages(&map, &clone);
        assert_eq!(shared, pages);

        *clone.get_mut(&17).unwrap() = 0;
        assert_eq!(shared_pages(&map, &clone), (pages - 1, pages));
        assert_eq!(map.get(&17), Some(&17));
    }

    #[test]
    fn forks_of_a_split_map_merge_when_one_of_them_split_it_further() {
        let frozen = map_of(0..190);
        let mut grown = frozen.clone();
        for key in 1_000..1_100 {
            grown.insert(key, key);
        }
        let mut changed = frozen.clone();
        changed.insert(3, 30);
        changed.remove(&4);

        let mut expected = sorted(&grown);
        expected.insert(3, 30);
        expected.remove(&4);
        for forks in [[&grown, &changed], [&changed, &grown]] {
            let mut current = Some(frozen.clone());
            for fork in forks {
                merge_map(&mut current, Some(&frozen), Some(fork), refuse).unwrap();
            }
            assert_eq!(sorted(&current.unwrap()), expected);
        }
    }
}
