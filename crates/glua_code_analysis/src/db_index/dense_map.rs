//! A hash map whose entries sit in one array sized to them.

use std::borrow::Borrow;
use std::hash::{BuildHasher, Hash};

use hashbrown::{HashTable, hash_table};
use rustc_hash::FxBuildHasher;

fn hash_of<Q: Hash + ?Sized>(key: &Q) -> u64 {
    FxBuildHasher.hash_one(key)
}

/// A hash map for entries much larger than four bytes: only `index` pays for
/// the room a hash table leaves empty.
///
/// Iteration follows `index`, whose order depends on the keys' hashes the way
/// a plain hash map's does and not on the order entries were inserted in.
/// Callers that need a stable order sort.
#[derive(Clone)]
pub struct DenseMap<K, V> {
    entries: Vec<(K, V)>,
    /// Where each key's entry is in `entries`.
    index: HashTable<u32>,
}

impl<K, V> Default for DenseMap<K, V> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            index: HashTable::new(),
        }
    }
}

impl<K, V> DenseMap<K, V> {
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn iter(&self) -> Iter<'_, K, V> {
        Iter {
            index: self.index.iter(),
            entries: &self.entries,
        }
    }

    pub fn keys(&self) -> impl Iterator<Item = &K> {
        self.iter().map(|(key, _)| key)
    }

    pub fn values(&self) -> impl Iterator<Item = &V> {
        self.iter().map(|(_, value)| value)
    }

    pub(crate) fn iter_mut(&mut self) -> impl Iterator<Item = (&K, &mut V)> {
        let mut entries = self
            .entries
            .iter_mut()
            .map(|(key, value)| Some((&*key, value)))
            .collect::<Vec<_>>();
        self.index
            .iter()
            .filter_map(move |at| entries[*at as usize].take())
    }

    pub(crate) fn retain(&mut self, mut keep: impl FnMut(&K, &mut V) -> bool) {
        let order = self.index.iter().copied().collect::<Vec<_>>();
        let mut moved = vec![None; self.entries.len()];
        for at in order {
            let (key, value) = &mut self.entries[at as usize];
            moved[at as usize] = keep(key, value).then_some(0);
        }
        let mut kept = 0;
        let mut places = moved.iter_mut();
        self.entries.retain(|_| {
            let place = places.next().and_then(Option::as_mut);
            place.is_some_and(|place| {
                *place = kept;
                kept += 1;
                true
            })
        });
        self.index.retain(|at| {
            let place = moved[*at as usize];
            *at = place.unwrap_or(*at);
            place.is_some()
        });
    }
}

impl<K: Eq + Hash, V> DenseMap<K, V> {
    fn find<Q>(&self, hash: u64, key: &Q) -> Option<usize>
    where
        K: Borrow<Q>,
        Q: Eq + ?Sized,
    {
        self.index
            .find(hash, |at| {
                let held: &Q = self.entries[*at as usize].0.borrow();
                held == key
            })
            .map(|at| *at as usize)
    }

    pub(crate) fn get_key_value<Q>(&self, key: &Q) -> Option<(&K, &V)>
    where
        K: Borrow<Q>,
        Q: Eq + Hash + ?Sized,
    {
        if self.entries.is_empty() {
            return None;
        }
        let (key, value) = &self.entries[self.find(hash_of(key), key)?];
        Some((key, value))
    }

    pub fn get<Q>(&self, key: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
        Q: Eq + Hash + ?Sized,
    {
        self.get_key_value(key).map(|(_, value)| value)
    }

    pub fn contains_key<Q>(&self, key: &Q) -> bool
    where
        K: Borrow<Q>,
        Q: Eq + Hash + ?Sized,
    {
        self.get_key_value(key).is_some()
    }

    pub(crate) fn get_mut<Q>(&mut self, key: &Q) -> Option<&mut V>
    where
        K: Borrow<Q>,
        Q: Eq + Hash + ?Sized,
    {
        let at = self.find(hash_of(key), key)?;
        Some(&mut self.entries[at].1)
    }

    pub(crate) fn entry(&mut self, key: K) -> Entry<'_, K, V> {
        let hash = hash_of(&key);
        match self.find(hash, &key) {
            Some(at) => Entry::Occupied(OccupiedEntry { map: self, at }),
            None => Entry::Vacant(VacantEntry {
                map: self,
                hash,
                key,
            }),
        }
    }

    pub(crate) fn insert(&mut self, key: K, value: V) -> Option<V> {
        match self.entry(key) {
            Entry::Occupied(mut entry) => Some(entry.insert(value)),
            Entry::Vacant(entry) => {
                entry.insert(value);
                None
            }
        }
    }

    /// Adds an entry the map does not hold, returning where.
    fn push(&mut self, hash: u64, key: K, value: V) -> usize {
        let at = self.entries.len();
        if at == self.entries.capacity() {
            self.entries.reserve_exact(at / 8 + 1);
        }
        let place = u32::try_from(at).expect("a map's entries are counted in 32 bits");
        self.entries.push((key, value));
        let entries = &self.entries;
        self.index
            .insert_unique(hash, place, |at| hash_of(&entries[*at as usize].0));
        at
    }

    pub(crate) fn remove<Q>(&mut self, key: &Q) -> Option<V>
    where
        K: Borrow<Q>,
        Q: Eq + Hash + ?Sized,
    {
        let at = self.find(hash_of(key), key)?;
        Some(self.remove_at(at))
    }

    fn remove_at(&mut self, at: usize) -> V {
        let hash = hash_of(&self.entries[at].0);
        if let Ok(place) = self.index.find_entry(hash, |place| *place as usize == at) {
            place.remove();
        }
        let (_, value) = self.entries.swap_remove(at);
        if let Some((moved, _)) = self.entries.get(at) {
            let was = self.entries.len();
            if let Some(place) = self
                .index
                .find_mut(hash_of(moved), |place| *place as usize == was)
            {
                *place = at as u32;
            }
        }
        value
    }

    pub(crate) fn reserve(&mut self, additional: usize) {
        self.entries.reserve_exact(additional);
        let entries = &self.entries;
        self.index
            .reserve(additional, |at| hash_of(&entries[*at as usize].0));
    }

    pub(crate) fn shrink_to_fit(&mut self) {
        self.entries.shrink_to_fit();
        let entries = &self.entries;
        self.index
            .shrink_to_fit(|at| hash_of(&entries[*at as usize].0));
    }
}

pub(crate) enum Entry<'a, K, V> {
    Occupied(OccupiedEntry<'a, K, V>),
    Vacant(VacantEntry<'a, K, V>),
}

pub(crate) struct OccupiedEntry<'a, K, V> {
    map: &'a mut DenseMap<K, V>,
    at: usize,
}

pub(crate) struct VacantEntry<'a, K, V> {
    map: &'a mut DenseMap<K, V>,
    hash: u64,
    key: K,
}

impl<'a, K: Eq + Hash, V> Entry<'a, K, V> {
    pub(crate) fn or_insert_with(self, value: impl FnOnce() -> V) -> &'a mut V {
        match self {
            Self::Occupied(entry) => entry.into_mut(),
            Self::Vacant(entry) => entry.insert(value()),
        }
    }

    pub(crate) fn or_insert(self, value: V) -> &'a mut V {
        self.or_insert_with(|| value)
    }

    pub(crate) fn or_default(self) -> &'a mut V
    where
        V: Default,
    {
        self.or_insert_with(V::default)
    }
}

impl<'a, K: Eq + Hash, V> OccupiedEntry<'a, K, V> {
    pub(crate) fn get_mut(&mut self) -> &mut V {
        &mut self.map.entries[self.at].1
    }

    pub(crate) fn into_mut(self) -> &'a mut V {
        &mut self.map.entries[self.at].1
    }

    pub(crate) fn insert(&mut self, value: V) -> V {
        std::mem::replace(self.get_mut(), value)
    }

    pub(crate) fn remove(self) -> V {
        self.map.remove_at(self.at)
    }
}

impl<'a, K: Eq + Hash, V> VacantEntry<'a, K, V> {
    pub(crate) fn key(&self) -> &K {
        &self.key
    }

    pub(crate) fn insert(self, value: V) -> &'a mut V {
        self.insert_entry(value).into_mut()
    }

    pub(crate) fn insert_entry(self, value: V) -> OccupiedEntry<'a, K, V> {
        let Self { map, hash, key } = self;
        let at = map.push(hash, key, value);
        OccupiedEntry { map, at }
    }
}

pub struct Iter<'a, K, V> {
    index: hash_table::Iter<'a, u32>,
    entries: &'a [(K, V)],
}

impl<K, V> Default for Iter<'_, K, V> {
    fn default() -> Self {
        Self {
            index: Default::default(),
            entries: &[],
        }
    }
}

impl<'a, K, V> Iterator for Iter<'a, K, V> {
    type Item = (&'a K, &'a V);

    fn next(&mut self) -> Option<Self::Item> {
        let (key, value) = &self.entries[*self.index.next()? as usize];
        Some((key, value))
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.index.size_hint()
    }
}

impl<K, V> ExactSizeIterator for Iter<'_, K, V> {}

pub struct IntoIter<K, V> {
    index: hash_table::IntoIter<u32>,
    entries: Vec<Option<(K, V)>>,
}

impl<K, V> Iterator for IntoIter<K, V> {
    type Item = (K, V);

    fn next(&mut self) -> Option<Self::Item> {
        self.entries[self.index.next()? as usize].take()
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.index.size_hint()
    }
}

impl<K, V> IntoIterator for DenseMap<K, V> {
    type Item = (K, V);
    type IntoIter = IntoIter<K, V>;

    fn into_iter(self) -> Self::IntoIter {
        IntoIter {
            index: self.index.into_iter(),
            entries: self.entries.into_iter().map(Some).collect(),
        }
    }
}

impl<'a, K, V> IntoIterator for &'a DenseMap<K, V> {
    type Item = (&'a K, &'a V);
    type IntoIter = Iter<'a, K, V>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<K: Eq + Hash, V> Extend<(K, V)> for DenseMap<K, V> {
    fn extend<I: IntoIterator<Item = (K, V)>>(&mut self, entries: I) {
        let entries = entries.into_iter();
        if self.is_empty() {
            self.reserve(entries.size_hint().0);
        }
        for (key, value) in entries {
            self.insert(key, value);
        }
    }
}

impl<K: Eq + Hash, V: PartialEq> PartialEq for DenseMap<K, V> {
    fn eq(&self, other: &Self) -> bool {
        self.len() == other.len()
            && self
                .iter()
                .all(|(key, value)| other.get(key) == Some(value))
    }
}

impl<K: std::fmt::Debug, V: std::fmt::Debug> std::fmt::Debug for DenseMap<K, V> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_map().entries(self.iter()).finish()
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use super::*;

    #[test]
    fn a_map_holds_what_a_plain_map_holds() {
        let mut map = DenseMap::<u32, u32>::default();
        let mut plain = BTreeMap::<u32, u32>::new();
        let mut state = 7u32;
        for step in 0..20_000u32 {
            state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
            let key = (state >> 8) % (1 + step / 16);
            match state >> 29 {
                0 | 1 => assert_eq!(map.remove(&key), plain.remove(&key)),
                2 => {
                    *map.entry(key).or_default() += 1;
                    *plain.entry(key).or_default() += 1;
                }
                3 => {
                    if let Entry::Occupied(entry) = map.entry(key) {
                        assert_eq!(Some(entry.remove()), plain.remove(&key));
                    }
                }
                4 if step % 64 == 0 => {
                    map.retain(|key, value| {
                        *value += 1;
                        key % 5 != 0
                    });
                    plain.retain(|key, value| {
                        *value += 1;
                        key % 5 != 0
                    });
                    map.shrink_to_fit();
                }
                _ => assert_eq!(map.insert(key, step), plain.insert(key, step)),
            }
            assert_eq!(map.len(), plain.len());
            assert_eq!(map.get(&key), plain.get(&key));
        }
        for (_, value) in map.iter_mut() {
            *value += 1;
        }
        for value in plain.values_mut() {
            *value += 1;
        }
        let sorted = |map: &DenseMap<u32, u32>| {
            map.iter()
                .map(|(key, value)| (*key, *value))
                .collect::<BTreeMap<_, _>>()
        };
        assert!(plain.len() > 100);
        assert_eq!(sorted(&map), plain);
        assert_eq!(map.into_iter().collect::<BTreeMap<_, _>>(), plain);
    }
}
