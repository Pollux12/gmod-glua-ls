//! Copy-on-write storage for index state, so an index clones by bumping
//! reference counts.
//!
//! A [`CowShards`] keeps a file-owned key in its file's shard and a
//! workspace-owned key in one of [`PAGES`] hash pages. Shards sit behind
//! `Arc`s, so a clone or a [`CowShards::fork`] costs reference-count bumps,
//! and a fork copies only the entries it writes. A [`CowCell`] holds a
//! whole value behind one `Arc`, for state small enough to copy whole or
//! written only outside the tasks that fork the index.

use std::borrow::Borrow;
use std::collections::hash_map;
use std::hash::{BuildHasher, Hash};
use std::sync::Arc;

use rustc_hash::{FxBuildHasher, FxHashMap, FxHashSet};

use crate::db_index::dense_map::{self, DenseMap, Entry};
use crate::db_index::derivation::DerivationId;
use crate::{
    DynamicFieldOwner, FileId, GlobalId, InFiled, LuaDeclId, LuaDefinitionId, LuaMemberId,
    LuaMemberKey, LuaMemberOwner, LuaOperatorId, LuaOperatorOwner, LuaSignatureId, LuaTypeDeclId,
    LuaTypeOwner,
};

/// The number of hash pages workspace-owned keys are spread over.
const PAGES: usize = 4096;

/// The slot table grows in steps of this many slots.
const SLOT_CHUNK: usize = 256;

/// Which shard owns a key.
pub(crate) enum ShardOwner {
    File(FileId),
    Workspace,
}

pub(crate) trait ShardKey: Eq + Hash {
    /// Whether a key may be workspace-owned and so need the hash pages.
    const PAGED: bool = true;

    fn shard_owner(&self) -> ShardOwner;
}

impl ShardKey for FileId {
    const PAGED: bool = false;

    fn shard_owner(&self) -> ShardOwner {
        ShardOwner::File(*self)
    }
}

impl ShardKey for str {
    fn shard_owner(&self) -> ShardOwner {
        ShardOwner::Workspace
    }
}

impl ShardKey for String {
    fn shard_owner(&self) -> ShardOwner {
        ShardOwner::Workspace
    }
}

impl ShardKey for smol_str::SmolStr {
    fn shard_owner(&self) -> ShardOwner {
        ShardOwner::Workspace
    }
}

impl ShardKey for LuaTypeOwner {
    const PAGED: bool = false;

    fn shard_owner(&self) -> ShardOwner {
        ShardOwner::File(self.get_file_id())
    }
}

impl ShardKey for crate::db_index::r#type::CompactTypeOwner {
    const PAGED: bool = false;

    fn shard_owner(&self) -> ShardOwner {
        ShardOwner::File(self.get_file_id())
    }
}

impl ShardKey for LuaMemberId {
    const PAGED: bool = false;

    fn shard_owner(&self) -> ShardOwner {
        ShardOwner::File(self.file_id)
    }
}

impl ShardKey for LuaMemberOwner {
    fn shard_owner(&self) -> ShardOwner {
        match self {
            LuaMemberOwner::Element(site) => ShardOwner::File(site.file_id),
            _ => ShardOwner::Workspace,
        }
    }
}

impl ShardKey for LuaMemberKey {
    fn shard_owner(&self) -> ShardOwner {
        ShardOwner::Workspace
    }
}

/// Keys that name a file's position, or are owned by one file, live in that
/// file's shard.
macro_rules! file_keys {
    ($($ty:ty => |$key:ident| $file:expr;)*) => {
        $(impl ShardKey for $ty {
            const PAGED: bool = false;

            fn shard_owner(&self) -> ShardOwner {
                let $key = self;
                ShardOwner::File($file)
            }
        })*
    };
}

/// Keys that several files contribute to live in a hash page.
macro_rules! workspace_keys {
    ($($ty:ty),* $(,)?) => {
        $(impl ShardKey for $ty {
            fn shard_owner(&self) -> ShardOwner {
                ShardOwner::Workspace
            }
        })*
    };
}

file_keys! {
    LuaDeclId => |key| key.file_id;
    LuaSignatureId => |key| key.get_file_id();
    LuaOperatorId => |key| key.file_id;
    crate::db_index::signature::LuaInferredGuardOwner => |key| key.source_file_id();
    LuaDefinitionId => |key| key.file_id();
    DerivationId => |key| key.file_id;
    (LuaSignatureId, super::call_site_param::ParamKey) => |key| key.0.get_file_id();
    (FileId, rowan::TextSize) => |key| key.0;
    (FileId, rowan::TextRange) => |key| key.0;
    (LuaTypeDeclId, FileId, rowan::TextRange) => |key| key.1;
    (LuaTypeDeclId, InFiled<crate::LuaSuperType>) => |key| key.1.file_id;
    (GlobalId, crate::db_index::member::GlobalPathClassCandidate) => |key| key.1.file_id();
}

workspace_keys!(
    LuaTypeDeclId,
    GlobalId,
    crate::db_index::intern::InternedName,
    crate::LuaPropertyId,
    crate::db_index::derivation::CallRoleKey,
);

impl ShardKey for crate::LuaSemanticDeclId {
    fn shard_owner(&self) -> ShardOwner {
        self.get_file_id()
            .map_or(ShardOwner::Workspace, ShardOwner::File)
    }
}

impl ShardKey for InFiled<rowan::TextRange> {
    const PAGED: bool = false;

    fn shard_owner(&self) -> ShardOwner {
        ShardOwner::File(self.file_id)
    }
}

impl ShardKey for crate::TypeCacheRef {
    fn shard_owner(&self) -> ShardOwner {
        self.file_id()
            .map_or(ShardOwner::Workspace, ShardOwner::File)
    }
}

impl ShardKey for DynamicFieldOwner {
    fn shard_owner(&self) -> ShardOwner {
        match self {
            DynamicFieldOwner::Table(site) => ShardOwner::File(site.file_id),
            _ => ShardOwner::Workspace,
        }
    }
}

impl ShardKey for LuaOperatorOwner {
    fn shard_owner(&self) -> ShardOwner {
        match self {
            LuaOperatorOwner::Table(site) => ShardOwner::File(site.file_id),
            LuaOperatorOwner::Type(_) => ShardOwner::Workspace,
        }
    }
}

impl ShardKey for (LuaMemberOwner, LuaMemberKey) {
    fn shard_owner(&self) -> ShardOwner {
        self.0.shard_owner()
    }
}

/// A map whose keys are all file-owned has no hash pages in front of its
/// file shards.
fn file_slot<K: ShardKey + ?Sized>(file_id: FileId) -> usize {
    let pages = if K::PAGED { PAGES } else { 0 };
    pages + file_id.id as usize
}

#[inline]
fn slot_and_hash<K: ShardKey + ?Sized>(key: &K) -> (usize, Option<u64>) {
    match key.shard_owner() {
        ShardOwner::File(file_id) => (file_slot::<K>(file_id), None),
        // The low bits pick the bucket inside a shard's table and the top
        // seven its control byte, so the page comes from bits in between.
        ShardOwner::Workspace => {
            let hash = FxBuildHasher.hash_one(key);
            ((hash >> 40) as usize % PAGES, Some(hash))
        }
    }
}

#[inline]
fn slot_of<K: ShardKey + ?Sized>(key: &K) -> usize {
    slot_and_hash(key).0
}

/// Sparse per-slot override map optimized for 0 or 1 dirty slots (the common
/// case on worker task forks for file-owned maps).
#[derive(Clone, Default)]
enum DirtyMap<V> {
    #[default]
    Empty,
    One(u32, V),
    Many(Box<FxHashMap<u32, V>>),
}

impl<V> DirtyMap<V> {
    #[inline]
    fn is_empty(&self) -> bool {
        matches!(self, Self::Empty)
    }

    #[cfg(test)]
    fn len(&self) -> usize {
        match self {
            Self::Empty => 0,
            Self::One(..) => 1,
            Self::Many(map) => map.len(),
        }
    }

    #[inline]
    fn get(&self, key: &u32) -> Option<&V> {
        match self {
            Self::Empty => None,
            Self::One(k, v) => (*k == *key).then_some(v),
            Self::Many(map) => map.get(key),
        }
    }

    #[inline]
    fn contains_key(&self, key: &u32) -> bool {
        self.get(key).is_some()
    }

    fn clear(&mut self) {
        *self = Self::Empty;
    }

    fn insert(&mut self, key: u32, value: V) -> Option<V> {
        match self {
            Self::Empty => {
                *self = Self::One(key, value);
                None
            }
            Self::One(k, v) => {
                if *k == key {
                    Some(std::mem::replace(v, value))
                } else {
                    let Self::One(old_k, old_v) = std::mem::replace(self, Self::Empty) else {
                        unreachable!()
                    };
                    let mut map = FxHashMap::with_capacity_and_hasher(4, Default::default());
                    map.insert(old_k, old_v);
                    map.insert(key, value);
                    *self = Self::Many(Box::new(map));
                    None
                }
            }
            Self::Many(map) => map.insert(key, value),
        }
    }

    fn remove(&mut self, key: &u32) -> Option<V> {
        match self {
            Self::Empty => None,
            Self::One(k, _) if *k == *key => match std::mem::replace(self, Self::Empty) {
                Self::One(_, v) => Some(v),
                _ => unreachable!(),
            },
            Self::One(..) => None,
            Self::Many(map) => {
                let removed = map.remove(key);
                if map.is_empty() {
                    *self = Self::Empty;
                }
                removed
            }
        }
    }

    fn get_or_insert_with(&mut self, key: u32, f: impl FnOnce() -> V) -> &mut V {
        match self {
            Self::Empty => {
                *self = Self::One(key, f());
                let Self::One(_, v) = self else {
                    unreachable!()
                };
                v
            }
            Self::One(k, _) if *k == key => {
                let Self::One(_, v) = self else {
                    unreachable!()
                };
                v
            }
            Self::One(..) => {
                let Self::One(old_k, old_v) = std::mem::replace(self, Self::Empty) else {
                    unreachable!()
                };
                let mut map = FxHashMap::with_capacity_and_hasher(4, Default::default());
                map.insert(old_k, old_v);
                *self = Self::Many(Box::new(map));
                let Self::Many(map) = self else {
                    unreachable!()
                };
                map.entry(key).or_insert_with(f)
            }
            Self::Many(map) => map.entry(key).or_insert_with(f),
        }
    }

    fn get_or_insert_default(&mut self, key: u32) -> &mut V
    where
        V: Default,
    {
        self.get_or_insert_with(key, V::default)
    }

    fn iter(&self) -> DirtyIter<'_, V> {
        match self {
            Self::Empty => DirtyIter::One(None),
            Self::One(k, v) => DirtyIter::One(Some((k, v))),
            Self::Many(map) => DirtyIter::Many(map.iter()),
        }
    }

    fn iter_mut(&mut self) -> DirtyIterMut<'_, V> {
        match self {
            Self::Empty => DirtyIterMut::One(None),
            Self::One(k, v) => DirtyIterMut::One(Some((k, v))),
            Self::Many(map) => DirtyIterMut::Many(map.iter_mut()),
        }
    }

    fn keys(&self) -> impl Iterator<Item = &u32> {
        self.iter().map(|(k, _)| k)
    }
}

enum DirtyIter<'a, V> {
    One(Option<(&'a u32, &'a V)>),
    Many(hash_map::Iter<'a, u32, V>),
}

impl<'a, V> Iterator for DirtyIter<'a, V> {
    type Item = (&'a u32, &'a V);

    fn next(&mut self) -> Option<Self::Item> {
        match self {
            Self::One(item) => item.take(),
            Self::Many(iter) => iter.next(),
        }
    }
}

enum DirtyIterMut<'a, V> {
    One(Option<(&'a u32, &'a mut V)>),
    Many(hash_map::IterMut<'a, u32, V>),
}

impl<'a, V> Iterator for DirtyIterMut<'a, V> {
    type Item = (&'a u32, &'a mut V);

    fn next(&mut self) -> Option<Self::Item> {
        match self {
            Self::One(item) => item.take(),
            Self::Many(iter) => iter.next(),
        }
    }
}

enum DirtyIntoIter<V> {
    One(Option<(u32, V)>),
    Many(hash_map::IntoIter<u32, V>),
}

impl<V> Iterator for DirtyIntoIter<V> {
    type Item = (u32, V);

    fn next(&mut self) -> Option<Self::Item> {
        match self {
            Self::One(item) => item.take(),
            Self::Many(iter) => iter.next(),
        }
    }
}

impl<V> IntoIterator for DirtyMap<V> {
    type Item = (u32, V);
    type IntoIter = DirtyIntoIter<V>;

    fn into_iter(self) -> Self::IntoIter {
        match self {
            Self::Empty => DirtyIntoIter::One(None),
            Self::One(k, v) => DirtyIntoIter::One(Some((k, v))),
            Self::Many(map) => DirtyIntoIter::Many(map.into_iter()),
        }
    }
}

impl<V> Extend<(u32, V)> for DirtyMap<V> {
    fn extend<I: IntoIterator<Item = (u32, V)>>(&mut self, iter: I) {
        for (k, v) in iter {
            self.insert(k, v);
        }
    }
}

type Shard<K, V> = DenseMap<K, V>;

/// What a map wrote over the shard its slot table holds at one slot. A key
/// both `written` and held by that shard is hidden too, so the shard's
/// entries that still show and the written ones never share a key.
#[derive(Clone)]
struct Delta<K, V> {
    written: Shard<K, V>,
    hidden: Hidden<K>,
}

/// The keys of the shard under a [`Delta`] that it replaced or removed.
#[derive(Clone)]
enum Hidden<K> {
    Keys(FxHashSet<K>),
    All,
}

impl<K, V> Default for Delta<K, V> {
    fn default() -> Self {
        Self {
            written: Shard::default(),
            hidden: Hidden::Keys(FxHashSet::default()),
        }
    }
}

impl<K: Eq + Hash + Clone> Hidden<K> {
    fn contains<Q>(&self, key: &Q) -> bool
    where
        K: Borrow<Q>,
        Q: Eq + Hash + ?Sized,
    {
        match self {
            Self::Keys(keys) => keys.contains(key),
            Self::All => true,
        }
    }

    /// Hides `key` of `base`, returning its entry if it still showed.
    fn hide<'a, V, Q>(&mut self, base: Option<&'a Shard<K, V>>, key: &Q) -> Option<(&'a K, &'a V)>
    where
        K: Borrow<Q>,
        Q: Eq + Hash + ?Sized,
    {
        let Self::Keys(keys) = self else {
            return None;
        };
        let base = base?;
        let (held, value) = base.get_key_value(key)?;
        if keys.contains(key) {
            return None;
        }
        if keys.len() + 1 == base.len() {
            *self = Self::All;
        } else {
            keys.insert(held.clone());
        }
        Some((held, value))
    }
}

impl<K: Eq + Hash + Clone, V: Clone> Delta<K, V> {
    /// Copies every entry of `base` that still shows, leaving the whole shard
    /// in `written`.
    fn write_whole(&mut self, base: Option<&Shard<K, V>>) -> &mut Shard<K, V> {
        if let Hidden::Keys(hidden) = &self.hidden {
            if let Some(base) = base {
                if hidden.is_empty() && self.written.is_empty() {
                    self.written = base.clone();
                } else {
                    let shown = base.iter().filter(|(key, _)| !hidden.contains(*key));
                    self.written
                        .extend(shown.map(|(key, value)| (key.clone(), value.clone())));
                }
            }
            self.hidden = Hidden::All;
        }
        &mut self.written
    }
}

/// The entries a map holds at one slot: its slot table's shard under what it
/// wrote over it.
struct ShardView<'a, K, V> {
    base: Option<&'a Arc<Shard<K, V>>>,
    delta: Option<&'a Arc<Delta<K, V>>>,
}

impl<K, V> Clone for ShardView<'_, K, V> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<K, V> Copy for ShardView<'_, K, V> {}

impl<'a, K, V> ShardView<'a, K, V> {
    /// Whether both maps hold the slot in the same storage.
    fn same(&self, other: &ShardView<'_, K, V>) -> bool {
        fn same_arc<T>(a: Option<&Arc<T>>, b: Option<&Arc<T>>) -> bool {
            match (a, b) {
                (Some(a), Some(b)) => Arc::ptr_eq(a, b),
                (None, None) => true,
                _ => false,
            }
        }
        same_arc(self.base, other.base) && same_arc(self.delta, other.delta)
    }

    fn len(&self) -> usize {
        let base = self.base.map_or(0, |base| base.len());
        match self.delta {
            None => base,
            Some(delta) => {
                delta.written.len()
                    + match &delta.hidden {
                        Hidden::Keys(hidden) => base - hidden.len(),
                        Hidden::All => 0,
                    }
            }
        }
    }

    fn iter(&self) -> ShardIter<'a, K, V> {
        let written = self
            .delta
            .map_or_else(Default::default, |delta| delta.written.iter());
        let hidden = self.delta.map(|delta| &delta.hidden);
        let base = match hidden {
            Some(Hidden::All) => None,
            _ => self.base,
        };
        ShardIter {
            base: base.map_or_else(Default::default, |base| base.iter()),
            hidden: match hidden {
                Some(Hidden::Keys(keys)) if !keys.is_empty() => Some(keys),
                _ => None,
            },
            written,
            left: self.len(),
        }
    }
}

impl<'a, K: Eq + Hash + Clone, V> ShardView<'a, K, V> {
    #[inline]
    fn get_with_hash<Q>(&self, key: &Q, hash: Option<u64>) -> Option<&'a V>
    where
        K: Borrow<Q>,
        Q: Eq + Hash + ?Sized,
    {
        let lookup = |shard: &'a Shard<K, V>| match hash {
            Some(hash) => shard.get_with_hash(hash, key),
            None => shard.get(key),
        };
        let Some(delta) = self.delta else {
            return lookup(self.base?);
        };
        if let Some(value) = lookup(&delta.written) {
            return Some(value);
        }
        if matches!(delta.hidden, Hidden::All) {
            return None;
        }
        let value = lookup(self.base?)?;
        (!delta.hidden.contains(key)).then_some(value)
    }

    #[inline]
    fn get<Q>(&self, key: &Q) -> Option<&'a V>
    where
        K: Borrow<Q>,
        Q: Eq + Hash + ?Sized,
    {
        self.get_with_hash(key, None)
    }

    #[inline]
    fn contains_key_with_hash<Q>(&self, key: &Q, hash: Option<u64>) -> bool
    where
        K: Borrow<Q>,
        Q: Eq + Hash + ?Sized,
    {
        self.get_with_hash(key, hash).is_some()
    }

    /// Adds to `removed` the keys `self` holds that `now`, whose delta was
    /// forked from `self`, does not.
    fn list_removed_by(&self, now: &Delta<K, V>, removed: &mut Vec<K>) {
        if let (Hidden::Keys(hidden), None) = (&now.hidden, self.delta) {
            for key in hidden {
                if !now.written.contains_key(key) {
                    removed.push(key.clone());
                }
            }
            return;
        }
        for (key, _) in self.iter() {
            let kept = now.written.contains_key(key)
                || (!now.hidden.contains(key)
                    && self.base.is_some_and(|base| base.contains_key(key)));
            if !kept {
                removed.push(key.clone());
            }
        }
    }
}

/// The entries of a [`ShardView`].
pub(crate) struct ShardIter<'a, K, V> {
    base: dense_map::Iter<'a, K, V>,
    hidden: Option<&'a FxHashSet<K>>,
    written: dense_map::Iter<'a, K, V>,
    left: usize,
}

impl<K, V> Default for ShardIter<'_, K, V> {
    fn default() -> Self {
        Self {
            base: Default::default(),
            hidden: None,
            written: Default::default(),
            left: 0,
        }
    }
}

impl<'a, K: Eq + Hash, V> Iterator for ShardIter<'a, K, V> {
    type Item = (&'a K, &'a V);

    fn next(&mut self) -> Option<Self::Item> {
        let next = match self.hidden {
            None => self.base.next(),
            Some(hidden) => self.base.find(|(key, _)| !hidden.contains(*key)),
        }
        .or_else(|| self.written.next())?;
        self.left -= 1;
        Some(next)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.left, Some(self.left))
    }
}

impl<K: Eq + Hash, V> ExactSizeIterator for ShardIter<'_, K, V> {}

/// The entries of one slot for writing: the slot table's own shard, or what
/// the map writes over it.
enum ShardMut<'a, K, V> {
    Held(&'a mut Shard<K, V>),
    Over(Option<&'a Shard<K, V>>, &'a mut Delta<K, V>),
}

impl<'a, K: Eq + Hash + Clone, V: Clone> ShardMut<'a, K, V> {
    fn get(&self, key: &K) -> Option<&V> {
        match self {
            Self::Held(shard) => shard.get(key),
            Self::Over(base, delta) => delta.written.get(key).or_else(|| {
                let value = base.as_ref()?.get(key)?;
                (!delta.hidden.contains(key)).then_some(value)
            }),
        }
    }

    fn insert(self, key: K, value: V) -> Option<V> {
        match self {
            Self::Held(shard) => shard.insert(key, value),
            Self::Over(base, Delta { written, hidden }) => match written.entry(key) {
                Entry::Occupied(mut entry) => Some(entry.insert(value)),
                Entry::Vacant(entry) => {
                    let was = hidden.hide(base, entry.key()).map(|(_, was)| was.clone());
                    entry.insert(value);
                    was
                }
            },
        }
    }

    fn remove<Q>(&mut self, key: &Q) -> Option<V>
    where
        K: Borrow<Q>,
        Q: Eq + Hash + ?Sized,
    {
        match self {
            Self::Held(shard) => shard.remove(key),
            Self::Over(base, delta) => delta
                .written
                .remove(key)
                .or_else(|| delta.hidden.hide(*base, key).map(|(_, was)| was.clone())),
        }
    }

    /// Stores `value` at `key`, or removes the key.
    fn set(&mut self, key: K, value: Option<V>) {
        match (self, value) {
            (Self::Held(shard), Some(value)) => {
                shard.insert(key, value);
            }
            (Self::Held(shard), None) => {
                shard.remove(&key);
            }
            (Self::Over(base, delta), value) => {
                delta.hidden.hide(*base, &key);
                match value {
                    Some(value) => delta.written.insert(key, value),
                    None => delta.written.remove(&key),
                };
            }
        }
    }

    fn into_mut<Q>(self, key: &Q) -> Option<&'a mut V>
    where
        K: Borrow<Q>,
        Q: Eq + Hash + ?Sized,
    {
        match self {
            Self::Held(shard) => shard.get_mut(key),
            Self::Over(base, Delta { written, hidden }) => {
                if !written.contains_key(key) {
                    let (key, value) = hidden.hide(base, key)?;
                    written.insert(key.clone(), value.clone());
                }
                written.get_mut(key)
            }
        }
    }

    fn into_entry(self, key: K) -> Entry<'a, K, V> {
        match self {
            Self::Held(shard) => shard.entry(key),
            Self::Over(base, Delta { written, hidden }) => match written.entry(key) {
                Entry::Vacant(entry) => match hidden.hide(base, entry.key()) {
                    Some((_, value)) => Entry::Occupied(entry.insert_entry(value.clone())),
                    None => Entry::Vacant(entry),
                },
                occupied => occupied,
            },
        }
    }

    /// Every entry of the slot, writable.
    fn into_whole(self) -> &'a mut Shard<K, V> {
        match self {
            Self::Held(shard) => shard,
            Self::Over(base, delta) => delta.write_whole(base),
        }
    }

    /// Takes in what `fork`, forked from `was`, changed, merging with `merge`
    /// each key both sides changed. Returns whether a key both changed, to
    /// other values, was refused or had no merge; the fork's value replaces
    /// it. Every key both changed, to other values, goes to `both`.
    fn take_in(
        &mut self,
        was: ShardView<'_, K, V>,
        fork: Arc<Delta<K, V>>,
        merge: Option<Merge<V>>,
        mut both: Option<&mut Vec<K>>,
    ) -> bool
    where
        V: PartialEq,
    {
        let mut removed = Vec::new();
        was.list_removed_by(&fork, &mut removed);
        let mut conflicted = false;
        for (key, value) in owned(fork).written {
            conflicted |= self.take_change(was, key, Some(value), merge, both.as_deref_mut());
        }
        for key in removed {
            conflicted |= self.take_change(was, key, None, merge, both.as_deref_mut());
        }
        conflicted
    }

    /// Takes in `value`, what a fork of `was` left at `key`, as
    /// [`Self::take_in`] does. Returns whether it conflicted.
    fn take_change(
        &mut self,
        was: ShardView<'_, K, V>,
        key: K,
        value: Option<V>,
        merge: Option<Merge<V>>,
        both: Option<&mut Vec<K>>,
    ) -> bool
    where
        V: PartialEq,
    {
        let before = was.get(&key);
        if before == value.as_ref() {
            return false;
        }
        let now = self.get(&key);
        let identical = now == value.as_ref();
        if now == before {
            self.set(key, value);
            return false;
        }
        if !identical && let Some(both) = both {
            both.push(key.clone());
        }
        let Some(merge) = merge else {
            if !identical {
                self.set(key, value);
            }
            return !identical;
        };
        // Merged even when both wrote the same value: two tasks' equal
        // sums are two changes.
        let mut merged = self.remove(&key);
        match merge(&mut merged, before, value.as_ref()) {
            Ok(()) => {
                self.set(key, merged);
                false
            }
            Err(Conflict) => {
                self.set(key, value);
                !identical
            }
        }
    }
}

/// The value `shared` holds, moved out when nothing else shares it.
fn owned<T: Clone + Default>(mut shared: Arc<T>) -> T {
    std::mem::take(Arc::make_mut(&mut shared))
}

/// What a fork wrote at one slot, as its place among the forks installed
/// together and among everything they wrote.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Arrival {
    slot: u32,
    place: usize,
    index: usize,
}

/// Sorts `arrivals` by slot, each slot's in fork order.
fn sort_arrivals(arrivals: &mut [Arrival]) {
    arrivals.sort_unstable();
}

/// How many of the first `arrivals` are at the slot of the first.
fn at_one_slot(arrivals: &[Arrival]) -> usize {
    arrivals
        .iter()
        .take_while(|arrival| arrival.slot == arrivals[0].slot)
        .count()
}

/// Sorts `places` and drops the repeated ones.
fn sort_places(places: &mut Vec<usize>) {
    places.sort_unstable();
    places.dedup();
}

/// How long a slot table that holds `at` is.
fn table_len(at: usize) -> usize {
    (at + 1).next_multiple_of(SLOT_CHUNK)
}

/// What an install finds at a slot several changes meet in, and what it
/// leaves there.
struct Meeting<K, V> {
    slot: u32,
    /// What the installing map holds written over its shard.
    held: Option<Arc<Delta<K, V>>>,
    /// What the forks wrote there, in fork order.
    arrived: Vec<Option<Arc<Delta<K, V>>>>,
    /// The places of those forks, then of the ones that conflicted.
    places: Vec<usize>,
    both: Vec<K>,
}

/// A slot whose shard takes in what was written over it.
struct Folding<K, V> {
    slot: usize,
    shard: Option<Arc<Shard<K, V>>>,
    delta: Option<Arc<Delta<K, V>>>,
    /// The shard replaced whole.
    replaced: Option<Arc<Shard<K, V>>>,
}

impl<K: Eq + Hash + Clone, V: Clone> Folding<K, V> {
    /// Takes `delta` into `shard`, in place when nothing else shares it. No
    /// shard is left without an entry.
    fn fold(&mut self) {
        let Some(delta) = self.delta.take() else {
            return;
        };
        let Delta { written, hidden } = owned(delta);
        match (&mut self.shard, hidden) {
            (Some(base), Hidden::Keys(hidden)) => {
                let shard = Arc::make_mut(base);
                for key in &hidden {
                    if !written.contains_key(key) {
                        shard.remove(key);
                    }
                }
                for (key, value) in written {
                    shard.insert(key, value);
                }
            }
            (shard, _) => self.replaced = shard.replace(Arc::new(written)),
        }
        if self.shard.as_ref().is_some_and(|shard| shard.is_empty()) {
            self.shard = None;
        }
    }

    fn fold_here(folding: &mut [Self]) {
        for slot in folding {
            slot.fold();
        }
    }

    /// [`Self::fold_here`], spread over worker threads when the `writes` to
    /// fold are many.
    fn fold_apart(folding: &mut [Self], writes: usize)
    where
        K: Send + Sync,
        V: Send + Sync,
    {
        if writes < FOLDED_APART {
            Self::fold_here(folding);
        } else {
            crate::par::for_each_mut(folding, Self::fold);
        }
    }
}

/// A map split into copy-on-write shards.
///
/// Iteration visits shards in slot order (hash pages, then files by id) and
/// each shard in its own table order; callers that need a stable order sort.
///
/// A fork keeps what it writes in `dirty`, as the entries it changed over
/// the shard its slot table holds, so [`Self::install`] takes its writes back
/// in time proportional to them. An install keeps what it takes in in `dirty`
/// too, until [`TaskFork::flatten`] folds it into the slot table's shards.
pub(crate) struct CowShards<K, V> {
    slots: Arc<[Option<Arc<Shard<K, V>>>]>,
    dirty: DirtyMap<Arc<Delta<K, V>>>,
    forked: bool,
}

impl<K, V> Default for CowShards<K, V> {
    fn default() -> Self {
        Self {
            slots: Arc::from(Vec::new()),
            dirty: DirtyMap::Empty,
            forked: false,
        }
    }
}

impl<K, V> Clone for CowShards<K, V> {
    fn clone(&self) -> Self {
        Self {
            slots: self.slots.clone(),
            dirty: self.dirty.clone(),
            forked: self.forked,
        }
    }
}

impl<K: Eq + Hash + std::fmt::Debug, V: std::fmt::Debug> std::fmt::Debug for CowShards<K, V> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_map().entries(self.iter()).finish()
    }
}

impl<K: ShardKey + Clone, V: Clone + PartialEq> PartialEq for CowShards<K, V> {
    fn eq(&self, other: &Self) -> bool {
        self.len() == other.len()
            && self
                .iter()
                .all(|(key, value)| other.get(key) == Some(value))
    }
}

impl<K, V> CowShards<K, V> {
    fn shard(&self, at: usize) -> ShardView<'_, K, V> {
        ShardView {
            base: self.slots.get(at).and_then(Option::as_ref),
            delta: if self.dirty.is_empty() {
                None
            } else {
                self.dirty.get(&(at as u32))
            },
        }
    }

    /// Takes the shard the slot table holds at `at`: moved out when the table
    /// is this map's alone, else shared with the maps holding it too.
    fn take_slot(&mut self, at: usize) -> Option<Arc<Shard<K, V>>> {
        match Arc::get_mut(&mut self.slots) {
            Some(slots) => slots.get_mut(at)?.take(),
            None => self.slots.get(at).cloned().flatten(),
        }
    }

    fn end(&self) -> usize {
        let mut end = self.slots.len();
        for (at, _) in self.dirty.iter() {
            end = end.max(*at as usize + 1);
        }
        end
    }

    /// Whether no shard holds an entry; stops at the first that does.
    pub(crate) fn is_empty(&self) -> bool {
        for at in 0..self.end() {
            if self.shard(at).len() > 0 {
                return false;
            }
        }
        true
    }

    pub(crate) fn len(&self) -> usize {
        let mut len = 0;
        for at in 0..self.end() {
            len += self.shard(at).len();
        }
        len
    }

    pub(crate) fn clear(&mut self) {
        self.slots = Arc::from(Vec::new());
        self.dirty.clear();
    }

    /// A copy that shares every shard and keeps its own writes in a dirty list.
    pub(crate) fn fork(&self) -> Self {
        Self {
            slots: self.slots.clone(),
            dirty: self.dirty.clone(),
            forked: true,
        }
    }

    /// The slot table, grown to hold `at` and owned by this map alone.
    fn slots_mut(&mut self, at: usize) -> &mut [Option<Arc<Shard<K, V>>>] {
        if at >= self.slots.len() {
            let len = table_len(at);
            let mut grown = Vec::with_capacity(len);
            grown.extend_from_slice(&self.slots);
            grown.resize_with(len, Option::default);
            self.slots = Arc::from(grown);
        }
        Arc::make_mut(&mut self.slots)
    }
}

impl<K: Eq + Hash, V> CowShards<K, V> {
    pub(crate) fn iter(&self) -> Entries<'_, K, V> {
        Entries {
            map: self,
            shards: 0..self.end(),
            shard: ShardIter::default(),
        }
    }

    pub(crate) fn keys(&self) -> impl Iterator<Item = &K> {
        self.iter().map(|(key, _)| key)
    }

    pub(crate) fn values(&self) -> impl Iterator<Item = &V> {
        self.iter().map(|(_, value)| value)
    }

    /// The entries held in `file_id`'s shard: every file-owned key of the file.
    pub(crate) fn file_entries(&self, file_id: FileId) -> ShardIter<'_, K, V>
    where
        K: ShardKey,
    {
        self.shard(file_slot::<K>(file_id)).iter()
    }
}

/// The entries of a [`CowShards`], shard by shard.
pub(crate) struct Entries<'a, K, V> {
    map: &'a CowShards<K, V>,
    /// The slots after `shard`'s.
    shards: std::ops::Range<usize>,
    shard: ShardIter<'a, K, V>,
}

impl<'a, K: Eq + Hash, V> Iterator for Entries<'a, K, V> {
    type Item = (&'a K, &'a V);

    fn next(&mut self) -> Option<Self::Item> {
        loop {
            if let Some(entry) = self.shard.next() {
                return Some(entry);
            }
            self.shard = self.map.shard(self.shards.next()?).iter();
        }
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.shard.left, None)
    }
}

/// Drops `garbage` on a thread kept for it, off the path of the barrier
/// that let go of it. Bounded so a burst of edits cannot pile up unbounded
/// replaced shards in memory; overflow drops inline on the caller.
pub(crate) fn drop_apart<T: Send + 'static>(garbage: T) {
    drop_boxed_apart(Box::new(garbage));
}

fn drop_boxed_apart(garbage: Box<dyn Send>) {
    const DROP_QUEUE_CAP: usize = 64;
    static DROPS: std::sync::OnceLock<Option<std::sync::mpsc::SyncSender<Box<dyn Send>>>> =
        std::sync::OnceLock::new();
    let drops = DROPS.get_or_init(|| {
        let (sender, receiver) = std::sync::mpsc::sync_channel::<Box<dyn Send>>(DROP_QUEUE_CAP);
        std::thread::Builder::new()
            .name("index-drops".into())
            .spawn(move || receiver.into_iter().for_each(drop))
            .ok()
            .map(|_| sender)
    });
    if let Some(drops) = drops {
        let _ = drops.try_send(garbage);
    }
}

impl<K: ShardKey + Clone + Send + Sync + 'static, V: Clone + PartialEq + Send + Sync + 'static>
    CowShards<K, V>
{
    /// What `fork`, a fork of `frozen`, wrote, by slot. A fork that was
    /// replaced or cleared whole wrote every slot whole.
    fn deltas(frozen: &Self, mut fork: Self) -> Vec<(u32, Arc<Delta<K, V>>)> {
        let mut deltas = Vec::new();
        if Arc::ptr_eq(&fork.slots, &frozen.slots) {
            for (at, delta) in fork.dirty {
                if !frozen.wrote_same(at, &delta) {
                    deltas.push((at, delta));
                }
            }
            return deltas;
        }
        for at in 0..frozen.end().max(fork.end()) {
            if !frozen.shard(at).same(&fork.shard(at)) {
                let delta = Delta {
                    written: fork.take_shard(at).unwrap_or_default(),
                    hidden: Hidden::All,
                };
                deltas.push((at as u32, Arc::new(delta)));
            }
        }
        deltas
    }

    /// Whether what this map wrote over the shard at `at` is `delta` itself.
    fn wrote_same(&self, at: u32, delta: &Arc<Delta<K, V>>) -> bool {
        matches!(self.dirty.get(&at), Some(held) if Arc::ptr_eq(held, delta))
    }

    /// Takes in what `fork`, a fork of `frozen`, changed: what it wrote over
    /// a shard nothing else changed since is taken whole, any other key by
    /// key. Returns whether `self` had changed a key since that `fork`
    /// changed too, to another value; the fork's value replaces it.
    pub(crate) fn install(&mut self, frozen: &Self, fork: Self) -> bool {
        self.install_with(frozen, fork, None)
    }

    /// [`Self::install`], merging with `merge` each key both `self` and
    /// `fork` changed; only a key `merge` refuses conflicts.
    fn install_with(&mut self, frozen: &Self, fork: Self, merge: Option<Merge<V>>) -> bool {
        !self.install_all(frozen, vec![(0, fork)], merge).is_empty()
    }

    /// [`Self::install_with`] of each of `forks`, a fork of `frozen` each
    /// with its place, in order. The shards several changes meet in run on
    /// worker threads, each taking the forks that changed it in order, as
    /// installing the forks one after another does: no shard's install reads
    /// another's. Returns the places of the forks that conflicted.
    fn install_all(
        &mut self,
        frozen: &Self,
        forks: Vec<(usize, Self)>,
        merge: Option<Merge<V>>,
    ) -> Vec<usize> {
        self.install_each(frozen, forks, merge, false).0
    }

    /// [`Self::install_all`] of `forks` whose changes the owner rebuilds
    /// where they meet: keeps the first value of a key several changed, and
    /// returns each key a fork changed that the map had changed before it, to
    /// another value.
    pub(crate) fn install_rebuilt(&mut self, frozen: &Self, forks: Vec<Self>) -> Vec<K> {
        let mut placed = Vec::with_capacity(forks.len());
        for fork in forks {
            placed.push((placed.len(), fork));
        }
        let (conflicted, both) = self.install_each(frozen, placed, Some(rebuilt), true);
        debug_assert!(conflicted.is_empty(), "a rebuilt value never conflicts");
        both
    }

    /// [`Self::install_all`], and with `list_both` the keys
    /// [`Self::install_rebuilt`] returns.
    fn install_each(
        &mut self,
        frozen: &Self,
        forks: Vec<(usize, Self)>,
        merge: Option<Merge<V>>,
        list_both: bool,
    ) -> (Vec<usize>, Vec<K>) {
        let mut arrivals = Vec::new();
        let mut deltas = Vec::new();
        for (place, fork) in forks {
            for (slot, delta) in Self::deltas(frozen, fork) {
                arrivals.push(Arrival {
                    slot,
                    place,
                    index: deltas.len(),
                });
                deltas.push(Some(delta));
            }
        }
        sort_arrivals(&mut arrivals);
        let mut meetings = Vec::new();
        let mut left = arrivals.as_slice();
        while let Some(&Arrival { slot, index, .. }) = left.first() {
            let (here, after) = left.split_at(at_one_slot(left));
            left = after;
            let at = slot as usize;
            if here.len() == 1 && self.shard(at).same(&frozen.shard(at)) {
                if let Some(delta) = deltas[index].take() {
                    self.dirty.insert(slot, delta);
                }
                continue;
            }
            let mut meeting = Meeting {
                slot,
                held: self.dirty.remove(&slot),
                arrived: Vec::with_capacity(here.len()),
                places: Vec::with_capacity(here.len()),
                both: Vec::new(),
            };
            for arrival in here {
                meeting.arrived.push(deltas[arrival.index].take());
                meeting.places.push(arrival.place);
            }
            meetings.push(meeting);
        }
        let mut conflicted = Vec::new();
        let mut both = Vec::new();
        if meetings.is_empty() {
            return (conflicted, both);
        }
        let slots = &self.slots;
        crate::par::for_each_mut(&mut meetings, |meeting| {
            let at = meeting.slot as usize;
            let base = slots.get(at).and_then(Option::as_ref);
            Self::install_meeting(frozen.shard(at), base, meeting, merge, list_both);
        });
        for meeting in meetings {
            if let Some(delta) = meeting.held {
                self.dirty.insert(meeting.slot, delta);
            }
            conflicted.extend_from_slice(&meeting.places);
            both.extend(meeting.both);
        }
        sort_places(&mut conflicted);
        (conflicted, both)
    }

    /// Takes what forks of `was` wrote at the slot of `meeting`, in order,
    /// into what the installing map holds written over `base` there, leaving
    /// the places of those that conflicted.
    fn install_meeting(
        was: ShardView<'_, K, V>,
        base: Option<&Arc<Shard<K, V>>>,
        meeting: &mut Meeting<K, V>,
        merge: Option<Merge<V>>,
        list_both: bool,
    ) {
        let Meeting {
            held,
            arrived,
            places,
            both,
            ..
        } = meeting;
        let mut conflicts = 0;
        for at in 0..arrived.len() {
            let Some(delta) = arrived[at].take() else {
                continue;
            };
            let now = ShardView {
                base,
                delta: held.as_ref(),
            };
            if was.same(&now) {
                *held = Some(delta);
                continue;
            }
            let over = Arc::make_mut(held.get_or_insert_default());
            let mut target = ShardMut::Over(base.map(|base| &**base), over);
            if target.take_in(was, delta, merge, list_both.then_some(&mut *both)) {
                places[conflicts] = places[at];
                conflicts += 1;
            }
        }
        places.truncate(conflicts);
    }

    /// The keys `fork`, a fork of `frozen`, changed.
    pub(crate) fn changed_keys(frozen: &Self, fork: &Self) -> Vec<K> {
        let mut keys = Vec::new();
        for (at, delta) in Self::deltas(frozen, fork.clone()) {
            let was = frozen.shard(at as usize);
            for (key, value) in delta.written.iter() {
                if was.get(key) != Some(value) {
                    keys.push(key.clone());
                }
            }
            was.list_removed_by(&delta, &mut keys);
        }
        keys
    }

    /// The keys `fork`, a fork of `frozen`, changed that `self` changed too,
    /// to another value.
    pub(crate) fn both_changed_keys(&self, frozen: &Self, fork: &Self) -> Vec<K> {
        Self::changed_keys(frozen, fork)
            .into_iter()
            .filter(|key| {
                let now = self.get(key);
                now != frozen.get(key) && now != fork.get(key)
            })
            .collect()
    }
}

/// How many writes [`TaskFork::flatten`] folds before it spreads them over
/// worker threads.
const FOLDED_APART: usize = 2048;

impl<K: Eq + Hash + Clone, V: Clone> CowShards<K, V> {
    /// Takes the entries at `at` out of the map.
    fn take_shard(&mut self, at: usize) -> Option<Shard<K, V>> {
        let mut shard = self.take_slot(at);
        if let Some(delta) = self.dirty.remove(&(at as u32)) {
            let mut folding = Folding {
                slot: at,
                shard,
                delta: Some(delta),
                replaced: None,
            };
            folding.fold();
            shard = folding.shard;
        }
        shard.map(owned)
    }

    fn shard_mut(&mut self, at: usize) -> ShardMut<'_, K, V> {
        if !self.forked && !self.dirty.contains_key(&(at as u32)) {
            let shard = self.slots_mut(at)[at].get_or_insert_with(Default::default);
            return ShardMut::Held(Arc::make_mut(shard));
        }
        let base = self.slots.get(at).and_then(Option::as_deref);
        let delta = Arc::make_mut(self.dirty.get_or_insert_default(at as u32));
        ShardMut::Over(base, delta)
    }

    /// Folds what was written apart into the slot table with `fold_all`,
    /// which is told how many writes it folds. Returns the shards it replaces
    /// whole.
    fn fold_dirty(&mut self, fold_all: fn(&mut [Folding<K, V>], usize)) -> Vec<Arc<Shard<K, V>>> {
        if self.forked || self.dirty.is_empty() {
            return Vec::new();
        }
        let mut end = 0;
        let mut writes = 0;
        for (at, delta) in self.dirty.iter() {
            end = end.max(*at as usize);
            writes += delta.written.len();
        }
        let dirty = std::mem::take(&mut self.dirty);
        let slots = self.slots_mut(end);
        let mut folding = Vec::new();
        for (at, delta) in dirty {
            let slot = at as usize;
            folding.push(Folding {
                slot,
                shard: slots[slot].take(),
                delta: Some(delta),
                replaced: None,
            });
        }
        fold_all(&mut folding, writes);
        let mut replaced = Vec::new();
        for folded in folding {
            slots[folded.slot] = folded.shard;
            replaced.extend(folded.replaced);
        }
        replaced
    }

    /// Makes every non-empty shard writable and returns their slots in order.
    fn writable_shards(&mut self) -> Vec<&mut Shard<K, V>> {
        self.fold_dirty(|folding, _| Folding::fold_here(folding));
        let end = self.end();
        for at in 0..end {
            if self.shard(at).len() > 0 {
                self.shard_mut(at).into_whole();
            }
        }
        let mut shards = Vec::new();
        shards.resize_with(end, || None);
        if self.forked {
            for (at, delta) in self.dirty.iter_mut() {
                shards[*at as usize] = Arc::get_mut(delta).map(|delta| &mut delta.written);
            }
        } else if let Some(slots) = Arc::get_mut(&mut self.slots) {
            for (at, shard) in slots.iter_mut().enumerate() {
                shards[at] = shard.as_mut().and_then(Arc::get_mut);
            }
        }
        shards.into_iter().flatten().collect()
    }

    pub(crate) fn iter_mut(&mut self) -> impl Iterator<Item = (&K, &mut V)> {
        self.writable_shards()
            .into_iter()
            .flat_map(|shard| shard.iter_mut())
    }

    pub(crate) fn retain(&mut self, mut keep: impl FnMut(&K, &mut V) -> bool) {
        for shard in self.writable_shards() {
            shard.retain(|key, value| keep(key, value));
        }
    }
}

/// A borrowed form of a key must land in the key's own shard, which holds for
/// the identity borrow and for workspace keys hashed by value.
impl<K: ShardKey + Clone, V: Clone> CowShards<K, V> {
    #[inline]
    pub(crate) fn get<Q>(&self, key: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
        Q: ShardKey + ?Sized,
    {
        let (at, hash) = slot_and_hash(key);
        self.shard(at).get_with_hash(key, hash)
    }

    #[inline]
    pub(crate) fn contains_key<Q>(&self, key: &Q) -> bool
    where
        K: Borrow<Q>,
        Q: ShardKey + ?Sized,
    {
        let (at, hash) = slot_and_hash(key);
        self.shard(at).contains_key_with_hash(key, hash)
    }

    /// The shard holding `key` for writing, or `None` when it is not there: a
    /// shard shared with another index is written over only to change it.
    fn holding_shard_mut<Q>(&mut self, key: &Q) -> Option<ShardMut<'_, K, V>>
    where
        K: Borrow<Q>,
        Q: ShardKey + ?Sized,
    {
        let (at, hash) = slot_and_hash(key);
        self.shard(at)
            .contains_key_with_hash(key, hash)
            .then(|| self.shard_mut(at))
    }

    pub(crate) fn get_mut<Q>(&mut self, key: &Q) -> Option<&mut V>
    where
        K: Borrow<Q>,
        Q: ShardKey + ?Sized,
    {
        self.holding_shard_mut(key)?.into_mut(key)
    }

    pub(crate) fn insert(&mut self, key: K, value: V) -> Option<V> {
        self.shard_mut(slot_of(&key)).insert(key, value)
    }

    pub(crate) fn remove<Q>(&mut self, key: &Q) -> Option<V>
    where
        K: Borrow<Q>,
        Q: ShardKey + ?Sized,
    {
        self.holding_shard_mut(key)?.remove(key)
    }

    pub(crate) fn entry(&mut self, key: K) -> Entry<'_, K, V> {
        self.shard_mut(slot_of(&key)).into_entry(key)
    }
}

impl<K: ShardKey + Clone, V: Clone + Eq> Eq for CowShards<K, V> {}

impl<K: ShardKey + Clone, V: Clone> Extend<(K, V)> for CowShards<K, V> {
    fn extend<I: IntoIterator<Item = (K, V)>>(&mut self, entries: I) {
        for (key, value) in entries {
            self.insert(key, value);
        }
    }
}

impl<K: ShardKey + Clone, V: Clone> FromIterator<(K, V)> for CowShards<K, V> {
    fn from_iter<I: IntoIterator<Item = (K, V)>>(entries: I) -> Self {
        let mut map = Self::default();
        map.extend(entries);
        map
    }
}

impl<K: Eq + Hash + Clone, V: Clone> IntoIterator for CowShards<K, V> {
    type Item = (K, V);
    type IntoIter = std::iter::Flatten<std::vec::IntoIter<Shard<K, V>>>;

    fn into_iter(mut self) -> Self::IntoIter {
        let end = self.end();
        let shards: Vec<Shard<K, V>> = (0..end).filter_map(|at| self.take_shard(at)).collect();
        shards.into_iter().flatten()
    }
}

impl<K: ShardKey + Clone, V: Clone, S> From<std::collections::HashMap<K, V, S>>
    for CowShards<K, V>
{
    fn from(map: std::collections::HashMap<K, V, S>) -> Self {
        map.into_iter().collect()
    }
}

impl<K, V, Q> std::ops::Index<&Q> for CowShards<K, V>
where
    K: ShardKey + Clone + Borrow<Q>,
    V: Clone,
    Q: ShardKey + ?Sized,
{
    type Output = V;

    fn index(&self, key: &Q) -> &V {
        self.get(key).expect("no entry for the key")
    }
}

impl<'a, K: Eq + Hash + Clone, V: Clone> IntoIterator for &'a mut CowShards<K, V> {
    type Item = (&'a K, &'a mut V);
    type IntoIter = Box<dyn Iterator<Item = (&'a K, &'a mut V)> + 'a>;

    fn into_iter(self) -> Self::IntoIter {
        Box::new(self.iter_mut())
    }
}

impl<'a, K: Eq + Hash, V> IntoIterator for &'a CowShards<K, V> {
    type Item = (&'a K, &'a V);
    type IntoIter = Box<dyn Iterator<Item = (&'a K, &'a V)> + 'a>;

    fn into_iter(self) -> Self::IntoIter {
        Box::new(self.iter())
    }
}

/// A set split into copy-on-write shards the way [`CowShards`] splits a map.
#[derive(Clone)]
pub(crate) struct CowShardSet<K>(CowShards<K, ()>);

impl<K: ShardKey + Clone> PartialEq for CowShardSet<K> {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

impl<K> Default for CowShardSet<K> {
    fn default() -> Self {
        Self(CowShards::default())
    }
}

impl<K: Eq + Hash + std::fmt::Debug> std::fmt::Debug for CowShardSet<K> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_set().entries(self.iter()).finish()
    }
}

impl<K: Eq + Hash> CowShardSet<K> {
    pub(crate) fn iter(&self) -> impl Iterator<Item = &K> {
        self.0.keys()
    }

    pub(crate) fn clear(&mut self) {
        self.0.clear();
    }
}

impl<K: ShardKey + Clone> CowShardSet<K> {
    pub(crate) fn contains<Q>(&self, key: &Q) -> bool
    where
        K: Borrow<Q>,
        Q: ShardKey + ?Sized,
    {
        self.0.contains_key(key)
    }

    pub(crate) fn insert(&mut self, key: K) -> bool {
        self.0.insert(key, ()).is_none()
    }

    pub(crate) fn remove<Q>(&mut self, key: &Q) -> bool
    where
        K: Borrow<Q>,
        Q: ShardKey + ?Sized,
    {
        self.0.remove(key).is_some()
    }
}

impl<K: ShardKey + Clone> Extend<K> for CowShardSet<K> {
    fn extend<I: IntoIterator<Item = K>>(&mut self, keys: I) {
        for key in keys {
            self.insert(key);
        }
    }
}

impl<K: ShardKey + Clone + Send + Sync + 'static> TaskFork for CowShardSet<K> {
    fn task_fork(&self) -> Self {
        Self(self.0.task_fork())
    }

    fn wrote(&self, frozen: &Self) -> bool {
        self.0.wrote(&frozen.0)
    }

    fn install_task(&mut self, frozen: &Self, fork: Self) -> bool {
        self.0.install_task(&frozen.0, fork.0)
    }

    fn install_tasks(&mut self, frozen: &Self, forks: Vec<(usize, Self)>) -> Vec<usize> {
        let forks = forks
            .into_iter()
            .map(|(place, fork)| (place, fork.0))
            .collect();
        self.0.install_tasks(&frozen.0, forks)
    }

    fn flatten(&mut self) {
        self.0.flatten();
    }
}

impl<'a, K: Eq + Hash> IntoIterator for &'a CowShardSet<K> {
    type Item = &'a K;
    type IntoIter = Box<dyn Iterator<Item = &'a K> + 'a>;

    fn into_iter(self) -> Self::IntoIter {
        Box::new(self.iter())
    }
}

/// Copy-on-write per-file table: indexed directly by `FileId`, storing one
/// `Arc<V>` per file without a per-file `FxHashMap` wrapper. The slot table
/// is a `Vec` grown in amortized steps, its length the highest file id held.
///
/// Cloning or forking bumps one `Arc` refcount on the slot table; updating or
/// removing a file while a snapshot or fork shares the table records only that
/// file's slot in `dirty` without copying any other file's value.
pub(crate) struct CowFileMap<V> {
    slots: Arc<Vec<Option<Arc<V>>>>,
    dirty: DirtyMap<Option<Arc<V>>>,
    forked: bool,
}

impl<V> Default for CowFileMap<V> {
    fn default() -> Self {
        Self {
            slots: Arc::new(Vec::new()),
            dirty: DirtyMap::Empty,
            forked: false,
        }
    }
}

impl<V> Clone for CowFileMap<V> {
    fn clone(&self) -> Self {
        Self {
            slots: self.slots.clone(),
            dirty: self.dirty.clone(),
            forked: self.forked,
        }
    }
}

impl<V: std::fmt::Debug> std::fmt::Debug for CowFileMap<V> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_map().entries(self.iter()).finish()
    }
}

fn opt_arc_ptr_eq<V>(a: Option<&Arc<V>>, b: Option<&Arc<V>>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(a), Some(b)) => Arc::ptr_eq(a, b),
        _ => false,
    }
}

impl<V> CowFileMap<V> {
    #[inline]
    fn held(&self, id: u32) -> Option<&Arc<V>> {
        if !self.dirty.is_empty()
            && let Some(entry) = self.dirty.get(&id)
        {
            return entry.as_ref();
        }
        self.slots.get(id as usize)?.as_ref()
    }

    #[inline]
    pub(crate) fn get(&self, file_id: &FileId) -> Option<&V> {
        self.held(file_id.id).map(Arc::as_ref)
    }

    #[inline]
    pub(crate) fn contains_key(&self, file_id: &FileId) -> bool {
        self.held(file_id.id).is_some()
    }

    fn end(&self) -> usize {
        self.dirty
            .keys()
            .map(|id| *id as usize + 1)
            .fold(self.slots.len(), usize::max)
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = (FileId, &V)> {
        (0..self.end()).filter_map(|id| {
            self.held(id as u32)
                .map(|v| (FileId { id: id as u32 }, v.as_ref()))
        })
    }

    pub(crate) fn keys(&self) -> impl Iterator<Item = FileId> + '_ {
        self.iter().map(|(file_id, _)| file_id)
    }

    pub(crate) fn clear(&mut self) {
        self.slots = Arc::new(Vec::new());
        self.dirty.clear();
    }

    pub(crate) fn insert(&mut self, file_id: FileId, value: V) -> Option<Arc<V>> {
        let id = file_id.id;
        let arc = Arc::new(value);
        if !self.forked
            && self.dirty.is_empty()
            && let Some(slots) = Arc::get_mut(&mut self.slots)
        {
            let idx = id as usize;
            if idx >= slots.len() {
                slots.resize(idx + 1, None);
            }
            return slots[idx].replace(arc);
        }
        let prev = self.held(id).cloned();
        self.dirty.insert(id, Some(arc));
        prev
    }

    pub(crate) fn remove(&mut self, file_id: &FileId) -> Option<Arc<V>> {
        let id = file_id.id;
        if !self.forked
            && self.dirty.is_empty()
            && let Some(slots) = Arc::get_mut(&mut self.slots)
        {
            return slots.get_mut(id as usize).and_then(Option::take);
        }
        let prev = self.held(id).cloned()?;
        self.dirty.insert(id, None);
        Some(prev)
    }

    pub(crate) fn get_mut(&mut self, file_id: &FileId) -> Option<&mut V>
    where
        V: Clone,
    {
        let id = file_id.id;
        if !self.forked && self.dirty.is_empty() && Arc::strong_count(&self.slots) == 1 {
            let slots = Arc::get_mut(&mut self.slots)?;
            return slots.get_mut(id as usize)?.as_mut().map(Arc::make_mut);
        }
        if !self.dirty.contains_key(&id) {
            let current = self.slots.get(id as usize)?.as_ref()?.clone();
            self.dirty.insert(id, Some(current));
        }
        self.dirty
            .get_or_insert_with(id, || None)
            .as_mut()
            .map(Arc::make_mut)
    }

    pub(crate) fn get_or_insert_with(&mut self, file_id: FileId, f: impl FnOnce() -> V) -> &mut V
    where
        V: Clone,
    {
        let id = file_id.id;
        if !self.forked && self.dirty.is_empty() && Arc::strong_count(&self.slots) == 1 {
            let idx = id as usize;
            let slots = Arc::get_mut(&mut self.slots).expect("unique slot table");
            if idx >= slots.len() {
                slots.resize(idx + 1, None);
            }
            let slot = slots[idx].get_or_insert_with(|| Arc::new(f()));
            return Arc::make_mut(slot);
        }
        let slots = &self.slots;
        let slot = self.dirty.get_or_insert_with(id, || {
            slots.get(id as usize).and_then(|s| s.as_ref()).cloned()
        });
        Arc::make_mut(slot.get_or_insert_with(|| Arc::new(f())))
    }

    pub(crate) fn get_or_insert_default(&mut self, file_id: FileId) -> &mut V
    where
        V: Default + Clone,
    {
        self.get_or_insert_with(file_id, V::default)
    }

    fn fold_dirty(&mut self) -> Vec<Arc<V>> {
        if self.dirty.is_empty() {
            return Vec::new();
        }
        let max_id = self.dirty.keys().copied().max().unwrap_or(0) as usize;
        let dirty = std::mem::take(&mut self.dirty);
        let mut replaced = Vec::new();
        let slots = Arc::make_mut(&mut self.slots);
        if max_id >= slots.len() {
            slots.resize(max_id + 1, None);
        }
        for (id, value) in dirty {
            if let Some(old) = std::mem::replace(&mut slots[id as usize], value) {
                replaced.push(old);
            }
        }
        replaced
    }
}

impl<V: PartialEq> PartialEq for CowFileMap<V> {
    fn eq(&self, other: &Self) -> bool {
        self.iter().eq(other.iter())
    }
}

impl<V: PartialEq> CowFileMap<V> {
    /// The files whose value differs from the one `before` holds, in order.
    pub(crate) fn changed_files(&self, before: &Self) -> Vec<FileId> {
        (0..self.end().max(before.end()) as u32)
            .filter(|id| {
                let (now, was) = (self.held(*id), before.held(*id));
                !opt_arc_ptr_eq(now, was) && now != was
            })
            .map(FileId::new)
            .collect()
    }
}

impl<V: Clone + Send + Sync + 'static> TaskFork for CowFileMap<V> {
    fn task_fork(&self) -> Self {
        Self {
            slots: self.slots.clone(),
            dirty: self.dirty.clone(),
            forked: true,
        }
    }

    fn wrote(&self, frozen: &Self) -> bool {
        !Arc::ptr_eq(&self.slots, &frozen.slots)
            || self
                .dirty
                .iter()
                .any(|(id, value)| !opt_arc_ptr_eq(value.as_ref(), frozen.held(*id)))
    }

    fn install_task(&mut self, frozen: &Self, mut fork: Self) -> bool {
        let ids: Vec<u32> = if Arc::ptr_eq(&fork.slots, &frozen.slots) {
            fork.dirty.keys().copied().collect()
        } else {
            (0..frozen.end().max(fork.end()) as u32).collect()
        };
        let mut conflicted = false;
        let mut replaced = Vec::new();
        for id in ids {
            let was = frozen.held(id);
            let forked_val = fork.held(id);
            if opt_arc_ptr_eq(was, forked_val) {
                continue;
            }
            let current = self.held(id);
            if !opt_arc_ptr_eq(current, was) && !opt_arc_ptr_eq(current, forked_val) {
                conflicted = true;
            }
            let next = fork.dirty.remove(&id).unwrap_or_else(|| {
                fork.slots
                    .get(id as usize)
                    .and_then(|s| s.as_ref())
                    .cloned()
            });
            let idx = id as usize;
            if !self.forked
                && self.dirty.is_empty()
                && idx < self.slots.len()
                && let Some(slots) = Arc::get_mut(&mut self.slots)
            {
                if let Some(old) = std::mem::replace(&mut slots[idx], next) {
                    replaced.push(old);
                }
            } else {
                if let Some(old) = self.held(id).cloned() {
                    replaced.push(old);
                }
                self.dirty.insert(id, next);
            }
        }
        if !replaced.is_empty() {
            drop_apart(replaced);
        }
        conflicted
    }

    fn flatten(&mut self) {
        let replaced = self.fold_dirty();
        if !replaced.is_empty() {
            drop_apart(replaced);
        }
    }
}

/// A value behind one `Arc`: a clone shares it, and the first write through a
/// shared cell copies the whole value.
#[derive(Default, Clone, PartialEq, Eq)]
pub(crate) struct CowCell<T>(Arc<T>);

impl<T: std::fmt::Debug> std::fmt::Debug for CowCell<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}

impl<T> std::ops::Deref for CowCell<T> {
    type Target = T;

    fn deref(&self) -> &T {
        &self.0
    }
}

impl<T: Clone> std::ops::DerefMut for CowCell<T> {
    fn deref_mut(&mut self) -> &mut T {
        Arc::make_mut(&mut self.0)
    }
}

impl<T> From<T> for CowCell<T> {
    fn from(value: T) -> Self {
        Self(Arc::new(value))
    }
}

impl<A, T: FromIterator<A>> FromIterator<A> for CowCell<T> {
    fn from_iter<I: IntoIterator<Item = A>>(iter: I) -> Self {
        Self(Arc::new(T::from_iter(iter)))
    }
}

impl<T: Clone + IntoIterator> IntoIterator for CowCell<T> {
    type Item = T::Item;
    type IntoIter = T::IntoIter;

    fn into_iter(self) -> Self::IntoIter {
        Arc::unwrap_or_clone(self.0).into_iter()
    }
}

impl<'a, T: Clone> IntoIterator for &'a mut CowCell<T>
where
    &'a mut T: IntoIterator,
{
    type Item = <&'a mut T as IntoIterator>::Item;
    type IntoIter = <&'a mut T as IntoIterator>::IntoIter;

    fn into_iter(self) -> Self::IntoIter {
        Arc::make_mut(&mut self.0).into_iter()
    }
}

impl<'a, T> IntoIterator for &'a CowCell<T>
where
    &'a T: IntoIterator,
{
    type Item = <&'a T as IntoIterator>::Item;
    type IntoIter = <&'a T as IntoIterator>::IntoIter;

    fn into_iter(self) -> Self::IntoIter {
        (*self.0).into_iter()
    }
}

/// Storage a superstep task forks: the task writes its fork apart from the
/// index, and the barrier installs what it wrote.
pub(crate) trait TaskFork: Sized {
    /// A copy whose writes stay apart from `self`.
    fn task_fork(&self) -> Self;

    /// Whether this fork of `frozen` wrote anything.
    fn wrote(&self, frozen: &Self) -> bool;

    /// Takes in what `fork` changed since `frozen`. Returns whether `self`,
    /// which held `frozen` when `fork` was forked from it, had changed a value
    /// since that `fork` changed too, to another value, with no merge of the
    /// two: the fork's value replaces it.
    #[must_use]
    fn install_task(&mut self, frozen: &Self, fork: Self) -> bool;

    /// [`Self::install_task`] of each of `forks`, a fork of `frozen` each
    /// with its place, in order. Returns the places of those that conflicted.
    fn install_tasks(&mut self, frozen: &Self, forks: Vec<(usize, Self)>) -> Vec<usize> {
        forks
            .into_iter()
            .filter_map(|(place, fork)| self.install_task(frozen, fork).then_some(place))
            .collect()
    }

    /// Folds what installs kept apart while storage was shared back into
    /// it, once nothing else shares it.
    fn flatten(&mut self) {}
}

impl<K: ShardKey + Clone + Send + Sync + 'static, V: Clone + PartialEq + Send + Sync + 'static>
    TaskFork for CowShards<K, V>
{
    fn task_fork(&self) -> Self {
        self.fork()
    }

    fn wrote(&self, frozen: &Self) -> bool {
        if !Arc::ptr_eq(&self.slots, &frozen.slots) {
            return true;
        }
        for (at, delta) in self.dirty.iter() {
            if !frozen.wrote_same(*at, delta) {
                return true;
            }
        }
        false
    }

    fn install_task(&mut self, frozen: &Self, fork: Self) -> bool {
        self.install(frozen, fork)
    }

    fn install_tasks(&mut self, frozen: &Self, forks: Vec<(usize, Self)>) -> Vec<usize> {
        self.install_all(frozen, forks, None)
    }

    fn flatten(&mut self) {
        let replaced = self.fold_dirty(Folding::fold_apart);
        if !replaced.is_empty() {
            drop_apart(replaced);
        }
    }
}

/// Installs a value a task replaces whole. Returns whether another task had
/// replaced it with a different one.
fn install_whole<T>(current: &mut T, frozen: &T, fork: T, same: impl Fn(&T, &T) -> bool) -> bool {
    if same(&fork, frozen) {
        return false;
    }
    let conflicted = !same(current, frozen) && !same(current, &fork);
    *current = fork;
    conflicted
}

impl<T: Clone> TaskFork for CowCell<T> {
    fn task_fork(&self) -> Self {
        self.clone()
    }

    fn wrote(&self, frozen: &Self) -> bool {
        !Arc::ptr_eq(&self.0, &frozen.0)
    }

    fn install_task(&mut self, frozen: &Self, fork: Self) -> bool {
        install_whole(self, frozen, fork, |a, b| Arc::ptr_eq(&a.0, &b.0))
    }
}

impl<T: ?Sized> TaskFork for Arc<T> {
    fn task_fork(&self) -> Self {
        Arc::clone(self)
    }

    fn wrote(&self, frozen: &Self) -> bool {
        !Arc::ptr_eq(self, frozen)
    }

    fn install_task(&mut self, frozen: &Self, fork: Self) -> bool {
        install_whole(self, frozen, fork, Arc::ptr_eq)
    }
}

/// A cache a task may fill: the index keeps its own, which its owner clears
/// when what it caches moves.
impl<T> TaskFork for std::sync::OnceLock<Arc<T>> {
    fn task_fork(&self) -> Self {
        self.clone()
    }

    fn wrote(&self, _frozen: &Self) -> bool {
        false
    }

    fn install_task(&mut self, _frozen: &Self, _fork: Self) -> bool {
        false
    }
}

macro_rules! task_fork_scalars {
    ($($ty:ty),* $(,)?) => {
        $(impl TaskFork for $ty {
            fn task_fork(&self) -> Self {
                *self
            }

            fn wrote(&self, frozen: &Self) -> bool {
                self != frozen
            }

            fn install_task(&mut self, frozen: &Self, fork: Self) -> bool {
                install_whole(self, frozen, fork, |a, b| a == b)
            }
        })*
    };
}

task_fork_scalars!(u32, u64, usize, bool, crate::db_index::ModuleNodeId);

/// How a field takes in a value that both the index and a task fork changed
/// since the fork was taken: it turns the index's value, in place, into the
/// value both changes leave, from the value the fork found and the value it
/// left, or reports [`Conflict`] when they do not compose, and the fork's
/// value replaces it. `None` is an absent entry, or a scalar's default.
pub(crate) type Merge<V> = fn(&mut Option<V>, Option<&V>, Option<&V>) -> Merged;

/// Whether a merge composed both changes.
pub(crate) type Merged = Result<(), Conflict>;

/// Two tasks changed a value in ways no merge composes.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Conflict;

/// Storage whose fields name a [`Merge`] in [`task_fork_fields!`]: the
/// values two tasks changed apart are merged instead of conflicting.
pub(crate) trait MergeFork: TaskFork {
    type Value;

    /// [`TaskFork::install_task`], merging what `self` changed too; only a
    /// value `merge` refuses conflicts.
    #[must_use]
    fn install_merging(&mut self, frozen: &Self, fork: Self, merge: Merge<Self::Value>) -> bool;

    /// [`Self::install_merging`] of each of `forks` in order, as
    /// [`TaskFork::install_tasks`] installs them.
    fn install_merging_tasks(
        &mut self,
        frozen: &Self,
        forks: Vec<(usize, Self)>,
        merge: Merge<Self::Value>,
    ) -> Vec<usize> {
        forks
            .into_iter()
            .filter_map(|(place, fork)| self.install_merging(frozen, fork, merge).then_some(place))
            .collect()
    }
}

impl<K: ShardKey + Clone + Send + Sync + 'static, V: Clone + PartialEq + Send + Sync + 'static>
    MergeFork for CowShards<K, V>
{
    type Value = V;

    fn install_merging(&mut self, frozen: &Self, fork: Self, merge: Merge<V>) -> bool {
        self.install_with(frozen, fork, Some(merge))
    }

    fn install_merging_tasks(
        &mut self,
        frozen: &Self,
        forks: Vec<(usize, Self)>,
        merge: Merge<V>,
    ) -> Vec<usize> {
        self.install_all(frozen, forks, Some(merge))
    }
}

impl<T: Clone + Default + PartialEq> MergeFork for CowCell<T> {
    type Value = T;

    fn install_merging(&mut self, frozen: &Self, fork: Self, merge: Merge<T>) -> bool {
        if Arc::ptr_eq(&fork.0, &frozen.0) || fork == *frozen {
            return false;
        }
        if Arc::ptr_eq(&self.0, &frozen.0) || *self == *frozen {
            *self = fork;
            return false;
        }
        let identical = *self == fork;
        let mut merged = Some(std::mem::take(&mut **self));
        match merge(&mut merged, Some(&**frozen), Some(&*fork)) {
            Ok(()) => {
                *self = merged.unwrap_or_default().into();
                false
            }
            Err(Conflict) => {
                *self = fork;
                !identical
            }
        }
    }
}

macro_rules! merge_fork_scalars {
    ($($ty:ty),* $(,)?) => {
        $(impl MergeFork for $ty {
            type Value = $ty;

            fn install_merging(&mut self, frozen: &Self, fork: Self, merge: Merge<$ty>) -> bool {
                if fork == *frozen {
                    return false;
                }
                if *self == *frozen {
                    *self = fork;
                    return false;
                }
                let identical = *self == fork;
                let mut merged = Some(*self);
                match merge(&mut merged, Some(frozen), Some(&fork)) {
                    Ok(()) => {
                        *self = merged.unwrap_or_default();
                        false
                    }
                    Err(Conflict) => {
                        *self = fork;
                        !identical
                    }
                }
            }
        })*
    };
}

merge_fork_scalars!(u32, u64);

/// A wrapping sum that each task adds its own terms to and takes its own
/// terms from, so two tasks' changes add up: the index's value plus what the
/// fork added since. Zero is absent.
pub(crate) fn merge_sum<T: Summand>(
    current: &mut Option<T>,
    frozen: Option<&T>,
    fork: Option<&T>,
) -> Merged {
    let value = |value: Option<&T>| value.copied().unwrap_or_default();
    let sum = value(current.as_ref()).add(value(fork).sub(value(frozen)));
    *current = (sum != T::default()).then_some(sum);
    Ok(())
}

/// Makes an emptied value absent, as its owners prune it.
fn prune<T>(merged: &mut Option<T>, is_empty: impl Fn(&T) -> bool) {
    if merged.as_ref().is_some_and(is_empty) {
        *merged = None;
    }
}

/// A value [`merge_sum`] adds up.
pub(crate) trait Summand: Copy + Default + PartialEq {
    fn add(self, other: Self) -> Self;
    fn sub(self, other: Self) -> Self;
}

macro_rules! summands {
    ($($ty:ty),* $(,)?) => {
        $(impl Summand for $ty {
            fn add(self, other: Self) -> Self {
                self.wrapping_add(other)
            }

            fn sub(self, other: Self) -> Self {
                self.wrapping_sub(other)
            }
        })*
    };
}

summands!(u32, u64, usize);

/// A set each task adds its own elements to and drops its own from: the
/// index's elements, less those the fork dropped, plus those it added. An
/// emptied set is absent, as its owners prune it.
pub(crate) fn merge_set<S: SetOf>(
    current: &mut Option<S>,
    frozen: Option<&S>,
    fork: Option<&S>,
) -> Merged {
    let had = |set: Option<&S>, element: &S::Element| set.is_some_and(|set| set.has(element));
    let merged = current.get_or_insert_with(S::default);
    for element in fork.into_iter().flat_map(SetOf::elements) {
        if !had(frozen, element) {
            merged.put(element.clone());
        }
    }
    for element in frozen.into_iter().flat_map(SetOf::elements) {
        if !had(fork, element) {
            merged.drop_element(element);
        }
    }
    prune(current, S::is_empty);
    Ok(())
}

/// A set [`merge_set`] merges element by element.
pub(crate) trait SetOf: Clone + Default {
    type Element: Clone;
    fn elements(&self) -> impl Iterator<Item = &Self::Element>;
    fn has(&self, element: &Self::Element) -> bool;
    fn put(&mut self, element: Self::Element);
    fn drop_element(&mut self, element: &Self::Element);
    fn is_empty(&self) -> bool;
}

impl<T: Eq + Hash + Clone, S: BuildHasher + Default + Clone> SetOf
    for std::collections::HashSet<T, S>
{
    type Element = T;

    fn elements(&self) -> impl Iterator<Item = &T> {
        self.iter()
    }

    fn has(&self, element: &T) -> bool {
        self.contains(element)
    }

    fn put(&mut self, element: T) {
        self.insert(element);
    }

    fn drop_element(&mut self, element: &T) {
        self.remove(element);
    }

    fn is_empty(&self) -> bool {
        std::collections::HashSet::is_empty(self)
    }
}

impl<T: Ord + Clone> SetOf for std::collections::BTreeSet<T> {
    type Element = T;

    fn elements(&self) -> impl Iterator<Item = &T> {
        self.iter()
    }

    fn has(&self, element: &T) -> bool {
        self.contains(element)
    }

    fn put(&mut self, element: T) {
        self.insert(element);
    }

    fn drop_element(&mut self, element: &T) {
        self.remove(element);
    }

    fn is_empty(&self) -> bool {
        std::collections::BTreeSet::is_empty(self)
    }
}

/// A list used as a set whose readers do not depend on its order: the
/// index's elements, less those the fork dropped, with those it added
/// appended in the fork's order. An emptied list is absent, as its owners
/// prune it.
pub(crate) fn merge_list<T: Clone + Eq + Hash>(
    current: &mut Option<Vec<T>>,
    frozen: Option<&Vec<T>>,
    fork: Option<&Vec<T>>,
) -> Merged {
    let frozen_slice = frozen.map_or(&[][..], Vec::as_slice);
    let fork = fork.map_or(&[][..], Vec::as_slice);
    if frozen_slice.len() <= 8 && fork.len() <= 8 && current.as_ref().map_or(0, Vec::len) <= 32 {
        let merged = current.get_or_insert_with(Vec::new);
        if !frozen_slice.is_empty() {
            merged.retain(|element| !frozen_slice.contains(element) || fork.contains(element));
        }
        for element in fork {
            if !frozen_slice.contains(element) && !merged.contains(element) {
                merged.push(element.clone());
            }
        }
        prune(current, Vec::is_empty);
        return Ok(());
    }
    let frozen = frozen_slice.iter().collect::<rustc_hash::FxHashSet<_>>();
    let kept = fork.iter().collect::<rustc_hash::FxHashSet<_>>();
    let merged = current.get_or_insert_with(Vec::new);
    merged.retain(|element| !frozen.contains(element) || kept.contains(element));
    let added = {
        let mut present = merged.iter().collect::<rustc_hash::FxHashSet<_>>();
        fork.iter()
            .filter(|element| !frozen.contains(element) && present.insert(element))
            .cloned()
            .collect::<Vec<_>>()
    };
    merged.extend(added);
    prune(current, Vec::is_empty);
    Ok(())
}

/// [`merge_list`] for a list its owners keep sorted by `key` without
/// duplicates: the merged list is sorted the same way.
pub(crate) fn merge_sorted_by<T: Clone + Eq + Hash, K: Ord>(
    current: &mut Option<Vec<T>>,
    frozen: Option<&Vec<T>>,
    fork: Option<&Vec<T>>,
    key: impl Fn(&T) -> K,
) -> Merged {
    merge_list(current, frozen, fork)?;
    if let Some(merged) = current {
        merged.sort_by_key(key);
    }
    Ok(())
}

/// No merge: for a value only one task of a superstep should change, so two
/// tasks changing it apart conflict.
pub(crate) fn refuse<V>(_: &mut Option<V>, _: Option<&V>, _: Option<&V>) -> Merged {
    Err(Conflict)
}

/// The index's value, for a value the domain's `prepare … then …` hook
/// rebuilds from the merged state after the install.
pub(crate) fn rebuilt<V>(_: &mut Option<V>, _: Option<&V>, _: Option<&V>) -> Merged {
    Ok(())
}

/// A map whose keys each task changes apart: the index's entries with each
/// entry the fork changed taken in, merged by `inner` where the index changed
/// it too. An emptied map is absent, as its owners prune it.
pub(crate) fn merge_map<M: MapOf>(
    current: &mut Option<M>,
    frozen: Option<&M>,
    fork: Option<&M>,
    inner: Merge<M::Value>,
) -> Merged {
    fn apply_entry<M: MapOf>(
        merged: &mut M,
        key: &M::Key,
        before: Option<&M::Value>,
        value: Option<&M::Value>,
        inner: Merge<M::Value>,
    ) -> Merged {
        let now = merged.entry_of(key);
        if now == before {
            match value {
                Some(value) => merged.put_entry(key.clone(), value.clone()),
                None => merged.drop_entry(key),
            }
            return Ok(());
        }
        let identical = now == value;
        let mut slot = merged.take_entry(key);
        match inner(&mut slot, before, value) {
            Ok(()) => {
                if let Some(slot) = slot {
                    merged.put_entry(key.clone(), slot);
                }
                Ok(())
            }
            Err(Conflict) if identical => {
                if let Some(value) = value {
                    merged.put_entry(key.clone(), value.clone());
                }
                Ok(())
            }
            Err(conflict) => Err(conflict),
        }
    }

    let merged = current.get_or_insert_with(M::default);
    M::changed(frozen, fork, |key, before, value| {
        apply_entry(merged, key, before, value, inner)
    })?;
    prune(current, M::is_empty);
    Ok(())
}

/// Visits each key whose value differs between `frozen` and `fork`, with both
/// values, comparing every entry.
pub(crate) fn changed_entries<M: MapOf>(
    frozen: Option<&M>,
    fork: Option<&M>,
    mut visit: impl FnMut(&M::Key, Option<&M::Value>, Option<&M::Value>) -> Merged,
) -> Merged {
    let mut matched_in_frozen = 0usize;
    if let Some(fork_map) = fork {
        for (key, value) in fork_map.iter_of() {
            let before = frozen.and_then(|map| map.entry_of(key));
            if before.is_some() {
                matched_in_frozen += 1;
            }
            if before != Some(value) {
                visit(key, before, Some(value))?;
            }
        }
    }
    if let Some(frozen_map) = frozen
        && matched_in_frozen < frozen_map.len_of()
    {
        for (key, before) in frozen_map.iter_of() {
            if fork.is_none_or(|map| map.entry_of(key).is_none()) {
                visit(key, Some(before), None)?;
            }
        }
    }
    Ok(())
}

/// A map [`merge_map`] merges key by key.
pub(crate) trait MapOf: Clone + Default {
    type Key: Clone;
    type Value: Clone + PartialEq;
    fn iter_of(&self) -> impl Iterator<Item = (&Self::Key, &Self::Value)>;
    fn len_of(&self) -> usize;
    fn entry_of(&self, key: &Self::Key) -> Option<&Self::Value>;
    fn put_entry(&mut self, key: Self::Key, value: Self::Value);
    fn take_entry(&mut self, key: &Self::Key) -> Option<Self::Value>;
    fn drop_entry(&mut self, key: &Self::Key);
    fn is_empty(&self) -> bool;

    /// [`changed_entries`], for a map that can tell what `fork`, cloned from
    /// `frozen`, still shares with it.
    fn changed(
        frozen: Option<&Self>,
        fork: Option<&Self>,
        visit: impl FnMut(&Self::Key, Option<&Self::Value>, Option<&Self::Value>) -> Merged,
    ) -> Merged {
        changed_entries(frozen, fork, visit)
    }
}

impl<K: Eq + Hash + Clone, V: Clone + PartialEq, S: BuildHasher + Default + Clone> MapOf
    for std::collections::HashMap<K, V, S>
{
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
        std::collections::HashMap::is_empty(self)
    }
}

impl<K: Eq + Hash + Clone, V: Clone + PartialEq> MapOf for DenseMap<K, V> {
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
        DenseMap::is_empty(self)
    }
}

impl<K: Ord + Clone, V: Clone + PartialEq> MapOf for std::collections::BTreeMap<K, V> {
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
        std::collections::BTreeMap::is_empty(self)
    }
}

/// Installs a field, merging by the field's [`Merge`] when it names one.
/// Returns whether it conflicted.
macro_rules! install_field {
    ($current:expr, $frozen:expr, $fork:expr) => {
        $crate::db_index::cow_shards::TaskFork::install_task(&mut $current, &$frozen, $fork)
    };
    ($current:expr, $frozen:expr, $fork:expr, $merge:expr) => {
        $crate::db_index::cow_shards::MergeFork::install_merging(
            &mut $current,
            &$frozen,
            $fork,
            $merge,
        )
    };
}
pub(crate) use install_field;

/// [`install_field!`] of a field's value in each fork of a column, in order:
/// the places of the forks that conflicted.
macro_rules! install_column {
    ($current:expr, $frozen:expr, $forks:expr) => {
        $crate::db_index::cow_shards::TaskFork::install_tasks(&mut $current, &$frozen, $forks)
    };
    ($current:expr, $frozen:expr, $forks:expr, $merge:expr) => {
        $crate::db_index::cow_shards::MergeFork::install_merging_tasks(
            &mut $current,
            &$frozen,
            $forks,
            $merge,
        )
    };
}
pub(crate) use install_column;

/// What a domain's `prepare` hook takes before its fields are installed.
macro_rules! prepare_install {
    ($index:ident, $frozen:ident, $fork:ident) => {
        ()
    };
    ($index:ident, $frozen:ident, $fork:ident, $before:ident) => {
        $index.$before($frozen, &$fork)
    };
}
pub(crate) use prepare_install;

/// Runs a domain's `then` hook, handing it what `prepare` took.
macro_rules! finish_install {
    ($index:ident, $plan:ident, [], []) => {
        let () = $plan;
    };
    ($index:ident, $plan:ident, [], [$after:ident]) => {{
        let () = $plan;
        $index.$after();
    }};
    ($index:ident, $plan:ident, [$before:ident], [$after:ident]) => {
        $index.$after($plan)
    };
}
pub(crate) use finish_install;

/// Forks and installs an index field by field. Every field is listed, so a
/// new field has to say how a task forks it; `field => merge` names the
/// [`Merge`] for values two tasks change apart. `then` runs after an install,
/// with what `prepare` took from the index and the fork before it.
/// `by_field` installs a superstep's forks field by field in parallel
/// instead, each field taking the forks in order; with `plan => settle`,
/// `plan` first installs in fork order the fields the hooks read, and
/// `settle` runs once every fork is in.
macro_rules! task_fork_fields {
    ($ty:ty { $($(#[$attr:meta])* $field:ident $(=> $merge:expr)?),* $(,)? } $(prepare $before:ident)? $(then $after:ident)? $(by_field $($plan:ident => $settle:ident)?)?) => {
        impl $crate::db_index::cow_shards::TaskFork for $ty {
            fn task_fork(&self) -> Self {
                Self {
                    $($(#[$attr])* $field: $crate::db_index::cow_shards::TaskFork::task_fork(&self.$field),)*
                }
            }

            fn wrote(&self, frozen: &Self) -> bool {
                $($(#[$attr])* if $crate::db_index::cow_shards::TaskFork::wrote(&self.$field, &frozen.$field) {
                    return true;
                })*
                false
            }

            fn install_task(&mut self, frozen: &Self, fork: Self) -> bool {
                let mut conflicts = Vec::new();
                self.install_task_reporting(frozen, fork, &mut conflicts);
                !conflicts.is_empty()
            }

            fn flatten(&mut self) {
                $($(#[$attr])* $crate::db_index::cow_shards::TaskFork::flatten(&mut self.$field);)*
            }
        }

        impl $ty {
            /// [`TaskFork::install_task`](crate::db_index::cow_shards::TaskFork::install_task),
            /// adding to `conflicts` every field that conflicted.
            pub(crate) fn install_task_reporting(
                &mut self,
                frozen: &Self,
                fork: Self,
                conflicts: &mut Vec<&'static str>,
            ) {
                let plan = $crate::db_index::cow_shards::prepare_install!(self, frozen, fork $(, $before)?);
                let Self { $($(#[$attr])* $field),* } = fork;
                $($(#[$attr])* if $crate::db_index::cow_shards::install_field!(self.$field, frozen.$field, $field $(, $merge)?) {
                    conflicts.push(concat!(stringify!($ty), ".", stringify!($field)));
                })*
                $crate::db_index::cow_shards::finish_install!(self, plan, [$($before)?], [$($after)?]);
            }

            /// Installs a superstep's `forks`, each with its place, adding to
            /// `conflicts` at that place every field that conflicted.
            #[allow(dead_code, reason = "an index nested in another installs through it")]
            pub(crate) fn install_tasks_reporting(
                &mut self,
                frozen: &Self,
                forks: Vec<(usize, Self)>,
                conflicts: &mut [Vec<&'static str>],
            ) {
                $crate::db_index::cow_shards::install_tasks_body!(
                    $ty, self, frozen, forks, conflicts,
                    [$(by_field $($plan => $settle)?)?],
                    { $($(#[$attr])* $field $(=> $merge)?),* }
                );
            }
        }
    };
}
pub(crate) use task_fork_fields;

/// The body of a domain's superstep install: fork by fork, or field by field
/// in parallel under `by_field`.
macro_rules! install_tasks_body {
    ($ty:ty, $index:ident, $frozen:ident, $forks:ident, $conflicts:ident, [], { $($(#[$attr:meta])* $field:ident $(=> $merge:expr)?),* }) => {
        for (at, fork) in $forks {
            $index.install_task_reporting($frozen, fork, &mut $conflicts[at]);
        }
    };
    ($ty:ty, $index:ident, $frozen:ident, $forks:ident, $conflicts:ident, [by_field $($plan:ident => $settle:ident)?], { $($(#[$attr:meta])* $field:ident $(=> $merge:expr)?),* }) => {{
        let mut forks = $forks;
        $(let plan = $index.$plan($frozen, &mut forks);)?
        let mut reported: Vec<Vec<usize>> = Vec::new();
        $($(#[$attr])* {
            let _ = stringify!($field);
            reported.push(Vec::new());
        })*
        rayon::scope(|scope| {
            let mut out = reported.iter_mut();
            $($(#[$attr])* {
                let target = &mut $index.$field;
                let base = &$frozen.$field;
                let mut column = Vec::new();
                for (at, fork) in &mut forks {
                    if $crate::db_index::cow_shards::TaskFork::wrote(&fork.$field, base) {
                        column.push((*at, std::mem::replace(&mut fork.$field, base.clone())));
                    }
                }
                let out = out.next().expect("a report per field");
                if !column.is_empty() {
                    $crate::par::spawn(scope, Box::new(move || {
                        *out = $crate::db_index::cow_shards::install_column!(*target, *base, column $(, $merge)?);
                    }));
                }
            })*
        });
        let mut reported = reported.into_iter();
        $($(#[$attr])* for at in reported.next().expect("a report per field") {
            $conflicts[at].push(concat!(stringify!($ty), ".", stringify!($field)));
        })*
        $($index.$settle(plan);)?
    }};
}
pub(crate) use install_tasks_body;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::LuaDeclId;

    fn owner(file: u32, position: u32) -> LuaTypeOwner {
        LuaTypeOwner::Decl(LuaDeclId::new(FileId { id: file }, position.into()))
    }

    /// A value that counts how often it is copied.
    #[derive(Debug, PartialEq)]
    struct Counted(std::rc::Rc<std::cell::Cell<usize>>);

    impl Clone for Counted {
        fn clone(&self) -> Self {
            self.0.set(self.0.get() + 1);
            Self(self.0.clone())
        }
    }

    /// Consuming a map no other map shares moves its entries out instead of
    /// copying them.
    #[test]
    fn consuming_an_unshared_map_copies_no_entry() {
        let copies = std::rc::Rc::new(std::cell::Cell::new(0));
        let mut map = CowShards::<FileId, Counted>::default();
        for file in 0..4 {
            map.insert(FileId { id: file }, Counted(copies.clone()));
        }

        let entries = map.into_iter().count();

        assert_eq!(entries, 4);
        assert_eq!(copies.get(), 0);
    }

    fn path_key(name: &str) -> LuaMemberKey {
        LuaMemberKey::name(name)
    }

    fn sorted<K: Eq + Hash + std::fmt::Debug, V: std::fmt::Debug>(
        map: &CowShards<K, V>,
    ) -> Vec<String> {
        let mut entries: Vec<String> = map.iter().map(|entry| format!("{entry:?}")).collect();
        entries.sort();
        entries
    }

    fn rendered<K: std::fmt::Debug, V: std::fmt::Debug>(entries: Vec<(K, V)>) -> Vec<String> {
        let mut entries: Vec<String> = entries
            .iter()
            .map(|(k, v)| format!("{:?}", (k, v)))
            .collect();
        entries.sort();
        entries
    }

    #[test]
    fn fork_writes_stay_out_of_the_base_until_installed() {
        let mut base: CowShards<LuaTypeOwner, u32> = CowShards::default();
        base.insert(owner(1, 0), 10);
        base.insert(owner(2, 0), 20);

        let frozen = base.clone();
        let mut fork = base.fork();
        fork.insert(owner(1, 4), 14);
        *fork.get_mut(&owner(2, 0)).unwrap() = 21;
        fork.insert(owner(9, 0), 90);

        assert_eq!(
            (
                base.get(&owner(1, 4)),
                base.get(&owner(2, 0)),
                base.get(&owner(9, 0))
            ),
            (None, Some(&20), None)
        );
        assert_eq!(
            (
                fork.get(&owner(1, 4)),
                fork.get(&owner(2, 0)),
                fork.get(&owner(9, 0))
            ),
            (Some(&14), Some(&21), Some(&90))
        );

        base.install(&frozen, fork);
        assert_eq!(
            (
                base.get(&owner(1, 4)),
                base.get(&owner(2, 0)),
                base.get(&owner(9, 0))
            ),
            (Some(&14), Some(&21), Some(&90))
        );
    }

    #[test]
    fn a_map_a_fork_replaces_whole_is_installed_whole() {
        let mut base: CowShards<LuaTypeOwner, u32> = CowShards::default();
        base.insert(owner(1, 0), 10);
        base.insert(owner(2, 0), 20);
        let frozen = base.clone();
        let fork: CowShards<LuaTypeOwner, u32> = [(owner(3, 0), 30)].into_iter().collect();

        assert!(TaskFork::wrote(&fork, &frozen));
        base.install(&frozen, fork);
        assert_eq!(sorted(&base), rendered(vec![(owner(3, 0), 30)]));
    }

    #[test]
    fn forks_writing_other_keys_of_one_page_both_land() {
        let mut base: CowShards<LuaMemberKey, u32> = CowShards::default();
        let frozen = base.clone();
        let mut first = frozen.fork();
        first.insert(path_key("a"), 1);
        let mut second = frozen.fork();
        second.insert(path_key("b"), 2);

        assert!(!base.install(&frozen, first));
        assert!(!base.install(&frozen, second));
        assert_eq!(
            sorted(&base),
            rendered(vec![(path_key("a"), 1), (path_key("b"), 2)])
        );
    }

    #[test]
    fn forks_writing_one_key_apart_conflict_unless_they_agree() {
        let mut base: CowShards<LuaMemberKey, u32> = CowShards::default();
        base.insert(path_key("a"), 0);
        let frozen = base.clone();
        let mut first = frozen.fork();
        first.insert(path_key("a"), 1);
        let mut agreeing = frozen.fork();
        agreeing.insert(path_key("a"), 1);
        let mut other = frozen.fork();
        other.insert(path_key("a"), 2);

        assert!(!base.install(&frozen, first));
        assert!(!base.clone().install(&frozen, agreeing));
        assert!(base.install(&frozen, other));
    }

    #[test]
    fn fork_copies_only_the_shards_it_changes() {
        let mut base: CowShards<LuaTypeOwner, u32> = CowShards::default();
        base.insert(owner(1, 0), 10);
        let mut fork = base.fork();
        assert_eq!(fork.remove(&owner(1, 8)), None);
        assert_eq!(fork.get_mut(&owner(1, 8)), None);
        assert!(fork.dirty.is_empty());
    }

    #[test]
    fn a_clone_is_independent_of_its_source() {
        let mut base: CowShards<LuaMemberKey, u32> = CowShards::default();
        for (at, name) in ["a", "b", "c"].into_iter().enumerate() {
            base.insert(path_key(name), at as u32);
        }
        let mut copy = base.clone();
        copy.remove(&path_key("a"));
        copy.insert(path_key("d"), 3);
        *copy.entry(path_key("b")).or_default() += 10;

        assert_eq!(
            sorted(&base),
            rendered(vec![
                (path_key("a"), 0),
                (path_key("b"), 1),
                (path_key("c"), 2)
            ])
        );
        assert_eq!(
            sorted(&copy),
            rendered(vec![
                (path_key("b"), 11),
                (path_key("c"), 2),
                (path_key("d"), 3)
            ])
        );
    }

    #[test]
    fn iteration_sees_base_and_dirty_shards_once_each() {
        let mut base: CowShards<LuaTypeOwner, u32> = CowShards::default();
        base.insert(owner(1, 0), 10);
        base.insert(owner(3, 0), 30);
        let mut fork = base.fork();
        fork.insert(owner(1, 2), 12);
        fork.insert(owner(40, 0), 400);

        assert_eq!(fork.len(), 4);
        assert_eq!(
            sorted(&fork),
            rendered(vec![
                (owner(1, 0), 10),
                (owner(1, 2), 12),
                (owner(3, 0), 30),
                (owner(40, 0), 400)
            ])
        );
        assert_eq!(
            sorted(&base),
            rendered(vec![(owner(1, 0), 10), (owner(3, 0), 30)])
        );
    }

    #[test]
    fn file_entries_hold_exactly_that_files_keys() {
        let mut map: CowShards<LuaTypeOwner, u32> = CowShards::default();
        map.insert(owner(1, 0), 10);
        map.insert(owner(1, 5), 15);
        map.insert(owner(2, 0), 20);
        let mut entries: Vec<u32> = map
            .file_entries(FileId { id: 1 })
            .map(|(_, v)| *v)
            .collect();
        entries.sort_unstable();
        assert_eq!(entries, vec![10, 15]);
    }

    #[test]
    fn a_dirty_shard_answers_reads_and_writes_without_touching_the_base() {
        let mut base: CowShards<LuaTypeOwner, u32> = CowShards::default();
        for file in 0..64 {
            base.insert(owner(file, 0), file);
        }
        let mut fork = base.fork();
        for file in 0..64 {
            *fork.get_mut(&owner(file, 0)).unwrap() += 100;
        }
        assert_eq!(fork.dirty.len(), 64);
        assert!((0..64).all(|file| fork.get(&owner(file, 0)) == Some(&(file + 100))));
        assert!((0..64).all(|file| base.get(&owner(file, 0)) == Some(&file)));
    }

    #[test]
    fn a_cow_cell_copies_on_the_first_write_through_a_shared_value() {
        let mut base: CowCell<Vec<u32>> = CowCell::default();
        base.push(1);
        let mut copy = base.clone();
        copy.push(2);
        assert_eq!((&*base, &*copy), (&vec![1], &vec![1, 2]));
    }

    type Set = std::collections::BTreeSet<u32>;
    type Map = std::collections::BTreeMap<u32, u32>;

    fn set(elements: &[u32]) -> Set {
        elements.iter().copied().collect()
    }

    fn map(entries: &[(u32, u32)]) -> Map {
        entries.iter().copied().collect()
    }

    /// What `merge` makes of `current`, or its conflict.
    fn merged<V: Clone>(
        merge: Merge<V>,
        current: Option<&V>,
        frozen: Option<&V>,
        fork: Option<&V>,
    ) -> Result<Option<V>, Conflict> {
        let mut value = current.cloned();
        merge(&mut value, frozen, fork).map(|()| value)
    }

    #[test]
    fn sums_take_in_both_tasks_changes() {
        assert_eq!(
            merged(merge_sum, Some(&15u64), Some(&10), Some(&13)),
            Ok(Some(18))
        );
    }

    #[test]
    fn sums_that_cancel_out_are_absent() {
        assert_eq!(
            merged(merge_sum, Some(&7u64), Some(&10), Some(&3)),
            Ok(None)
        );
    }

    #[test]
    fn sums_wrap_like_the_fingerprints_they_merge() {
        assert_eq!(
            merged(merge_sum, Some(&1u64), Some(&u64::MAX), Some(&0)),
            Ok(Some(2))
        );
    }

    #[test]
    fn sets_keep_the_index_additions_and_take_the_fork_removals_and_additions() {
        let merged = merged(
            merge_set,
            Some(&set(&[1, 2, 4])),
            Some(&set(&[1, 2])),
            Some(&set(&[2, 5])),
        );
        assert_eq!(merged, Ok(Some(set(&[2, 4, 5]))));
    }

    #[test]
    fn sets_both_tasks_emptied_are_absent() {
        assert_eq!(
            merged(
                merge_set,
                Some(&set(&[2])),
                Some(&set(&[1, 2])),
                Some(&set(&[1]))
            ),
            Ok(None)
        );
    }

    #[test]
    fn sets_both_tasks_created_are_their_union() {
        assert_eq!(
            merged(merge_set, Some(&set(&[1])), None, Some(&set(&[2]))),
            Ok(Some(set(&[1, 2])))
        );
    }

    #[test]
    fn maps_merge_a_key_both_tasks_changed_once() {
        let merged = merged(
            |current, frozen, fork| merge_map(current, frozen, fork, merge_sum),
            Some(&map(&[(1, 12), (2, 2)])),
            Some(&map(&[(1, 10), (2, 2)])),
            Some(&map(&[(1, 11), (2, 2), (3, 3)])),
        );
        assert_eq!(merged, Ok(Some(map(&[(1, 13), (2, 2), (3, 3)]))));
    }

    #[test]
    fn maps_take_a_removal_only_the_fork_made() {
        let merged = merged(
            |current, frozen, fork| merge_map(current, frozen, fork, refuse),
            Some(&map(&[(1, 1), (2, 2), (4, 4)])),
            Some(&map(&[(1, 1), (2, 2)])),
            Some(&map(&[(1, 1)])),
        );
        assert_eq!(merged, Ok(Some(map(&[(1, 1), (4, 4)]))));
    }

    #[test]
    fn maps_conflict_where_their_values_conflict() {
        let merged = merged(
            |current, frozen, fork| merge_map(current, frozen, fork, refuse),
            Some(&map(&[(1, 2)])),
            Some(&map(&[(1, 1)])),
            Some(&map(&[(1, 3)])),
        );
        assert_eq!(merged, Err(Conflict));
    }

    #[test]
    fn lists_keep_the_index_order_and_append_the_fork_additions() {
        let merged = merged(
            merge_list,
            Some(&vec![3, 1, 7]),
            Some(&vec![3, 1]),
            Some(&vec![9, 3, 8]),
        );
        assert_eq!(merged, Ok(Some(vec![3, 7, 9, 8])));
    }

    #[test]
    fn sorted_lists_stay_sorted() {
        let merged = merged(
            |current, frozen, fork| {
                merge_sorted_by(current, frozen, fork, |element: &u32| *element)
            },
            Some(&vec![1, 5]),
            Some(&vec![1]),
            Some(&vec![1, 3]),
        );
        assert_eq!(merged, Ok(Some(vec![1, 3, 5])));
    }

    /// Forks of `frozen` that overlap: two change one key apart, one agrees
    /// with the first, one removes a key, and two write shards no other does.
    fn overlapping_forks(
        frozen: &CowShards<LuaTypeOwner, u64>,
    ) -> Vec<(usize, CowShards<LuaTypeOwner, u64>)> {
        let mut forks = vec![frozen.fork(); 5];
        forks[0].insert(owner(1, 0), 11);
        forks[0].insert(owner(3, 0), 30);
        forks[1].insert(owner(1, 0), 12);
        forks[1].remove(&owner(2, 0));
        forks[2].insert(owner(1, 0), 11);
        forks[2].insert(owner(4, 1), 41);
        forks[3].insert(owner(5, 0), 50);
        forks[4].insert(owner(1, 1), 7);
        forks.into_iter().enumerate().collect()
    }

    #[test]
    fn forks_installed_together_leave_what_installing_them_one_by_one_leaves() {
        let mut base: CowShards<LuaTypeOwner, u64> = CowShards::default();
        for file in 1..=4 {
            base.insert(owner(file, 0), u64::from(file) * 10);
        }
        let frozen = base.clone();
        for merge in [None, Some(merge_sum as Merge<u64>)] {
            let mut one_by_one = base.clone();
            let one_by_one_conflicts = overlapping_forks(&frozen)
                .into_iter()
                .filter_map(|(place, fork)| {
                    one_by_one
                        .install_with(&frozen, fork, merge)
                        .then_some(place)
                })
                .collect::<Vec<_>>();
            let mut together = base.clone();
            let together_conflicts =
                together.install_all(&frozen, overlapping_forks(&frozen), merge);
            assert_eq!(together_conflicts, one_by_one_conflicts);
            assert_eq!(sorted(&together), sorted(&one_by_one));
        }
    }

    #[test]
    fn installing_with_a_merge_takes_in_both_tasks_changes_to_a_key() {
        let mut base: CowShards<LuaMemberKey, u64> = CowShards::default();
        base.insert(path_key("a"), 10);
        let frozen = base.clone();
        let mut first = frozen.fork();
        *first.get_mut(&path_key("a")).unwrap() += 2;
        let mut second = frozen.fork();
        *second.get_mut(&path_key("a")).unwrap() += 3;

        assert!(!base.install_merging(&frozen, first, merge_sum));
        assert!(!base.install_merging(&frozen, second, merge_sum));
        assert_eq!(base.get(&path_key("a")), Some(&15));
    }

    #[test]
    fn an_install_into_a_shared_table_reads_back_takes_writes_and_flattens() {
        let mut base: CowShards<LuaTypeOwner, u32> = CowShards::default();
        base.insert(owner(1, 0), 10);
        let frozen = base.fork();
        let mut fork = frozen.fork();
        fork.insert(owner(2, 0), 20);

        assert!(!base.install(&frozen, fork));
        *base.get_mut(&owner(2, 0)).unwrap() += 1;
        base.insert(owner(1, 5), 15);
        drop(frozen);
        TaskFork::flatten(&mut base);
        assert_eq!(
            (base.dirty.is_empty(), sorted(&base)),
            (
                true,
                rendered(vec![
                    (owner(1, 0), 10),
                    (owner(1, 5), 15),
                    (owner(2, 0), 21)
                ])
            )
        );
    }

    type Model = std::collections::BTreeMap<(u32, u32), u64>;

    fn entries_of(map: &CowShards<LuaTypeOwner, u64>) -> Vec<String> {
        assert_eq!(map.iter().count(), map.len());
        sorted(map)
    }

    fn model_entries(model: &Model) -> Vec<String> {
        rendered(
            model
                .iter()
                .map(|((file, position), value)| (owner(*file, *position), *value))
                .collect(),
        )
    }

    /// Applies one write picked by `pick` to a map and its model through each
    /// way a map is written.
    fn write_both(map: &mut CowShards<LuaTypeOwner, u64>, model: &mut Model, pick: u64) {
        let at = ((pick % 3) as u32, (pick / 3 % 4) as u32);
        let key = owner(at.0, at.1);
        match pick / 12 % 6 {
            0 => assert_eq!(map.insert(key, pick), model.insert(at, pick)),
            1 => assert_eq!(map.remove(&key), model.remove(&at)),
            2 => {
                *map.entry(key).or_default() += 1;
                *model.entry(at).or_default() += 1;
            }
            3 => {
                if let Entry::Occupied(entry) = map.entry(key) {
                    entry.remove();
                }
                model.remove(&at);
            }
            4 => {
                let value = map.get_mut(&key).map(|value| {
                    *value += 7;
                    *value
                });
                let expected = model.get_mut(&at).map(|value| {
                    *value += 7;
                    *value
                });
                assert_eq!(value, expected);
            }
            _ => {
                map.retain(|_, value| *value % 5 != 0);
                model.retain(|_, value| *value % 5 != 0);
            }
        }
    }

    /// A chain of forks, installs and flattens holds what plain maps written
    /// the same way hold, whichever of them kept its writes over a shared
    /// shard.
    #[test]
    fn forks_installs_and_flattens_hold_what_plain_maps_hold() {
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state >> 8
        };
        let mut base: CowShards<LuaTypeOwner, u64> = CowShards::default();
        let mut model = Model::new();
        for round in 0..400 {
            let frozen = base.clone();
            let frozen_model = model.clone();
            let mut fork = frozen.fork();
            for _ in 0..next() % 5 {
                write_both(&mut fork, &mut model, next());
            }
            assert_eq!(entries_of(&fork), model_entries(&model));
            assert_eq!(entries_of(&frozen), model_entries(&frozen_model));
            let changed: std::collections::BTreeSet<String> =
                CowShards::changed_keys(&frozen, &fork)
                    .iter()
                    .map(|key| format!("{key:?}"))
                    .collect();
            let expected = (0..3)
                .flat_map(|file| (0..4).map(move |position| (file, position)))
                .filter(|at| model.get(at) != frozen_model.get(at))
                .map(|at| format!("{:?}", owner(at.0, at.1)))
                .collect();
            assert_eq!(changed, expected);
            assert!(!base.install(&frozen, fork));
            assert_eq!(entries_of(&base), model_entries(&model));
            drop(frozen);
            if round % 3 == 0 {
                TaskFork::flatten(&mut base);
            }
            write_both(&mut base, &mut model, next());
            assert_eq!(entries_of(&base), model_entries(&model));
        }
    }

    #[test]
    fn a_fork_copies_only_the_entries_it_writes() {
        #[derive(Debug, PartialEq)]
        struct Tracked(u32);
        thread_local! {
            static COPIES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
        }
        impl Clone for Tracked {
            fn clone(&self) -> Self {
                COPIES.with(|copies| copies.set(copies.get() + 1));
                Self(self.0)
            }
        }
        let mut base: CowShards<LuaTypeOwner, Tracked> = CowShards::default();
        for position in 0..64 {
            base.insert(owner(1, position), Tracked(position));
        }
        let mut fork = base.fork();
        fork.get_mut(&owner(1, 7)).expect("held").0 = 70;
        fork.insert(owner(1, 99), Tracked(99));
        assert_eq!(COPIES.with(std::cell::Cell::get), 1);
    }

    #[test]
    fn a_refused_merge_conflicts_and_takes_the_fork_value() {
        let mut base: CowShards<LuaMemberKey, u64> = CowShards::default();
        base.insert(path_key("a"), 10);
        let frozen = base.clone();
        let mut first = frozen.fork();
        first.insert(path_key("a"), 11);
        let mut second = frozen.fork();
        second.insert(path_key("a"), 12);

        assert!(!base.install_merging(&frozen, first, refuse));
        assert!(base.install_merging(&frozen, second, refuse));
        assert_eq!(base.get(&path_key("a")), Some(&12));
    }

    #[test]
    fn scalars_merge_by_their_rule() {
        let (mut base, frozen) = (13u64, 10u64);
        assert!(!base.install_merging(&frozen, 11, merge_sum));
        assert_eq!(base, 14);
    }

    #[test]
    fn two_tasks_making_the_same_change_to_a_sum_both_count() {
        let mut base: CowShards<LuaMemberKey, u64> = CowShards::default();
        base.insert(path_key("a"), 10);
        let frozen = base.clone();
        let forks = [1, 2].map(|_| {
            let mut fork = frozen.fork();
            *fork.get_mut(&path_key("a")).unwrap() += 1;
            fork
        });
        let mut one_by_one = base.clone();
        for fork in forks.clone() {
            assert!(!one_by_one.install_merging(&frozen, fork, merge_sum));
        }
        let mut together = base.clone();
        let conflicts = together.install_all(
            &frozen,
            forks.into_iter().enumerate().collect(),
            Some(merge_sum),
        );
        let (mut scalar, scalar_frozen) = (10u64, 10u64);
        for fork in [11, 11] {
            assert!(!scalar.install_merging(&scalar_frozen, fork, merge_sum));
        }

        assert_eq!(
            (
                one_by_one.get(&path_key("a")),
                together.get(&path_key("a")),
                conflicts,
                scalar
            ),
            (Some(&12), Some(&12), Vec::new(), 12)
        );
    }

    #[test]
    fn a_cell_a_fork_copied_without_changing_leaves_the_index_value() {
        let base_cell: CowCell<Set> = set(&[1]).into();
        let frozen = base_cell.clone();
        let mut base = base_cell;
        base.insert(2);
        let mut fork = frozen.clone();
        fork.remove(&9);

        assert!(!base.install_merging(&frozen, fork, merge_set));
        assert_eq!(*base, set(&[1, 2]));
    }

    #[test]
    fn a_cell_merges_what_both_tasks_changed() {
        let frozen: CowCell<Set> = set(&[1]).into();
        let mut base = frozen.clone();
        base.insert(2);
        let mut fork = frozen.clone();
        fork.remove(&1);
        fork.insert(3);

        assert!(!base.install_merging(&frozen, fork, merge_set));
        assert_eq!(*base, set(&[2, 3]));
    }

    #[test]
    fn cow_file_map_isolates_single_file_writes_and_installs_forks() {
        let mut base = CowFileMap::<Vec<u32>>::default();
        let f1 = FileId::new(1);
        let f2 = FileId::new(300);
        let f3 = FileId::new(301);
        base.insert(f1, vec![10]);
        base.insert(f2, vec![20]);

        let snapshot = base.clone();
        // Mutating f1 and inserting f3 while `snapshot` shares the table leaves f2's Arc shared.
        base.get_mut(&f1).unwrap().push(11);
        base.insert(f3, vec![30]);
        assert!(Arc::ptr_eq(
            base.held(f2.id).unwrap(),
            snapshot.held(f2.id).unwrap()
        ));
        assert_eq!(base.get(&f1), Some(&vec![10, 11]));
        assert_eq!(snapshot.get(&f1), Some(&vec![10]));
        assert_eq!(snapshot.get(&f3), None);

        // Removing f2 marks it absent in `base` without touching `snapshot`.
        assert!(base.remove(&f2).is_some());
        assert_eq!(base.get(&f2), None);
        assert_eq!(snapshot.get(&f2), Some(&vec![20]));

        drop(snapshot);
        base.flatten();
        assert_eq!(base.get(&f1), Some(&vec![10, 11]));
        assert_eq!(base.get(&f2), None);
        assert_eq!(base.get(&f3), Some(&vec![30]));

        // TaskFork install propagates forked changes and detects conflicts.
        let frozen = base.clone();
        let mut fork = frozen.task_fork();
        assert!(!fork.wrote(&frozen));
        fork.get_or_insert_default(f2).push(99);
        assert!(fork.wrote(&frozen));
        assert!(!base.install_task(&frozen, fork));
        assert_eq!(base.get(&f2), Some(&vec![99]));
    }
}
