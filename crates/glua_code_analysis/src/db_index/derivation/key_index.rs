use hashbrown::HashTable;
use hashbrown::hash_table::Entry;
use rayon::prelude::*;

use super::KeyIdx;

const SHARDS: usize = 16;

/// Marks a key claimed for a batch that has no slot yet, over the place of
/// the first such key in the batch.
const PENDING: KeyIdx = 1 << 31;

/// Finds each live key slot by its key's hash. Keys are filed under the low
/// half of their hash, in shards a batch fills on several threads.
#[derive(Debug, Clone, Default)]
pub(super) struct KeyIndex {
    shards: [HashTable<KeyIdx>; SHARDS],
}

/// A hash whose low bits are `half`'s, and whose high bits mix all of it.
fn spread(half: u32) -> u64 {
    u64::from(half).wrapping_mul(0x9E37_79B9_7F4A_7C15)
}

/// The shard of `half`, by bits its place and tag within the shard leave out.
fn shard_of(half: u32) -> usize {
    (spread(half) >> 40) as usize % SHARDS
}

/// The keys of a batch a [`KeyIndex`] claimed room for.
pub(super) struct Claims {
    /// By place in the batch: the key's slot, or, for one without, the claim
    /// [`Self::claimed`] reads.
    found: Vec<KeyIdx>,
    /// The places of the keys claimed, by shard, in order.
    first: Vec<Vec<u32>>,
}

/// What a batch found of one of its keys.
pub(super) enum Claimed {
    Slot(KeyIdx),
    /// Without a slot, and first in the batch.
    First,
    /// Without a slot, and the same key as the one at this earlier place.
    Same(usize),
}

impl Claims {
    pub(super) fn claimed(&self, at: usize) -> Claimed {
        let found = self.found[at];
        if found & PENDING == 0 {
            return Claimed::Slot(found);
        }
        match (found & !PENDING) as usize {
            first if first == at => Claimed::First,
            first => Claimed::Same(first),
        }
    }
}

impl KeyIndex {
    pub(super) fn capacity(&self) -> usize {
        self.shards.iter().map(HashTable::capacity).sum()
    }

    /// The slot filed under `half` that `is` accepts.
    pub(super) fn find(&self, half: u32, mut is: impl FnMut(KeyIdx) -> bool) -> Option<KeyIdx> {
        self.shards[shard_of(half)]
            .find(spread(half), |slot| is(*slot))
            .copied()
    }

    /// The slot filed under `half` that `is` accepts, or room for one.
    /// `half_of` answers what each filed slot is filed under.
    pub(super) fn entry(
        &mut self,
        half: u32,
        mut is: impl FnMut(KeyIdx) -> bool,
        half_of: impl Fn(KeyIdx) -> u32,
    ) -> Entry<'_, KeyIdx> {
        self.shards[shard_of(half)].entry(
            spread(half),
            |slot| is(*slot),
            |slot| spread(half_of(*slot)),
        )
    }

    pub(super) fn remove(&mut self, half: u32, slot: KeyIdx) {
        if let Ok(entry) =
            self.shards[shard_of(half)].find_entry(spread(half), |filed| *filed == slot)
        {
            entry.remove();
        }
    }

    /// Whether claiming a batch filed under `halves` may file every key of a
    /// shard again.
    pub(super) fn may_grow(&self, halves: &[u32]) -> bool {
        let mut added = [0; SHARDS];
        for half in halves {
            added[shard_of(*half)] += 1;
        }
        self.shards
            .iter()
            .zip(added)
            .any(|(shard, added)| shard.len() + added > shard.capacity())
    }

    /// Looks up a batch of keys filed under `halves`, a shard per thread, and
    /// files each without a slot as claimed, once, until [`Self::settle`]
    /// gives it one. `is` answers whether a slot holds the key at a place of
    /// the batch, `same` whether two places hold the same key, and `half_of`
    /// what each filed slot is filed under.
    pub(super) fn claim(
        &mut self,
        halves: &[u32],
        is: impl Fn(KeyIdx, usize) -> bool + Sync,
        same: impl Fn(usize, usize) -> bool + Sync,
        half_of: impl Fn(KeyIdx) -> u32 + Sync,
    ) -> Claims {
        let mut places = [const { Vec::new() }; SHARDS];
        for (at, half) in halves.iter().enumerate() {
            let at = KeyIdx::try_from(at)
                .ok()
                .filter(|at| at & PENDING == 0)
                .expect("a batch of fewer than 2^31 keys");
            places[shard_of(*half)].push(at);
        }
        let claimed = self
            .shards
            .par_iter_mut()
            .zip(places)
            .map(|(shard, places)| {
                let mut found = Vec::with_capacity(places.len());
                let mut first = Vec::new();
                for at in places {
                    let half = halves[at as usize];
                    let entry = shard.entry(
                        spread(half),
                        |slot| match slot & PENDING {
                            0 => is(*slot, at as usize),
                            _ => same((slot & !PENDING) as usize, at as usize),
                        },
                        |slot| {
                            spread(match slot & PENDING {
                                0 => half_of(*slot),
                                _ => halves[(slot & !PENDING) as usize],
                            })
                        },
                    );
                    let slot = match entry {
                        Entry::Occupied(entry) => *entry.get(),
                        Entry::Vacant(entry) => {
                            entry.insert(PENDING | at);
                            first.push(at);
                            PENDING | at
                        }
                    };
                    found.push((at, slot));
                }
                (found, first)
            })
            .collect::<Vec<_>>();
        let mut found = vec![0; halves.len()];
        let mut first = Vec::with_capacity(SHARDS);
        for (shard_found, shard_first) in claimed {
            for (at, slot) in shard_found {
                found[at as usize] = slot;
            }
            first.push(shard_first);
        }
        Claims { found, first }
    }

    /// Files each key `claims` claimed at its slot of `slots`, by place in
    /// the batch.
    pub(super) fn settle(&mut self, claims: Claims, halves: &[u32], slots: &[KeyIdx]) {
        self.shards
            .par_iter_mut()
            .zip(claims.first)
            .for_each(|(shard, first)| {
                for at in first {
                    *shard
                        .find_mut(spread(halves[at as usize]), |slot| *slot == PENDING | at)
                        .expect("claimed") = slots[at as usize];
                }
            });
    }
}
