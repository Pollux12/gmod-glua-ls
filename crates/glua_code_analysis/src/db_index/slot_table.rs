//! A hash table of 32-bit slots that keeps what a lookup reads in one cache
//! line.

/// Slots a bucket holds.
const WIDTH: usize = 12;

/// One cache line of the table.
#[derive(Debug, Clone, Copy)]
#[repr(C, align(64))]
struct Bucket {
    slots: [u32; WIDTH],
    /// A byte of each slot's hash, 0 where there is no slot, then, as a `u32`,
    /// how many slots that would be here are in a later bucket, this one
    /// having been full.
    tags: [u8; 16],
}

const _: () = assert!(size_of::<Bucket>() == 64);

impl Bucket {
    const EMPTY: Self = Self {
        slots: [0; WIDTH],
        tags: [0; 16],
    };

    /// The places tagged `tag`, in order.
    #[inline]
    fn tagged(&self, tag: u8) -> impl Iterator<Item = usize> + use<> {
        let mut same = self.tags.iter().enumerate().fold(0u16, |same, (at, held)| {
            same | u16::from(*held == tag) << at
        });
        std::iter::from_fn(move || {
            let place = same.trailing_zeros() as usize;
            same &= same.wrapping_sub(1);
            (place < WIDTH).then_some(place)
        })
    }

    #[inline]
    fn spilled(&self) -> u32 {
        let [.., a, b, c, d] = self.tags;
        u32::from_le_bytes([a, b, c, d])
    }

    fn set_spilled(&mut self, spilled: u32) {
        self.tags[WIDTH..].copy_from_slice(&spilled.to_le_bytes());
    }

    fn slots(&self) -> impl Iterator<Item = u32> {
        self.slots
            .iter()
            .zip(&self.tags)
            .filter(|(_, tag)| **tag != 0)
            .map(|(slot, _)| *slot)
    }
}

/// The bits of `hash` that choose a slot's first bucket, and its tag.
#[inline]
fn split(hash: u64) -> (usize, u8) {
    let mixed = hash.wrapping_mul(0xD6E8_FEB8_6659_FD93);
    ((mixed >> 32) as usize, ((mixed >> 24) as u8).max(1))
}

/// Finds the slots of entries kept elsewhere by their keys' hashes.
#[derive(Debug, Clone, Default)]
pub(crate) struct SlotTable {
    /// None, or a power of two of them.
    buckets: Box<[Bucket]>,
    len: usize,
}

impl SlotTable {
    pub(crate) fn with_capacity(capacity: usize) -> Self {
        Self {
            buckets: vec![Bucket::EMPTY; buckets_for(capacity)].into_boxed_slice(),
            len: 0,
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// How many more slots fit without filing every slot again.
    pub(crate) fn room(&self) -> usize {
        capacity_of(self.buckets.len()) - self.len
    }

    pub(crate) fn heap_bytes(&self) -> usize {
        size_of_val(&*self.buckets)
    }

    /// The bucket and place of the slot filed under `hash` that `is` accepts.
    #[inline]
    fn position(&self, hash: u64, mut is: impl FnMut(u32) -> bool) -> Option<(usize, usize)> {
        let (home, tag) = split(hash);
        for step in 0..self.buckets.len() {
            let at = (home + step) & (self.buckets.len() - 1);
            let bucket = &self.buckets[at];
            for place in bucket.tagged(tag) {
                if is(bucket.slots[place]) {
                    return Some((at, place));
                }
            }
            if bucket.spilled() == 0 {
                break;
            }
        }
        None
    }

    /// The slot filed under `hash` that `is` accepts.
    #[inline]
    pub(crate) fn find(&self, hash: u64, is: impl FnMut(u32) -> bool) -> Option<u32> {
        self.position(hash, is)
            .map(|(at, place)| self.buckets[at].slots[place])
    }

    /// Files `slot`, which the table does not hold, under `hash`. `hash_of`
    /// answers what each filed slot is filed under.
    pub(crate) fn insert(&mut self, hash: u64, slot: u32, hash_of: impl Fn(u32) -> u64) {
        self.reserve(1, hash_of);
        self.file(hash, slot);
    }

    /// Files `slot` under `hash`, there being room.
    fn file(&mut self, hash: u64, slot: u32) {
        let (home, tag) = split(hash);
        let mask = self.buckets.len() - 1;
        let mut at = home & mask;
        loop {
            let bucket = &mut self.buckets[at];
            if let Some(place) = bucket.tagged(0).next() {
                bucket.slots[place] = slot;
                bucket.tags[place] = tag;
                break;
            }
            bucket.set_spilled(bucket.spilled() + 1);
            at = (at + 1) & mask;
        }
        self.len += 1;
    }

    /// Removes `slot`, filed under `hash`, if the table holds it.
    pub(crate) fn remove(&mut self, hash: u64, slot: u32) {
        let Some((found, place)) = self.position(hash, |filed| filed == slot) else {
            return;
        };
        self.buckets[found].tags[place] = 0;
        let mask = self.buckets.len() - 1;
        let mut at = split(hash).0 & mask;
        while at != found {
            let passed = &mut self.buckets[at];
            passed.set_spilled(passed.spilled() - 1);
            at = (at + 1) & mask;
        }
        self.len -= 1;
    }

    /// Has the place of `slot`, filed under `hash`, hold `new`.
    pub(crate) fn replace(&mut self, hash: u64, slot: u32, new: u32) {
        let (at, place) = self
            .position(hash, |filed| filed == slot)
            .expect("the slot is filed");
        self.buckets[at].slots[place] = new;
    }

    pub(crate) fn reserve(&mut self, additional: usize, hash_of: impl Fn(u32) -> u64) {
        if additional > self.room() {
            self.refile(self.len + additional, hash_of);
        }
    }

    pub(crate) fn shrink_to_fit(&mut self, hash_of: impl Fn(u32) -> u64) {
        if buckets_for(self.len) < self.buckets.len() {
            self.refile(self.len, hash_of);
        }
    }

    /// Files every slot again in a table with room for `capacity`.
    fn refile(&mut self, capacity: usize, hash_of: impl Fn(u32) -> u64) {
        let mut table = Self::with_capacity(capacity);
        for slot in self.buckets.iter().flat_map(Bucket::slots) {
            table.file(hash_of(slot), slot);
        }
        *self = table;
    }
}

/// The slots `buckets` buckets take: seven eighths of their places, so that
/// few lookups read a second one.
fn capacity_of(buckets: usize) -> usize {
    buckets * WIDTH * 7 / 8
}

/// The buckets that take `capacity` slots.
fn buckets_for(capacity: usize) -> usize {
    match capacity {
        0 => 0,
        _ => (capacity * 8).div_ceil(WIDTH * 7).next_power_of_two(),
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use super::*;

    /// Files slots under few hashes, so that buckets fill and spill, and
    /// checks each lookup against a plain map from slot to hash.
    #[test]
    fn a_table_finds_every_slot_it_holds_and_no_other() {
        let hash_of = |slot: u32| u64::from(slot % 7);
        let mut table = SlotTable::default();
        let mut plain = BTreeMap::<u32, u64>::new();
        let mut state = 7u32;
        for step in 0..40_000u32 {
            state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
            let slot = (state >> 8) % (1 + step % 4_000 / 8);
            let hash = hash_of(slot);
            match (state >> 29, plain.contains_key(&slot)) {
                (0..4, false) => {
                    table.insert(hash, slot, hash_of);
                    plain.insert(slot, hash);
                }
                (4..7, _) => {
                    table.remove(hash, slot);
                    plain.remove(&slot);
                }
                (7, _) if step % 64 == 0 => table.shrink_to_fit(hash_of),
                _ => {}
            }
            assert_eq!(table.len, plain.len());
            assert_eq!(
                table.find(hash, |filed| filed == slot),
                plain.contains_key(&slot).then_some(slot)
            );
        }
        for slot in std::mem::take(&mut plain).into_keys() {
            assert_eq!(table.find(hash_of(slot), |filed| filed == slot), Some(slot));
            table.remove(hash_of(slot), slot);
        }
        assert!(table.is_empty());
        assert!(table.buckets.iter().all(|bucket| bucket.spilled() == 0));
    }
}
