//! What each part of a file's diagnostics read, so that a fact that moves
//! checks again only the parts that read it.
//!
//! The checkers that walk the file's nodes check it a stretch of text at a
//! time, the others in one go. A read is charged to the part being checked ([`charge_parts`]), and so
//! is everything a memoised value read when the part reuses it, whichever part
//! computed the value.

use rustc_hash::FxHashMap;

use super::{FLAG_CURRENT, FLAG_VIEW, Fingerprint, HashedKey, KeyIdx, RECORDER};

/// A set of the parts of one file's diagnostics: each checker that checks the
/// file in one go is one, and so is each stretch of text under each checker
/// that walks the file by stretches. Of those the set holds every combination
/// of a checker and a stretch it names.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Hash)]
pub struct Parts {
    checkers: u64,
    stretches: u64,
}

impl Parts {
    /// The most stretches of text a file is split into.
    pub const STRETCHES: u32 = u64::BITS;
    /// How many checkers that walk the file by stretches are told apart.
    const BY_STRETCH: u32 = 16;
    const BY_STRETCH_MASK: u64 = (1 << Self::BY_STRETCH) - 1;

    pub const NONE: Self = Self {
        checkers: 0,
        stretches: 0,
    };
    pub const ALL: Self = Self {
        checkers: u64::MAX,
        stretches: u64::MAX,
    };

    /// All of what the `index`th checker that walks the file by stretches
    /// checks.
    pub fn by_stretch(index: u32) -> Self {
        Self {
            checkers: 1 << (index % Self::BY_STRETCH),
            stretches: u64::MAX,
        }
    }

    /// What the `index`th checker that checks a file in one go checks.
    pub fn whole(index: u32) -> Self {
        let wholes = u64::BITS - Self::BY_STRETCH;
        Self {
            checkers: 1 << (Self::BY_STRETCH + index % wholes),
            stretches: 0,
        }
    }

    /// The `stretch`th stretch of text under each of these checkers.
    pub fn at(self, stretch: u32) -> Self {
        debug_assert!(stretch < Self::STRETCHES);
        Self {
            checkers: self.checkers,
            stretches: 1 << stretch,
        }
    }

    pub fn intersects(self, other: Self) -> bool {
        let checkers = self.checkers & other.checkers;
        checkers & !Self::BY_STRETCH_MASK != 0
            || (checkers != 0 && self.stretches & other.stretches != 0)
    }

    pub fn is_empty(self) -> bool {
        self.checkers == 0
    }

    /// The fewest parts these are without `other` that make a set, so none if
    /// `other` holds them all.
    pub fn without(self, other: Self) -> Self {
        let whole = self.checkers & !Self::BY_STRETCH_MASK & !other.checkers;
        let mut by_stretch = self.checkers & Self::BY_STRETCH_MASK;
        let mut stretches = self.stretches;
        if stretches & !other.stretches == 0 {
            by_stretch &= !other.checkers;
        } else if by_stretch & !other.checkers == 0 {
            stretches &= !other.stretches;
        }
        Self {
            checkers: whole | by_stretch,
            stretches: if by_stretch == 0 { 0 } else { stretches },
        }
    }
}

impl std::ops::BitOr for Parts {
    type Output = Self;

    fn bitor(self, other: Self) -> Self {
        Self {
            checkers: self.checkers | other.checkers,
            stretches: self.stretches | other.stretches,
        }
    }
}

impl std::ops::BitOrAssign for Parts {
    fn bitor_assign(&mut self, other: Self) {
        *self = *self | other;
    }
}

/// Sets of parts, each named by a number.
#[derive(Debug, Clone, Default)]
pub(super) struct PartSets {
    sets: Vec<Parts>,
    index: FxHashMap<Parts, u16>,
}

impl PartSets {
    /// The number naming `parts`, or a set holding them once every number
    /// names one.
    pub(super) fn name(&mut self, parts: Parts) -> u16 {
        const LAST: u16 = u16::MAX;
        if let Some(name) = self.index.get(&parts) {
            return *name;
        }
        if self.sets.len() > usize::from(LAST) {
            self.sets[usize::from(LAST)] |= parts;
            return LAST;
        }
        let name = self.sets.len() as u16;
        self.sets.push(parts);
        if name != LAST {
            self.index.insert(parts, name);
        }
        name
    }
}

/// The set of each of a list of reads, as a number naming it.
#[derive(Debug, Clone)]
enum SetNames {
    Bytes(Box<[u8]>),
    Shorts(Box<[u16]>),
}

impl Default for SetNames {
    fn default() -> Self {
        Self::Bytes(Box::default())
    }
}

impl SetNames {
    fn new(names: Vec<u16>, sets: usize) -> Self {
        if sets <= usize::from(u8::MAX) + 1 {
            Self::Bytes(names.into_iter().map(|name| name as u8).collect())
        } else {
            Self::Shorts(names.into_boxed_slice())
        }
    }

    fn len(&self) -> usize {
        match self {
            Self::Bytes(names) => names.len(),
            Self::Shorts(names) => names.len(),
        }
    }

    fn get(&self, at: usize) -> usize {
        match self {
            Self::Bytes(names) => usize::from(names[at]),
            Self::Shorts(names) => usize::from(names[at]),
        }
    }

    fn heap_bytes(&self) -> usize {
        match self {
            Self::Bytes(names) => size_of_val(&**names),
            Self::Shorts(names) => size_of_val(&**names),
        }
    }
}

/// The parts of one file's diagnostics that read each fact they read.
#[derive(Debug, Clone, Default)]
pub(crate) struct ReadParts {
    sets: Box<[Parts]>,
    /// The set of each read of the record, in its order.
    reads: SetNames,
    /// The low hash bits of each of the file's own facts read, sorted, and the
    /// set of each: the record leaves them out.
    own: Box<[u32]>,
    own_sets: SetNames,
}

impl ReadParts {
    pub(super) fn new(mut names: PartSets, reads: Vec<u16>, mut own: Vec<(u32, Parts)>) -> Self {
        own.sort_unstable_by_key(|(hash, _)| *hash);
        own.dedup_by(|next, kept| {
            let same = next.0 == kept.0;
            if same {
                kept.1 |= next.1;
            }
            same
        });
        let own_sets = own
            .iter()
            .map(|(_, parts)| names.name(*parts))
            .collect::<Vec<_>>();
        let sets = names.sets.into_boxed_slice();
        Self {
            reads: SetNames::new(reads, sets.len()),
            own: own.iter().map(|(hash, _)| *hash).collect(),
            own_sets: SetNames::new(own_sets, sets.len()),
            sets,
        }
    }

    pub(super) fn reads(&self) -> impl ExactSizeIterator<Item = Parts> + '_ {
        (0..self.reads.len()).map(|at| self.sets[self.reads.get(at)])
    }

    /// The parts that read `key`, a fact of the file itself.
    pub(super) fn of_own(&self, key: &HashedKey) -> Parts {
        self.own
            .binary_search(&own_hash(key.hash))
            .map_or(Parts::NONE, |at| self.sets[self.own_sets.get(at)])
    }

    pub(super) fn own(&self) -> impl Iterator<Item = (u32, Parts)> + '_ {
        self.own
            .iter()
            .enumerate()
            .map(|(at, hash)| (*hash, self.sets[self.own_sets.get(at)]))
    }

    /// These parts for a record whose reads were reordered: `reads` holds the
    /// slot each read has now, in the order of the old ones. A slot two reads
    /// now share has the parts of both.
    pub(super) fn reordered(&self, reads: impl Iterator<Item = KeyIdx>) -> Self {
        let mut reads = reads.zip(self.reads()).collect::<Vec<_>>();
        reads.sort_unstable_by_key(|(slot, _)| *slot);
        reads.dedup_by(|next, kept| {
            let same = next.0 == kept.0;
            if same {
                kept.1 |= next.1;
            }
            same
        });
        let mut names = PartSets::default();
        let reads = reads
            .into_iter()
            .map(|(_, parts)| names.name(parts))
            .collect();
        Self::new(names, reads, self.own().collect())
    }

    pub(super) fn heap_bytes(&self) -> usize {
        size_of_val(&*self.sets)
            + self.reads.heap_bytes()
            + size_of_val(&*self.own)
            + self.own_sets.heap_bytes()
    }
}

/// What names a fact of the file itself, whose key hashes to `hash`, in a
/// [`ReadParts`].
pub(super) fn own_hash(hash: u64) -> u32 {
    hash as u32
}

/// What the parts a check leaves alone read when they were last checked.
#[derive(Debug, Default)]
pub(crate) struct KeptReads {
    pub(super) slots: Vec<(KeyIdx, Fingerprint, Parts)>,
    pub(super) keys: Vec<(HashedKey, Fingerprint, Parts)>,
    pub(super) own: Vec<(u32, Parts)>,
}

impl KeptReads {
    pub(super) fn keep_own(&mut self, parts: Option<&ReadParts>, checked: Parts) {
        self.own.extend(
            parts
                .into_iter()
                .flat_map(ReadParts::own)
                .map(|(hash, parts)| (hash, parts.without(checked)))
                .filter(|(_, parts)| !parts.is_empty()),
        );
    }
}

/// Marks a log entry naming a key the viewed graph has no slot for.
const ABSENT_KEY: u32 = 1 << 30;
/// Marks a log entry naming a memoised value.
const VALUE: u32 = 1 << 31;

const RECENT_BITS: u32 = 9;

/// Whether `read`, from [`PartLog::log_key`], names a key the viewed graph has
/// no slot for.
pub(super) fn is_absent(read: KeyIdx) -> bool {
    read & ABSENT_KEY != 0
}

/// What an entry of a [`PartLog`] names.
pub(super) enum Read {
    Slot(KeyIdx),
    Absent(HashedKey),
}

/// The reads of an evaluation that views a reader graph, in order: slots of
/// the graph, keys it has no slot for, and the memoised values reused.
#[derive(Debug)]
pub(super) struct PartLog {
    entries: Vec<u32>,
    /// Where in `entries` each memoised value's own reads are, in the order
    /// the values were finished.
    values: Vec<(u32, u32)>,
    /// Where in `entries` the reads of each stretch begin, and the parts they
    /// are charged to.
    stretches: Vec<(u32, Parts)>,
    /// The last entry logged of each hash, and where, to skip one the open
    /// frame already holds.
    recent: Box<[(u32, u32); 1 << RECENT_BITS]>,
    /// The keys the graph has no slot for, by the number their entries hold.
    absent: FxHashMap<HashedKey, u32>,
}

impl Default for PartLog {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            values: Vec::new(),
            stretches: vec![(0, Parts::ALL)],
            recent: Box::new([(u32::MAX, 0); 1 << RECENT_BITS]),
            absent: FxHashMap::default(),
        }
    }
}

impl PartLog {
    pub(super) fn len(&self) -> u32 {
        u32::try_from(self.entries.len()).expect("fewer than 2^32 reads")
    }

    /// Logs `entry` for the innermost frame, whose reads begin at
    /// `frame_start`.
    #[inline]
    pub(super) fn log(&mut self, entry: u32, frame_start: u32) {
        let at = self.entries.len() as u32;
        let since = self
            .stretches
            .last()
            .map_or(frame_start, |(start, _)| frame_start.max(*start));
        let recent =
            &mut self.recent[entry.wrapping_mul(0x9E37_79B1) as usize >> (u32::BITS - RECENT_BITS)];
        if recent.0 == entry && recent.1 >= since {
            return;
        }
        *recent = (entry, at);
        self.entries.push(entry);
    }

    /// Logs a read of `key`, which has `slot` in the viewed graph, if any, and
    /// returns what logs it again.
    pub(super) fn log_key(
        &mut self,
        slot: Option<KeyIdx>,
        key: HashedKey,
        frame_start: u32,
    ) -> KeyIdx {
        let entry = slot.unwrap_or_else(|| {
            let next = self.absent.len() as u32;
            ABSENT_KEY | *self.absent.entry(key).or_insert(next)
        });
        self.log(entry, frame_start);
        entry
    }

    pub(super) fn log_value(&mut self, value: u32, frame_start: u32) {
        self.log(VALUE | value, frame_start);
    }

    /// Notes a memoised value computed from the reads logged from `start` on.
    pub(super) fn finish_value(&mut self, start: u32) -> u32 {
        let value = u32::try_from(self.values.len()).expect("fewer than 2^31 values");
        debug_assert!(value < VALUE);
        self.values.push((start, self.len()));
        value
    }

    pub(super) fn charge(&mut self, parts: Parts) {
        let at = self.len();
        match self.stretches.last_mut() {
            Some((start, charged)) if *start == at => *charged = parts,
            _ => self.stretches.push((at, parts)),
        }
    }

    /// The parts that read each slot and each absent key.
    fn readers(&self) -> FxHashMap<u32, Parts> {
        let mut readers = FxHashMap::<u32, Parts>::default();
        let mut of_value = vec![Parts::NONE; self.values.len()];
        let mut next_value = self.values.len();
        // The values the entry at hand was read for, innermost last, each with
        // the parts its readers and those around it add up to.
        let mut around = Vec::<(u32, Parts)>::new();
        let mut end = self.entries.len();
        for (start, parts) in self.stretches.iter().rev() {
            for at in (*start as usize..end).rev() {
                while let Some((start, end)) = next_value.checked_sub(1).map(|it| self.values[it])
                    && end as usize > at
                {
                    next_value -= 1;
                    if start < end {
                        let outer = around.last().map_or(Parts::NONE, |(_, parts)| *parts);
                        around.push((start, of_value[next_value] | outer));
                    }
                }
                let parts = *parts | around.last().map_or(Parts::NONE, |(_, parts)| *parts);
                let entry = self.entries[at];
                if entry & VALUE != 0 {
                    of_value[(entry & !VALUE) as usize] |= parts;
                } else {
                    *readers.entry(entry).or_default() |= parts;
                }
                while around
                    .last()
                    .is_some_and(|(start, _)| *start as usize >= at)
                {
                    around.pop();
                }
            }
            end = *start as usize;
        }
        readers
    }

    /// Every key read, with the parts that read it.
    pub(super) fn into_readers(self) -> impl Iterator<Item = (Read, Parts)> {
        let mut readers = self.readers();
        let absent = self
            .absent
            .into_iter()
            .map(|(key, index)| {
                let parts = readers.remove(&(ABSENT_KEY | index)).unwrap_or_default();
                (Read::Absent(key), parts)
            })
            .collect::<Vec<_>>();
        readers
            .into_iter()
            .map(|(slot, parts)| (Read::Slot(slot), parts))
            .chain(absent)
    }
}

/// Charges the reads that follow on this thread to `parts`, while an
/// evaluation views a reader graph.
pub fn charge_parts(parts: Parts) {
    RECORDER.with(|r| {
        let flags = r.flags.get();
        if (flags & (FLAG_CURRENT | FLAG_VIEW)) != (FLAG_CURRENT | FLAG_VIEW) {
            return;
        }
        if let Some(evaluation) = r.current.borrow_mut().as_mut()
            && let Some(viewed) = &mut evaluation.viewed
        {
            debug_assert!(evaluation.frames.is_empty(), "a part begins inside a frame");
            viewed.charge(parts);
        }
    });
}
