use std::cell::RefCell;
use std::ops::ControlFlow;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

use itertools::{Either, Itertools};
use rustc_hash::{FxHashMap, FxHashSet};

use super::key_index::{Claimed, KeyIndex};
use super::paged::{FingerprintPages, PAGE, Paged, SparsePaged};
use super::parts::{KeptReads, Parts, ReadParts};
use super::{DerivationId, DerivationKind, EditMaps, FactKey, Fingerprint, HashedKey};
use crate::FileId;
use crate::db_index::slot_table::SlotTable;

/// The slots of a set of keys.
pub(crate) struct KeySlots {
    /// One bit per slot.
    bits: Vec<u64>,
    /// The slot of the base of each derived key among them.
    bases: FxHashMap<KeyIdx, KeyIdx>,
}

/// Asks a search of the reader graph to end early.
pub struct Stop<'a> {
    flag: Option<&'a AtomicBool>,
    seen: AtomicBool,
}

impl<'a> Stop<'a> {
    pub fn never() -> Self {
        Self::on(None)
    }

    /// Requested from when `flag` is found set.
    pub fn on(flag: Option<&'a AtomicBool>) -> Self {
        Self {
            flag,
            seen: AtomicBool::new(false),
        }
    }

    /// Whether the search is to end: once so, always.
    pub fn requested(&self) -> bool {
        let Some(flag) = self.flag else {
            return false;
        };
        if flag.load(Ordering::Relaxed) {
            self.seen.store(true, Ordering::Relaxed);
        }
        self.seen.load(Ordering::Relaxed)
    }
}

/// A fact key's slot in a [`KeyTable`].
pub type KeyIdx = u32;
/// A derivation's slot in [`ReaderGraph::derivations`].
type DerivIdx = u32;

const MAX_SCRATCH_BYTES: usize = 64 * 1024;
const MAX_SCRATCH_DERIVS: usize = 16 * 1024;

thread_local! {
    static ENCODE_BUF: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
    static READER_SCRATCH: RefCell<Vec<DerivIdx>> = const { RefCell::new(Vec::new()) };
}

fn with_encode_buf<R>(f: impl FnOnce(&mut Vec<u8>) -> R) -> R {
    ENCODE_BUF.with(|buf| {
        let mut bytes = buf.borrow_mut();
        bytes.clear();
        let out = f(&mut bytes);
        if bytes.capacity() > MAX_SCRATCH_BYTES {
            *bytes = Vec::new();
        }
        out
    })
}

fn with_reader_scratch<R>(f: impl FnOnce(&mut Vec<DerivIdx>) -> R) -> R {
    READER_SCRATCH.with(|buf| {
        let mut scratch = buf.borrow_mut();
        scratch.clear();
        let out = f(&mut scratch);
        if scratch.capacity() > MAX_SCRATCH_DERIVS {
            *scratch = Vec::new();
        }
        out
    })
}

#[inline]
fn encode_varint(mut v: u32, out: &mut Vec<u8>) {
    while v >= 0x80 {
        out.push((v as u8) | 0x80);
        v >>= 7;
    }
    out.push(v as u8);
}

#[inline]
fn encode_varint_buf(mut v: u32, buf: &mut [u8; 5]) -> usize {
    let mut n = 0;
    while v >= 0x80 {
        buf[n] = (v as u8) | 0x80;
        v >>= 7;
        n += 1;
    }
    buf[n] = v as u8;
    n + 1
}

#[inline]
fn decode_varint(input: &mut &[u8]) -> u32 {
    let bytes = *input;
    let b0 = bytes[0];
    if b0 < 0x80 {
        *input = &bytes[1..];
        return u32::from(b0);
    }
    let mut delta = u32::from(b0 & 0x7f);
    let mut shift = 7u32;
    let mut i = 1usize;
    loop {
        let b = bytes[i];
        i += 1;
        delta |= u32::from(b & 0x7f) << shift;
        if b < 0x80 {
            break;
        }
        shift += 7;
    }
    *input = &bytes[i..];
    delta
}

fn encode_sorted(vals: impl Iterator<Item = u32>, out: &mut Vec<u8>) -> u32 {
    let mut prev = 0u32;
    let mut count = 0u32;
    for v in vals {
        debug_assert!(count == 0 || v >= prev, "delta-varint input must be sorted");
        encode_varint(v - prev, out);
        prev = v;
        count += 1;
    }
    count
}

#[derive(Debug, Clone)]
struct DeltaVarintIter<'a> {
    bytes: &'a [u8],
    prev: u32,
    remaining: u32,
}

impl<'a> DeltaVarintIter<'a> {
    fn new(bytes: &'a [u8], count: u32) -> Self {
        Self {
            bytes,
            prev: 0,
            remaining: count,
        }
    }

    fn known_len(&self) -> Option<usize> {
        (self.remaining != u32::MAX).then_some(self.remaining as usize)
    }

    fn contains(self, target: u32) -> bool {
        for v in self {
            if v >= target {
                return v == target;
            }
        }
        false
    }
}

impl Iterator for DeltaVarintIter<'_> {
    type Item = u32;

    #[inline]
    fn next(&mut self) -> Option<u32> {
        if self.bytes.is_empty() {
            return None;
        }
        self.prev = self.prev.wrapping_add(decode_varint(&mut self.bytes));
        if self.remaining != u32::MAX && self.remaining > 0 {
            self.remaining -= 1;
        }
        Some(self.prev)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        if self.remaining != u32::MAX {
            let n = self.remaining as usize;
            (n, Some(n))
        } else {
            (0, Some(self.bytes.len()))
        }
    }
}

/// What one derivation's last evaluation read and wrote, as sorted key slots
/// stored delta-varint encoded in one compact byte buffer. Up to 14 bytes live
/// inline with zero heap allocation; larger records spill to an exact-sized
/// heap allocation. Both variants share one 16-byte layout with niche space for
/// `Option<Record>`.
/// The fingerprint a read saw is the reader group the derivation sits in on
/// the key ([`Readers`]).
enum Record {
    Inline {
        len: u8,
        bytes: [u8; 14],
    },
    Heap {
        len: u32,
        ptr: std::ptr::NonNull<u8>,
    },
}

// SAFETY: `Record::Heap` exclusively owns its allocation with no interior
// mutability, identical to `Box<[u8]>`.
unsafe impl Send for Record {}
unsafe impl Sync for Record {}

impl Default for Record {
    fn default() -> Self {
        Self::Inline {
            len: 0,
            bytes: [0; 14],
        }
    }
}

impl Clone for Record {
    fn clone(&self) -> Self {
        Self::from_bytes(self.as_bytes())
    }
}

impl Drop for Record {
    fn drop(&mut self) {
        if let Self::Heap { len, ptr } = *self {
            let layout =
                std::alloc::Layout::array::<u8>(len as usize).expect("valid record layout");
            // SAFETY: `ptr` was allocated in `Record::from_bytes` with `layout`.
            unsafe { std::alloc::dealloc(ptr.as_ptr(), layout) };
        }
    }
}

impl std::fmt::Debug for Record {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_list().entries(self.as_bytes()).finish()
    }
}

const _: () = assert!(std::mem::size_of::<Record>() == 16);
const _: () = assert!(std::mem::size_of::<Option<Record>>() == 16);

impl Record {
    fn from_bytes(bytes: &[u8]) -> Self {
        if bytes.len() <= 14 {
            let mut inline = [0u8; 14];
            inline[..bytes.len()].copy_from_slice(bytes);
            Self::Inline {
                len: bytes.len() as u8,
                bytes: inline,
            }
        } else {
            let len = u32::try_from(bytes.len()).expect("record fits in u32");
            let layout =
                std::alloc::Layout::array::<u8>(len as usize).expect("valid record layout");
            // SAFETY: `len > 14 > 0`, so layout size is non-zero.
            let raw = unsafe { std::alloc::alloc(layout) };
            let Some(ptr) = std::ptr::NonNull::new(raw) else {
                std::alloc::handle_alloc_error(layout);
            };
            // SAFETY: `ptr` is valid for `bytes.len()` bytes and does not overlap `bytes`.
            unsafe {
                std::ptr::copy_nonoverlapping(bytes.as_ptr(), ptr.as_ptr(), bytes.len());
            }
            Self::Heap { len, ptr }
        }
    }

    #[inline]
    fn as_bytes(&self) -> &[u8] {
        match self {
            Self::Inline { len, bytes } => &bytes[..*len as usize],
            Self::Heap { len, ptr } => {
                // SAFETY: `ptr` points to `len` initialized bytes owned by `self`.
                unsafe { std::slice::from_raw_parts(ptr.as_ptr(), *len as usize) }
            }
        }
    }

    fn new(reads: impl ExactSizeIterator<Item = KeyIdx>, outputs: &[KeyIdx]) -> Self {
        Self::encode(reads, outputs, &[])
    }

    fn encode(
        reads: impl ExactSizeIterator<Item = KeyIdx>,
        outputs: &[KeyIdx],
        encoded_outputs: &[u8],
    ) -> Self {
        if reads.len() == 0 && outputs.is_empty() && encoded_outputs.is_empty() {
            return Self::default();
        }
        with_encode_buf(|bytes| {
            bytes.extend_from_slice(&[0, 0]);
            let read_count = encode_sorted(reads, bytes);
            let reads_end = bytes.len();
            bytes.extend_from_slice(encoded_outputs);
            encode_sorted(outputs.iter().copied(), bytes);

            let reads_bytes =
                u32::try_from(reads_end - 2).expect("fewer than 2^32 record read bytes");
            let (mut length, mut count) = ([0; 5], [0; 5]);
            let length_len = encode_varint_buf(reads_bytes, &mut length);
            let count_len = encode_varint_buf(read_count, &mut count);
            let header_len = length_len + count_len;
            if header_len > 2 {
                let len = bytes.len();
                bytes.resize(len + header_len - 2, 0);
                bytes.copy_within(2..len, header_len);
            }
            bytes[..length_len].copy_from_slice(&length[..length_len]);
            bytes[length_len..header_len].copy_from_slice(&count[..count_len]);
            Self::from_bytes(bytes.as_slice())
        })
    }

    fn parts(&self) -> (u32, &[u8], &[u8]) {
        let mut bytes = self.as_bytes();
        if bytes.is_empty() {
            return (0, &[], &[]);
        }
        let reads_bytes = decode_varint(&mut bytes);
        let read_count = decode_varint(&mut bytes);
        let (reads, outputs) = bytes.split_at(reads_bytes as usize);
        (read_count, reads, outputs)
    }

    fn reads(&self) -> DeltaVarintIter<'_> {
        let (count, reads, _) = self.parts();
        DeltaVarintIter::new(reads, count)
    }

    fn reads_len(&self) -> usize {
        self.parts().0 as usize
    }

    fn outputs(&self) -> DeltaVarintIter<'_> {
        DeltaVarintIter::new(self.parts().2, u32::MAX)
    }

    fn heap_bytes(&self) -> usize {
        match self {
            Self::Inline { .. } => 0,
            Self::Heap { len, .. } => *len as usize,
        }
    }

    #[cfg(test)]
    fn bytes_ptr(&self) -> *const u8 {
        self.as_bytes().as_ptr()
    }

    fn with_reads(&self, reads: &[KeyIdx]) -> Self {
        Self::encode(reads.iter().copied(), &[], self.parts().2)
    }

    fn with_outputs(&self, outputs: &[KeyIdx]) -> Self {
        let (_, reads, old_outputs) = self.parts();
        if reads.is_empty() {
            return Self::new(std::iter::empty(), outputs);
        }
        let raw = self.as_bytes();
        let retained = raw.len() - old_outputs.len();
        with_encode_buf(|bytes| {
            bytes.extend_from_slice(&raw[..retained]);
            encode_sorted(outputs.iter().copied(), bytes);
            Self::from_bytes(bytes.as_slice())
        })
    }
}

/// The files whose positions `key` names, or whose slot `key` owns:
/// edits of those files rename its positions or need its live read keys
/// snapshotted before removal.
pub(super) fn positional_files(key: &FactKey) -> impl Iterator<Item = FileId> {
    let pos = key.positional_file();
    let owned = key.owning_file().filter(|file_id| Some(*file_id) != pos);
    let referenced = key
        .expr_key_type()
        .map(crate::db_index::r#type::type_referenced_files)
        .unwrap_or_default();
    pos.into_iter().chain(owned).chain(referenced)
}

/// The live slots of `keys` by each file whose positions their key names,
/// sorted and deduplicated per file.
fn build_positional(keys: &Paged<KeySlot>) -> FxHashMap<FileId, Vec<KeyIdx>> {
    use rayon::prelude::*;
    let shards: Vec<FxHashMap<FileId, Vec<KeyIdx>>> = keys
        .pages()
        .par_iter()
        .enumerate()
        .fold(
            FxHashMap::<FileId, Vec<KeyIdx>>::default,
            |mut acc, (page, slots)| {
                let base = page * PAGE;
                for (offset, entry) in slots.iter().enumerate() {
                    let Some(key) = entry.key.as_ref() else {
                        continue;
                    };
                    let slot = KeyIdx::try_from(base + offset).expect("fewer than 2^32 fact keys");
                    for file_id in positional_files(key) {
                        let list = acc.entry(file_id).or_default();
                        if list.last().copied() != Some(slot) {
                            list.push(slot);
                        }
                    }
                }
                acc
            },
        )
        .collect();
    let mut merged: FxHashMap<FileId, Vec<KeyIdx>> = FxHashMap::default();
    for shard in shards {
        for (file_id, mut slots) in shard {
            match merged.entry(file_id) {
                std::collections::hash_map::Entry::Vacant(entry) => {
                    entry.insert(slots);
                }
                std::collections::hash_map::Entry::Occupied(mut entry) => {
                    entry.get_mut().append(&mut slots);
                }
            }
        }
    }
    let mut entries: Vec<(FileId, Vec<KeyIdx>)> = merged.into_iter().collect();
    crate::par::for_each_mut(&mut entries, |(_, slots)| {
        slots.sort_unstable();
        slots.dedup();
        slots.shrink_to_fit();
    });
    entries.into_iter().collect()
}

/// Inline storage for up to 3 `u32` slot indices without a heap allocation
/// (16 bytes total), spilling to a boxed `Vec<u32>` only for 4+ slots.
#[derive(Debug, Clone, Default)]
enum SmallSlots {
    #[default]
    Empty,
    One([u32; 1]),
    Two([u32; 2]),
    Three([u32; 3]),
    Many(Box<Vec<u32>>),
}

const _: () = assert!(std::mem::size_of::<SmallSlots>() == 16);

impl SmallSlots {
    #[inline]
    fn as_slice(&self) -> &[u32] {
        match self {
            Self::Empty => &[],
            Self::One(s) => s,
            Self::Two(s) => s,
            Self::Three(s) => s,
            Self::Many(v) => v.as_slice(),
        }
    }

    #[inline]
    fn len(&self) -> usize {
        self.as_slice().len()
    }

    #[inline]
    fn is_empty(&self) -> bool {
        matches!(self, Self::Empty)
    }

    fn push(&mut self, value: u32) {
        *self = match std::mem::take(self) {
            Self::Empty => Self::One([value]),
            Self::One([a]) => Self::Two([a, value]),
            Self::Two([a, b]) => Self::Three([a, b, value]),
            Self::Three([a, b, c]) => Self::Many(Box::new(vec![a, b, c, value])),
            Self::Many(mut v) => {
                v.push(value);
                Self::Many(v)
            }
        };
    }

    fn pop(&mut self) -> Option<u32> {
        let (next, popped) = match std::mem::take(self) {
            Self::Empty => (Self::Empty, None),
            Self::One([a]) => (Self::Empty, Some(a)),
            Self::Two([a, b]) => (Self::One([a]), Some(b)),
            Self::Three([a, b, c]) => (Self::Two([a, b]), Some(c)),
            Self::Many(mut v) => {
                let popped = v.pop();
                let next = match v.as_slice() {
                    [] => Self::Empty,
                    [a] => Self::One([*a]),
                    [a, b] => Self::Two([*a, *b]),
                    [a, b, c] => Self::Three([*a, *b, *c]),
                    _ => Self::Many(v),
                };
                (next, popped)
            }
        };
        *self = next;
        popped
    }

    fn retain(&mut self, mut keep: impl FnMut(u32) -> bool) {
        match self {
            Self::Empty => {}
            Self::One([a]) => {
                if !keep(*a) {
                    *self = Self::Empty;
                }
            }
            Self::Two([a, b]) => match (keep(*a), keep(*b)) {
                (true, true) => {}
                (true, false) => *self = Self::One([*a]),
                (false, true) => *self = Self::One([*b]),
                (false, false) => *self = Self::Empty,
            },
            Self::Three([a, b, c]) => {
                let mut kept = [0u32; 3];
                let mut n = 0usize;
                for v in [*a, *b, *c] {
                    if keep(v) {
                        kept[n] = v;
                        n += 1;
                    }
                }
                *self = match n {
                    0 => Self::Empty,
                    1 => Self::One([kept[0]]),
                    2 => Self::Two([kept[0], kept[1]]),
                    _ => Self::Three(kept),
                };
            }
            Self::Many(v) => {
                v.retain(|&x| keep(x));
                match v.as_slice() {
                    [] => *self = Self::Empty,
                    [a] => *self = Self::One([*a]),
                    [a, b] => *self = Self::Two([*a, *b]),
                    [a, b, c] => *self = Self::Three([*a, *b, *c]),
                    _ => {}
                }
            }
        }
    }

    fn remove_value(&mut self, value: u32) {
        match self {
            Self::Empty => {}
            Self::One([a]) => {
                if *a == value {
                    *self = Self::Empty;
                }
            }
            Self::Two([a, b]) => {
                if *a == value {
                    *self = Self::One([*b]);
                } else if *b == value {
                    *self = Self::One([*a]);
                }
            }
            Self::Three([a, b, c]) => {
                if *a == value {
                    *self = Self::Two([*c, *b]);
                } else if *b == value {
                    *self = Self::Two([*a, *c]);
                } else if *c == value {
                    *self = Self::Two([*a, *b]);
                }
            }
            Self::Many(v) => {
                if let Some(at) = v.iter().position(|&x| x == value) {
                    v.swap_remove(at);
                    match v.as_slice() {
                        [a, b, c] => *self = Self::Three([*a, *b, *c]),
                        [a, b] => *self = Self::Two([*a, *b]),
                        [a] => *self = Self::One([*a]),
                        [] => *self = Self::Empty,
                        _ => {}
                    }
                }
            }
        }
    }

    fn heap_bytes(&self) -> usize {
        match self {
            Self::Many(v) => {
                std::mem::size_of::<Vec<u32>>() + v.capacity() * std::mem::size_of::<u32>()
            }
            _ => 0,
        }
    }
}

/// Ephemeral per-slot stamps kept only while a reanalysis is active and freed
/// once it finishes. Each is stored as its distance from `base`: zero stays
/// zero, `u64::MAX` is `u32::MAX`, and a stamp at or before `base` is held as
/// the one after it.
#[derive(Debug, Clone, Default)]
struct StampPages {
    /// The stamp each key was last logged under; see [`KeyTable::log`]. Every
    /// new key is written but few are logged here, so the two page apart.
    logged: SparsePaged<u32>,
    /// The stamp current when each key was last written.
    written: SparsePaged<u32>,
    base: u64,
}

/// How far before the stamp that sets it `base` lies: every evaluation still
/// open began more recently than this.
const STAMP_HISTORY: u64 = 1 << 31;

impl StampPages {
    fn is_empty(&self) -> bool {
        self.logged.is_empty() && self.written.is_empty()
    }

    fn clear_and_free(&mut self) {
        self.logged.clear_and_free();
        self.written.clear_and_free();
    }

    fn heap_bytes(&self) -> usize {
        self.logged.heap_bytes() + self.written.heap_bytes()
    }

    #[inline]
    fn short(&mut self, stamp: u64) -> u32 {
        if stamp == 0 {
            return 0;
        }
        if stamp == u64::MAX {
            return u32::MAX;
        }
        if self.is_empty() {
            self.base = stamp.saturating_sub(STAMP_HISTORY);
        } else if stamp.saturating_sub(self.base) >= u64::from(u32::MAX) {
            self.rebase(stamp.saturating_sub(STAMP_HISTORY));
        }
        stamp.saturating_sub(self.base).max(1) as u32
    }

    #[inline]
    fn full(&self, short: u32) -> u64 {
        match short {
            0 => 0,
            u32::MAX => u64::MAX,
            short => self.base + u64::from(short),
        }
    }

    #[cold]
    fn rebase(&mut self, base: u64) {
        let moved = base - self.base;
        let shift = |short: &mut u32| {
            if !matches!(*short, 0 | u32::MAX) {
                *short = u64::from(*short).saturating_sub(moved).max(1) as u32;
            }
        };
        self.logged.iter_mut().for_each(shift);
        self.written.iter_mut().for_each(shift);
        self.base = base;
    }

    #[inline]
    fn logged(&self, slot: KeyIdx) -> u64 {
        self.logged
            .get(slot as usize)
            .map_or(0, |stamp| self.full(*stamp))
    }

    #[inline]
    fn written(&self, slot: KeyIdx) -> u64 {
        self.written
            .get(slot as usize)
            .map_or(0, |stamp| self.full(*stamp))
    }

    #[inline]
    fn set_logged(&mut self, slot: KeyIdx, stamp: u64) {
        let stamp = self.short(stamp);
        *self.logged.slot_mut(slot as usize) = stamp;
    }

    #[inline]
    fn set_written(&mut self, slot: KeyIdx, stamp: u64) {
        let stamp = self.short(stamp);
        *self.written.slot_mut(slot as usize) = stamp;
    }

    /// Starts `slot` as never logged and written at `written`.
    #[inline]
    fn restart(&mut self, slot: KeyIdx, written: u64) {
        self.forget_logged(slot);
        if written != 0 {
            self.set_written(slot, written);
        } else if let Some(stamp) = self.written.get_mut(slot as usize) {
            *stamp = 0;
        }
    }

    /// Marks `slot` logged at `frame`, answering the stamp it was logged at
    /// before, `None` if that is no earlier.
    #[inline]
    fn log(&mut self, slot: KeyIdx, frame: u64) -> Option<u64> {
        let short = self.short(frame);
        let before = self.logged(slot);
        if before >= frame {
            return None;
        }
        *self.logged.slot_mut(slot as usize) = short;
        Some(before)
    }

    fn forget_logged(&mut self, slot: KeyIdx) {
        if let Some(stamp) = self.logged.get_mut(slot as usize) {
            *stamp = 0;
        }
    }

    /// Marks the sorted `slots` written at `stamp`.
    fn set_all_written(&mut self, slots: &[KeyIdx], stamp: u64) {
        let written = self.short(stamp);
        self.written
            .par_update_sorted(slots, |slot| *slot as usize, |stamp| *stamp = written);
    }
}

/// A fact key and the derivations that read it. `key` is `None` while the slot
/// is free. Producer/window marks live in the parallel [`KeyTable::marks`] array
/// so `KeySlot` avoids 4 bytes of trailing padding per slot.
#[derive(Debug, Clone, Default)]
struct KeySlot {
    key: Option<FactKey>,
    readers: Readers,
}

const _: () = assert!(std::mem::size_of::<KeySlot>() == 32);

impl KeySlot {
    /// Whether the key is a query's output.
    fn is_query(&self) -> bool {
        self.key.as_ref().is_some_and(FactKey::is_query_output)
    }
}

const NO_PRODUCER: DerivIdx = (1 << 29) - 1;
/// The mark of a key whose producers past the first are in
/// [`KeyTable::more_producers`].
const MORE_PRODUCERS: u32 = 1 << 29;
/// The mark of a key an evaluation took away to compute again; see
/// [`KeyTable::open_window`].
const WINDOWED: u32 = 1 << 30;
/// The mark of a key a loop the engine cleared took away until it settles
/// again; see [`KeyTable::hold_window`].
const HELD: u32 = 1 << 31;

#[cfg(test)]
mod query_presence_tests {
    use super::*;
    use crate::{FileId, LuaSignatureId};
    use rowan::TextSize;

    #[test]
    fn parallel_transport_query_slot_width_clone_and_recycle() {
        assert_eq!(std::mem::size_of::<KeySlot>(), 32);
        let mut graph = ReaderGraph::default();
        let query = HashedKey::new(FactKey::CallbackParams(LuaSignatureId::new(
            FileId::new(1),
            TextSize::new(5),
        )));
        let slot = graph.intern_read(query);
        assert!(graph.keys().is_query(slot));
        let clone = graph.keys().clone();
        assert!(clone.is_query(slot));
        graph.release_keys(vec![slot]);
        let ordinary = graph.intern_read(HashedKey::new(FactKey::GmodRealm(FileId::new(2))));
        assert_eq!(ordinary, slot);
        assert!(!graph.keys().is_query(slot));
        assert!(clone.is_query(slot));
    }

    #[test]
    fn unlent_read_warming_leaves_query_outputs_to_the_root() {
        let query = HashedKey::new(FactKey::CallbackParams(LuaSignatureId::new(
            FileId::new(1),
            TextSize::new(5),
        )));
        let fact = HashedKey::new(FactKey::GmodRealm(FileId::new(2)));
        let mut graph = ReaderGraph::default();
        let fact_slot = graph.intern_read(fact.clone());
        graph.intern_read(query.clone());
        let _recording = super::super::begin(DerivationId::workspace(DerivationKind::ValidGuards));
        super::super::note_read(|| query.key().clone());
        super::super::note_read(|| fact.key().clone());
        let evaluation = super::super::end();
        evaluation.fingerprint_unlent_reads(&graph, |key| {
            assert_ne!(
                key,
                query.key(),
                "a query output was fingerprinted off the root"
            );
            17
        });
        assert_eq!(
            graph.slot_fingerprint(fact_slot, |_| panic!("the read was not warmed")),
            17
        );
    }
}

/// Compact 16-byte header for small delta-varint reader groups (`count <= u16::MAX`,
/// `cap <= 255`), which covers the vast majority of groups. Tagged via bit 0 of
/// [`CompactGroup`]'s 8-byte-aligned pointer.
#[repr(C)]
struct SmallGroupHeader {
    seen: Fingerprint,
    last: DerivIdx,
    count: u16,
    len: u8,
    cap: u8,
}

const _: () = assert!(std::mem::size_of::<SmallGroupHeader>() == 16);
const _: () = assert!(std::mem::align_of::<SmallGroupHeader>() == 8);

/// Full 24-byte header for large delta-varint reader groups (`count > u16::MAX` or
/// `cap > 255`). Untagged (bit 0 = 0) in [`CompactGroup`].
#[repr(C)]
struct LargeGroupHeader {
    seen: Fingerprint,
    last: DerivIdx,
    count: u32,
    len: u32,
    cap: u32,
}

const _: () = assert!(std::mem::size_of::<LargeGroupHeader>() == 24);
const _: () = assert!(std::mem::align_of::<LargeGroupHeader>() == 8);

/// Single-allocation delta-varint reader group: either a 16-byte
/// [`SmallGroupHeader`] (pointer bit 0 = 1) or a 24-byte [`LargeGroupHeader`]
/// (pointer bit 0 = 0), followed inline by `cap` bytes of delta-varint encoded
/// sorted `DerivIdx`s.
struct CompactGroup(std::ptr::NonNull<u8>);

const _: () = assert!(std::mem::size_of::<CompactGroup>() == 8);

// SAFETY: `CompactGroup` exclusively owns its heap allocation with no interior
// mutability, identical to `Box<T>`.
unsafe impl Send for CompactGroup {}
unsafe impl Sync for CompactGroup {}

impl CompactGroup {
    const SMALL_TAG: usize = 1;

    #[inline]
    fn is_small(&self) -> bool {
        (self.0.as_ptr().addr() & Self::SMALL_TAG) != 0
    }

    #[inline]
    fn untagged(&self) -> *mut u8 {
        self.0.as_ptr().map_addr(|addr| addr & !Self::SMALL_TAG)
    }

    #[inline]
    fn small_layout(cap: u8) -> std::alloc::Layout {
        std::alloc::Layout::from_size_align(
            std::mem::size_of::<SmallGroupHeader>() + cap as usize,
            std::mem::align_of::<SmallGroupHeader>(),
        )
        .expect("valid SmallGroupHeader layout")
    }

    #[inline]
    fn large_layout(cap: u32) -> std::alloc::Layout {
        std::alloc::Layout::from_size_align(
            std::mem::size_of::<LargeGroupHeader>() + cap as usize,
            std::mem::align_of::<LargeGroupHeader>(),
        )
        .expect("valid LargeGroupHeader layout")
    }

    #[inline]
    fn small_header(&self) -> &SmallGroupHeader {
        debug_assert!(self.is_small());
        // SAFETY: tagged `self.0` always points to an initialized `SmallGroupHeader`.
        unsafe { &*(self.untagged() as *const SmallGroupHeader) }
    }

    #[inline]
    fn small_header_mut(&mut self) -> &mut SmallGroupHeader {
        debug_assert!(self.is_small());
        // SAFETY: `&mut self` grants exclusive access to the `SmallGroupHeader`.
        unsafe { &mut *(self.untagged() as *mut SmallGroupHeader) }
    }

    #[inline]
    fn large_header(&self) -> &LargeGroupHeader {
        debug_assert!(!self.is_small());
        // SAFETY: untagged `self.0` always points to an initialized `LargeGroupHeader`.
        unsafe { &*(self.untagged() as *const LargeGroupHeader) }
    }

    #[inline]
    fn large_header_mut(&mut self) -> &mut LargeGroupHeader {
        debug_assert!(!self.is_small());
        // SAFETY: `&mut self` grants exclusive access to the `LargeGroupHeader`.
        unsafe { &mut *(self.untagged() as *mut LargeGroupHeader) }
    }

    #[inline]
    fn header_size(&self) -> usize {
        if self.is_small() {
            std::mem::size_of::<SmallGroupHeader>()
        } else {
            std::mem::size_of::<LargeGroupHeader>()
        }
    }

    #[inline]
    fn count(&self) -> u32 {
        if self.is_small() {
            u32::from(self.small_header().count)
        } else {
            self.large_header().count
        }
    }

    #[inline]
    fn byte_len(&self) -> u32 {
        if self.is_small() {
            u32::from(self.small_header().len)
        } else {
            self.large_header().len
        }
    }

    #[inline]
    fn cap(&self) -> u32 {
        if self.is_small() {
            u32::from(self.small_header().cap)
        } else {
            self.large_header().cap
        }
    }

    #[inline]
    fn data_ptr(&self) -> *mut u8 {
        // SAFETY: data bytes immediately follow the header in the same allocation.
        unsafe { self.untagged().add(self.header_size()) }
    }

    #[inline]
    fn data(&self) -> &[u8] {
        let len = self.byte_len() as usize;
        // SAFETY: `len <= cap` bytes follow the header in the same allocation.
        unsafe { std::slice::from_raw_parts(self.data_ptr(), len) }
    }

    fn alloc_small(seen: Fingerprint, last: DerivIdx, count: u16, bytes: &[u8], cap: u8) -> Self {
        debug_assert!(bytes.len() <= cap as usize);
        let layout = Self::small_layout(cap);
        // SAFETY: `layout.size() >= size_of::<SmallGroupHeader>() > 0`.
        let raw = unsafe { std::alloc::alloc(layout) };
        let Some(ptr) = std::ptr::NonNull::new(raw) else {
            std::alloc::handle_alloc_error(layout);
        };
        debug_assert_eq!(ptr.as_ptr().addr() & Self::SMALL_TAG, 0);
        // SAFETY: `ptr` is aligned for `SmallGroupHeader` and valid for `16 + cap` bytes.
        unsafe {
            (ptr.as_ptr() as *mut SmallGroupHeader).write(SmallGroupHeader {
                seen,
                last,
                count,
                len: bytes.len() as u8,
                cap,
            });
            if !bytes.is_empty() {
                std::ptr::copy_nonoverlapping(
                    bytes.as_ptr(),
                    ptr.as_ptr().add(std::mem::size_of::<SmallGroupHeader>()),
                    bytes.len(),
                );
            }
        }
        let tagged = ptr.map_addr(|addr| addr | Self::SMALL_TAG);
        Self(tagged)
    }

    fn alloc_large(seen: Fingerprint, last: DerivIdx, count: u32, bytes: &[u8], cap: u32) -> Self {
        debug_assert!(bytes.len() <= cap as usize);
        let len = u32::try_from(bytes.len()).expect("CompactGroup len fits in u32");
        let layout = Self::large_layout(cap);
        // SAFETY: `layout.size() >= size_of::<LargeGroupHeader>() > 0`.
        let raw = unsafe { std::alloc::alloc(layout) };
        let Some(ptr) = std::ptr::NonNull::new(raw) else {
            std::alloc::handle_alloc_error(layout);
        };
        debug_assert_eq!(ptr.as_ptr().addr() & Self::SMALL_TAG, 0);
        // SAFETY: `ptr` is aligned for `LargeGroupHeader` and valid for `24 + cap` bytes.
        unsafe {
            (ptr.as_ptr() as *mut LargeGroupHeader).write(LargeGroupHeader {
                seen,
                last,
                count,
                len,
                cap,
            });
            if !bytes.is_empty() {
                std::ptr::copy_nonoverlapping(
                    bytes.as_ptr(),
                    ptr.as_ptr().add(std::mem::size_of::<LargeGroupHeader>()),
                    bytes.len(),
                );
            }
        }
        Self(ptr)
    }

    fn alloc_raw(seen: Fingerprint, last: DerivIdx, count: u32, bytes: &[u8]) -> Self {
        if count <= u32::from(u16::MAX) && bytes.len() <= usize::from(u8::MAX) {
            Self::alloc_small(seen, last, count as u16, bytes, bytes.len() as u8)
        } else {
            let cap = u32::try_from(bytes.len()).expect("CompactGroup len fits in u32");
            Self::alloc_large(seen, last, count, bytes, cap)
        }
    }

    fn from_sorted(seen: Fingerprint, derivs: &[DerivIdx]) -> Self {
        let last = derivs.last().copied().unwrap_or(0);
        with_encode_buf(|bytes| {
            let count = encode_sorted(derivs.iter().copied(), bytes);
            Self::alloc_raw(seen, last, count, bytes)
        })
    }

    fn extend_sorted_after_last(&mut self, sorted: &[DerivIdx]) {
        if sorted.is_empty() {
            return;
        }
        let count = self.count();
        let mut prev = if count == 0 { 0 } else { self.last() };
        debug_assert!(count == 0 || sorted[0] > prev);
        with_encode_buf(|bytes| {
            for &v in sorted {
                debug_assert!(v > prev || (count == 0 && bytes.is_empty()));
                encode_varint(v - prev, bytes);
                prev = v;
            }
            let old_len = self.byte_len();
            let extra_len = u32::try_from(bytes.len()).expect("CompactGroup len fits in u32");
            let new_len = old_len + extra_len;
            let new_count = count + sorted.len() as u32;
            self.ensure_cap(new_len, new_count);
            // SAFETY: `new_len <= cap` bytes follow the header.
            unsafe {
                let dst = self.data_ptr().add(old_len as usize);
                std::ptr::copy_nonoverlapping(bytes.as_ptr(), dst, bytes.len());
            }
            self.set_meta(new_len, new_count, Some(prev));
        });
    }

    fn merge_sorted(&self, seen: Fingerprint, new_sorted: &[DerivIdx]) -> Self {
        with_encode_buf(|bytes| {
            let mut existing = self.iter();
            let mut cur_a = existing.next();
            let mut idx_b = 0usize;
            let mut prev = 0u32;
            let mut count = 0u32;
            loop {
                let v = match (cur_a, new_sorted.get(idx_b).copied()) {
                    (Some(a), Some(b)) => {
                        if a < b {
                            cur_a = existing.next();
                            a
                        } else if b < a {
                            idx_b += 1;
                            b
                        } else {
                            cur_a = existing.next();
                            idx_b += 1;
                            a
                        }
                    }
                    (Some(a), None) => {
                        cur_a = existing.next();
                        a
                    }
                    (None, Some(b)) => {
                        idx_b += 1;
                        b
                    }
                    (None, None) => break,
                };
                encode_varint(v - prev, bytes);
                prev = v;
                count += 1;
            }
            Self::alloc_raw(seen, prev, count, bytes)
        })
    }

    /// The bytes to allocate behind a header of `header` bytes to hold
    /// `needed`: up to the next of four sizes per doubling, which size-class
    /// allocators serve without waste.
    fn roomy_cap(header: usize, needed: u32) -> u32 {
        let size = header + needed as usize;
        let step = (size.next_power_of_two() / 8).max(16);
        u32::try_from(size.next_multiple_of(step) - header).expect("CompactGroup cap fits in u32")
    }

    fn ensure_cap(&mut self, needed: u32, next_count: u32) {
        if self.is_small() {
            let h = self.small_header();
            let cap = u32::from(h.cap);
            if needed <= cap && next_count <= u32::from(u16::MAX) {
                return;
            }
            if needed <= u32::from(u8::MAX) && next_count <= u32::from(u16::MAX) {
                let header = std::mem::size_of::<SmallGroupHeader>();
                let new_cap = Self::roomy_cap(header, needed).min(u32::from(u8::MAX)) as u8;
                let old_layout = Self::small_layout(h.cap);
                let new_size = std::mem::size_of::<SmallGroupHeader>() + new_cap as usize;
                // SAFETY: `self.untagged()` was allocated with `old_layout`, `new_size > 0`.
                let raw = unsafe { std::alloc::realloc(self.untagged(), old_layout, new_size) };
                let Some(ptr) = std::ptr::NonNull::new(raw) else {
                    std::alloc::handle_alloc_error(Self::small_layout(new_cap));
                };
                debug_assert_eq!(ptr.as_ptr().addr() & Self::SMALL_TAG, 0);
                self.0 = ptr.map_addr(|addr| addr | Self::SMALL_TAG);
                self.small_header_mut().cap = new_cap;
                return;
            }
            let new_cap = Self::roomy_cap(std::mem::size_of::<LargeGroupHeader>(), needed);
            let promoted =
                Self::alloc_large(h.seen, h.last, u32::from(h.count), self.data(), new_cap);
            *self = promoted;
            return;
        }
        let cap = self.large_header().cap;
        if needed <= cap {
            return;
        }
        let new_cap = Self::roomy_cap(std::mem::size_of::<LargeGroupHeader>(), needed);
        let old_layout = Self::large_layout(cap);
        let new_size = std::mem::size_of::<LargeGroupHeader>() + new_cap as usize;
        // SAFETY: `self.untagged()` was allocated with `old_layout`, `new_size > 0`.
        let raw = unsafe { std::alloc::realloc(self.untagged(), old_layout, new_size) };
        let Some(ptr) = std::ptr::NonNull::new(raw) else {
            std::alloc::handle_alloc_error(Self::large_layout(new_cap));
        };
        self.0 = ptr;
        self.large_header_mut().cap = new_cap;
    }

    #[inline]
    fn seen(&self) -> Fingerprint {
        if self.is_small() {
            self.small_header().seen
        } else {
            self.large_header().seen
        }
    }

    #[inline]
    fn set_seen(&mut self, seen: Fingerprint) {
        if self.is_small() {
            self.small_header_mut().seen = seen;
        } else {
            self.large_header_mut().seen = seen;
        }
    }

    #[inline]
    fn len(&self) -> usize {
        self.count() as usize
    }

    #[inline]
    fn last(&self) -> DerivIdx {
        if self.is_small() {
            self.small_header().last
        } else {
            self.large_header().last
        }
    }

    #[inline]
    fn set_meta(&mut self, len: u32, count: u32, last: Option<DerivIdx>) {
        if self.is_small() {
            let h = self.small_header_mut();
            h.len = len as u8;
            h.count = count as u16;
            if let Some(last) = last {
                h.last = last;
            }
        } else {
            let h = self.large_header_mut();
            h.len = len;
            h.count = count;
            if let Some(last) = last {
                h.last = last;
            }
        }
    }

    fn iter(&self) -> DeltaVarintIter<'_> {
        DeltaVarintIter::new(self.data(), self.count())
    }

    fn contains(&self, deriv: DerivIdx) -> bool {
        let count = self.count();
        let last = self.last();
        if count == 0 || deriv > last {
            return false;
        }
        if deriv == last {
            return true;
        }
        self.iter().contains(deriv)
    }

    fn insert(&mut self, deriv: DerivIdx) {
        let count = self.count();
        let last = self.last();
        if count == 0 || deriv > last {
            let delta = if count == 0 { deriv } else { deriv - last };
            let mut buf = [0u8; 5];
            let n = encode_varint_buf(delta, &mut buf);
            let old_len = self.byte_len();
            let new_len = old_len + n as u32;
            let new_count = count + 1;
            self.ensure_cap(new_len, new_count);
            // SAFETY: `new_len <= cap` bytes follow the header.
            unsafe {
                let dst = self.data_ptr().add(old_len as usize);
                std::ptr::copy_nonoverlapping(buf.as_ptr(), dst, n);
            }
            self.set_meta(new_len, new_count, Some(deriv));
            return;
        }
        if deriv == last {
            return;
        }
        let data = self.data();
        let old_len = data.len();
        let mut cursor = data;
        let mut prev_val = 0u32;
        let (pos, next_pos, cur_val) = loop {
            let pos = old_len - cursor.len();
            if cursor.is_empty() {
                return;
            }
            let delta = decode_varint(&mut cursor);
            let cur_val = prev_val + delta;
            if cur_val == deriv {
                return;
            }
            if cur_val > deriv {
                let next_pos = old_len - cursor.len();
                break (pos, next_pos, cur_val);
            }
            prev_val = cur_val;
        };
        let mut buf = [0u8; 10];
        let mut tmp = [0u8; 5];
        let n1 = encode_varint_buf(deriv - prev_val, &mut tmp);
        buf[..n1].copy_from_slice(&tmp[..n1]);
        let n2 = encode_varint_buf(cur_val - deriv, &mut tmp);
        buf[n1..n1 + n2].copy_from_slice(&tmp[..n2]);
        let new_w = n1 + n2;
        let old_w = next_pos - pos;
        debug_assert!(new_w >= old_w);
        let grow = new_w - old_w;
        let new_len = old_len + grow;
        let new_count = count + 1;
        self.ensure_cap(
            u32::try_from(new_len).expect("CompactGroup len fits in u32"),
            new_count,
        );
        // SAFETY: `new_len <= cap` bytes follow the header; `ptr::copy` handles overlap.
        unsafe {
            let base = self.data_ptr();
            let tail_len = old_len - next_pos;
            if grow > 0 && tail_len > 0 {
                std::ptr::copy(base.add(next_pos), base.add(pos + new_w), tail_len);
            }
            std::ptr::copy_nonoverlapping(buf.as_ptr(), base.add(pos), new_w);
        }
        self.set_meta(new_len as u32, new_count, None);
    }

    fn remove(&mut self, deriv: DerivIdx) -> bool {
        let count = self.count();
        if count == 0 || deriv > self.last() {
            return false;
        }
        let data = self.data();
        let old_len = data.len();
        let mut cursor = data;
        let mut prev_val = 0u32;
        let (pos, next_pos, delta) = loop {
            let pos = old_len - cursor.len();
            if cursor.is_empty() {
                return false;
            }
            let delta = decode_varint(&mut cursor);
            let cur_val = prev_val + delta;
            if cur_val == deriv {
                let next_pos = old_len - cursor.len();
                break (pos, next_pos, delta);
            }
            if cur_val > deriv {
                return false;
            }
            prev_val = cur_val;
        };
        if next_pos == old_len {
            self.set_meta(pos as u32, count - 1, Some(prev_val));
            return true;
        }
        let next_delta = decode_varint(&mut cursor);
        let after_pos = old_len - cursor.len();
        let mut buf = [0u8; 5];
        let new_w = encode_varint_buf(delta + next_delta, &mut buf);
        let old_w = after_pos - pos;
        debug_assert!(new_w <= old_w);
        let shrink = old_w - new_w;
        // SAFETY: `pos + new_w <= after_pos <= old_len <= cap`; `ptr::copy` handles overlap.
        unsafe {
            let base = self.data_ptr();
            std::ptr::copy_nonoverlapping(buf.as_ptr(), base.add(pos), new_w);
            let tail_len = old_len - after_pos;
            if shrink > 0 && tail_len > 0 {
                std::ptr::copy(base.add(after_pos), base.add(pos + new_w), tail_len);
            }
        }
        self.set_meta((old_len - shrink) as u32, count - 1, None);
        true
    }

    fn shrink_to_fit(&mut self) {
        if self.is_small() {
            let h = self.small_header();
            if h.len >= h.cap {
                return;
            }
            let old_layout = Self::small_layout(h.cap);
            let new_len = h.len;
            let new_size = std::mem::size_of::<SmallGroupHeader>() + new_len as usize;
            // SAFETY: `self.untagged()` was allocated with `old_layout`, `new_size >= 16`.
            let raw = unsafe { std::alloc::realloc(self.untagged(), old_layout, new_size) };
            let Some(ptr) = std::ptr::NonNull::new(raw) else {
                std::alloc::handle_alloc_error(Self::small_layout(new_len));
            };
            debug_assert_eq!(ptr.as_ptr().addr() & Self::SMALL_TAG, 0);
            self.0 = ptr.map_addr(|addr| addr | Self::SMALL_TAG);
            self.small_header_mut().cap = new_len;
            return;
        }
        let h = self.large_header();
        if h.count <= u32::from(u16::MAX) && h.len <= u32::from(u8::MAX) {
            *self = Self::alloc_small(h.seen, h.last, h.count as u16, self.data(), h.len as u8);
            return;
        }
        if h.len >= h.cap {
            return;
        }
        let old_layout = Self::large_layout(h.cap);
        let new_len = h.len;
        let new_size = std::mem::size_of::<LargeGroupHeader>() + new_len as usize;
        // SAFETY: `self.untagged()` was allocated with `old_layout`, `new_size >= 24`.
        let raw = unsafe { std::alloc::realloc(self.untagged(), old_layout, new_size) };
        let Some(ptr) = std::ptr::NonNull::new(raw) else {
            std::alloc::handle_alloc_error(Self::large_layout(new_len));
        };
        self.0 = ptr;
        self.large_header_mut().cap = new_len;
    }

    fn to_vec(&self) -> Vec<DerivIdx> {
        let mut out = Vec::with_capacity(self.len());
        out.extend(self.iter());
        out
    }

    fn heap_bytes(&self) -> usize {
        self.header_size() + self.cap() as usize
    }
}

impl Clone for CompactGroup {
    fn clone(&self) -> Self {
        Self::alloc_raw(self.seen(), self.last(), self.count(), self.data())
    }
}

impl Drop for CompactGroup {
    fn drop(&mut self) {
        let layout = if self.is_small() {
            Self::small_layout(self.small_header().cap)
        } else {
            Self::large_layout(self.large_header().cap)
        };
        // SAFETY: `self.untagged()` was allocated with `layout`.
        unsafe { std::alloc::dealloc(self.untagged(), layout) };
    }
}

impl std::fmt::Debug for CompactGroup {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_tuple("CompactGroup")
            .field(&self.seen())
            .field(&self.to_vec())
            .finish()
    }
}

/// The reader count past which a group is kept in chunks.
const LONG_GROUP: usize = 1024;
/// How many readers a chunk of a [`LongGroup`] starts with, and at most holds.
const CHUNK_READERS: usize = 256;
const MAX_CHUNK_READERS: usize = 2 * CHUNK_READERS;

/// A group of many readers as consecutive sorted chunks, none empty, so
/// filing or dropping one reader touches one chunk.
#[derive(Debug, Clone)]
struct LongGroup {
    seen: Fingerprint,
    len: usize,
    chunks: Vec<CompactGroup>,
}

impl LongGroup {
    fn from_sorted(seen: Fingerprint, sorted: &[DerivIdx]) -> Self {
        Self {
            seen,
            len: sorted.len(),
            chunks: sorted
                .chunks(CHUNK_READERS)
                .map(|chunk| CompactGroup::from_sorted(seen, chunk))
                .collect(),
        }
    }

    /// The chunk `deriv` belongs in: the first that ends at or past it, or
    /// the last.
    fn chunk_of(&self, deriv: DerivIdx) -> usize {
        self.chunks
            .partition_point(|chunk| chunk.last() < deriv)
            .min(self.chunks.len().saturating_sub(1))
    }

    fn contains(&self, deriv: DerivIdx) -> bool {
        self.chunks
            .get(self.chunk_of(deriv))
            .is_some_and(|chunk| chunk.contains(deriv))
    }

    fn insert(&mut self, deriv: DerivIdx) {
        self.update(&[], &[deriv]);
    }

    fn remove(&mut self, deriv: DerivIdx) {
        self.update(&[deriv], &[]);
    }

    /// Takes the sorted `leaving` out and files the sorted `joining`, touching
    /// only the chunks they fall in.
    fn update(&mut self, mut leaving: &[DerivIdx], mut joining: &[DerivIdx]) {
        let mut emptied = false;
        let mut split = Vec::new();
        while let Some(&first) = match (leaving.first(), joining.first()) {
            (Some(left), Some(right)) => Some(left.min(right)),
            (left, right) => left.or(right),
        } {
            let at = self.chunk_of(first);
            let is_last = at + 1 == self.chunks.len();
            let Some(chunk) = self.chunks.get_mut(at) else {
                *self = Self::from_sorted(self.seen, joining);
                return;
            };
            let end = chunk.last();
            let within = |derivs: &[DerivIdx]| {
                if is_last {
                    derivs.len()
                } else {
                    derivs.partition_point(|deriv| *deriv <= end)
                }
            };
            let (gone, left) = leaving.split_at(within(leaving));
            let (new, right) = joining.split_at(within(joining));
            leaving = left;
            joining = right;
            let before = chunk.len();
            if gone.len() + new.len() <= 2 {
                for deriv in gone {
                    chunk.remove(*deriv);
                }
                for deriv in new {
                    chunk.insert(*deriv);
                }
            } else {
                let mut derivs = chunk.to_vec();
                remove_sorted(&mut derivs, gone);
                let new = new
                    .iter()
                    .copied()
                    .filter(|deriv| derivs.binary_search(deriv).is_err())
                    .collect::<Vec<_>>();
                insert_sorted(&mut derivs, &new);
                *chunk = CompactGroup::from_sorted(self.seen, &derivs);
            }
            self.len = self.len - before + chunk.len();
            emptied |= chunk.len() == 0;
            if chunk.len() > MAX_CHUNK_READERS {
                split.push(at);
            }
        }
        for at in split.into_iter().rev() {
            let derivs = self.chunks[at].to_vec();
            self.chunks.splice(
                at..=at,
                derivs
                    .chunks(CHUNK_READERS)
                    .map(|chunk| CompactGroup::from_sorted(self.seen, chunk)),
            );
        }
        if emptied {
            self.chunks.retain(|chunk| chunk.len() > 0);
        }
    }

    fn iter(&self) -> LongGroupIter<'_> {
        LongGroupIter {
            current: DeltaVarintIter::new(&[], 0),
            chunks: self.chunks.iter(),
        }
    }

    fn to_vec(&self) -> Vec<DerivIdx> {
        let mut out = Vec::with_capacity(self.len);
        out.extend(self.iter());
        out
    }

    fn heap_bytes(&self) -> usize {
        std::mem::size_of::<Self>()
            + self.chunks.capacity() * std::mem::size_of::<CompactGroup>()
            + self
                .chunks
                .iter()
                .map(CompactGroup::heap_bytes)
                .sum::<usize>()
    }
}

#[derive(Clone)]
struct LongGroupIter<'a> {
    current: DeltaVarintIter<'a>,
    chunks: std::slice::Iter<'a, CompactGroup>,
}

impl Iterator for LongGroupIter<'_> {
    type Item = DerivIdx;

    #[inline]
    fn next(&mut self) -> Option<DerivIdx> {
        loop {
            if let Some(deriv) = self.current.next() {
                return Some(deriv);
            }
            self.current = self.chunks.next()?.iter();
        }
    }
}

#[derive(Clone)]
enum GroupReaders<'a> {
    Slice(&'a [DerivIdx]),
    Compact(DeltaVarintIter<'a>),
    Long(&'a LongGroup),
}

impl<'a> GroupReaders<'a> {
    fn len(&self) -> usize {
        match self {
            Self::Slice(slice) => slice.len(),
            Self::Compact(iter) => iter.known_len().unwrap_or(0),
            Self::Long(group) => group.len,
        }
    }

    fn contains(&self, deriv: DerivIdx) -> bool {
        match self {
            Self::Slice(slice) => slice.binary_search(&deriv).is_ok(),
            Self::Compact(iter) => iter.clone().contains(deriv),
            Self::Long(group) => group.contains(deriv),
        }
    }

    fn iter(&self) -> GroupReadersIter<'a> {
        match self {
            Self::Slice(slice) => GroupReadersIter::Slice(slice.iter()),
            Self::Compact(iter) => GroupReadersIter::Compact(iter.clone()),
            Self::Long(group) => GroupReadersIter::Long(group.iter()),
        }
    }

    #[cfg(test)]
    fn to_vec(&self) -> Vec<DerivIdx> {
        self.iter().collect()
    }
}

#[derive(Clone)]
enum GroupReadersIter<'a> {
    Slice(std::slice::Iter<'a, DerivIdx>),
    Compact(DeltaVarintIter<'a>),
    Long(LongGroupIter<'a>),
}

impl Iterator for GroupReadersIter<'_> {
    type Item = DerivIdx;

    #[inline]
    fn next(&mut self) -> Option<DerivIdx> {
        match self {
            Self::Slice(iter) => iter.next().copied(),
            Self::Compact(iter) => iter.next(),
            Self::Long(iter) => iter.next(),
        }
    }
}

/// A key's readers, grouped by the fingerprint each saw, each group sorted.
/// A derivation reads a key at one value, so it is in one group. Nearly every
/// key has one group, so checking its readers against a new value is one
/// comparison per group rather than one per reader, and one group is kept in
/// the slot.
#[derive(Debug, Clone, Default)]
enum Readers {
    #[default]
    None,
    One(Fingerprint, DerivIdx),
    /// Two or more readers, up to about [`LONG_GROUP`].
    Group(CompactGroup),
    Long(Box<LongGroup>),
    /// Two or more groups.
    Groups(Box<Vec<(Fingerprint, Vec<DerivIdx>)>>),
}

const _: () = assert!(std::mem::size_of::<Readers>() == 16);

impl Readers {
    /// The sorted `derivs`, all having seen `seen`.
    fn of_one_group(seen: Fingerprint, derivs: &[DerivIdx]) -> Self {
        match derivs {
            [] => Self::None,
            [reader] => Self::One(seen, *reader),
            sorted if sorted.len() > LONG_GROUP => {
                Self::Long(Box::new(LongGroup::from_sorted(seen, sorted)))
            }
            sorted => Self::Group(CompactGroup::from_sorted(seen, sorted)),
        }
    }

    /// Keeps the one group there is in the form its length calls for.
    fn refit(&mut self) {
        match self {
            Self::Group(group) if group.len() > LONG_GROUP || group.len() < 2 => {
                *self = Self::of_one_group(group.seen(), &group.to_vec());
            }
            Self::Long(group) if group.len < LONG_GROUP / 2 => {
                *self = Self::of_one_group(group.seen, &group.to_vec());
            }
            _ => {}
        }
    }

    /// Files `deriv` as having seen `seen`, out of the group it was in.
    fn insert(&mut self, deriv: DerivIdx, seen: Fingerprint) {
        match self {
            Self::None => *self = Self::One(seen, deriv),
            Self::One(group, reader) if *reader == deriv => *group = seen,
            Self::One(group, reader) if *group == seen => {
                let pair = if *reader < deriv {
                    [*reader, deriv]
                } else {
                    [deriv, *reader]
                };
                *self = Self::Group(CompactGroup::from_sorted(seen, &pair));
            }
            Self::Group(group) if group.seen() == seen => {
                group.insert(deriv);
                self.refit();
            }
            Self::Long(group) if group.seen == seen => group.insert(deriv),
            Self::Groups(groups) => {
                for (group, derivs) in groups.iter_mut() {
                    if *group == seen {
                        if let Err(at) = derivs.binary_search(&deriv) {
                            reserve_readers(derivs, 1);
                            derivs.insert(at, deriv);
                        }
                    } else {
                        take_from(derivs, deriv);
                    }
                }
                if !groups.iter().any(|(group, _)| *group == seen) {
                    groups.push((seen, vec![deriv]));
                }
                self.collapse();
            }
            Self::One(group, reader) => {
                *self = Self::Groups(Box::new(vec![(*group, vec![*reader]), (seen, vec![deriv])]));
            }
            Self::Group(_) | Self::Long(_) => {
                let (prev_seen, mut derivs) = self.take_groups().pop().expect("one group");
                take_from(&mut derivs, deriv);
                *self = if derivs.is_empty() {
                    Self::One(seen, deriv)
                } else {
                    Self::Groups(Box::new(vec![(prev_seen, derivs), (seen, vec![deriv])]))
                };
            }
        }
    }

    fn remove(&mut self, deriv: DerivIdx) {
        match self {
            Self::None => {}
            Self::One(_, reader) => {
                if *reader == deriv {
                    *self = Self::None;
                }
            }
            Self::Group(group) => {
                if group.remove(deriv) {
                    self.refit();
                }
            }
            Self::Long(group) => {
                group.remove(deriv);
                self.refit();
            }
            Self::Groups(groups) => {
                for (_, derivs) in groups.iter_mut() {
                    take_from(derivs, deriv);
                }
                self.collapse();
            }
        }
    }

    /// The fingerprint `deriv`, one of the readers, saw.
    fn seen_by(&self, deriv: DerivIdx) -> Fingerprint {
        match self {
            Self::One(seen, reader) => {
                debug_assert_eq!(*reader, deriv);
                *seen
            }
            Self::Group(group) => {
                debug_assert!(group.contains(deriv));
                group.seen()
            }
            Self::Long(group) => {
                debug_assert!(group.contains(deriv));
                group.seen
            }
            _ => self
                .groups()
                .find(|(_, derivs)| derivs.contains(deriv))
                .map(|(seen, _)| seen)
                .expect("a recorded read is filed among the key's readers"),
        }
    }

    /// Relabels the readers that saw `from` as having seen `to`.
    fn relabel(&mut self, from: Fingerprint, to: Fingerprint) {
        match self {
            Self::None => {}
            Self::One(seen, _) => {
                if *seen == from {
                    *seen = to;
                }
            }
            Self::Group(group) => {
                if group.seen() == from {
                    group.set_seen(to);
                }
            }
            Self::Long(group) => {
                if group.seen == from {
                    group.seen = to;
                }
            }
            Self::Groups(groups) => {
                if from == to {
                    return;
                }
                let Some(at) = groups.iter().position(|(seen, _)| *seen == from) else {
                    return;
                };
                let (_, derivs) = groups.swap_remove(at);
                match groups.iter_mut().find(|(seen, _)| *seen == to) {
                    Some((_, into)) => {
                        into.extend(derivs);
                        into.sort_unstable();
                    }
                    None => groups.push((to, derivs)),
                }
                self.collapse();
            }
        }
    }

    fn shrink_to_fit(&mut self) {
        match self {
            Self::None | Self::One(..) => {}
            Self::Group(group) => {
                group.shrink_to_fit();
            }
            Self::Long(group) => {
                group
                    .chunks
                    .iter_mut()
                    .for_each(CompactGroup::shrink_to_fit);
                group.chunks.shrink_to_fit();
            }
            Self::Groups(groups) => {
                for (_, derivs) in groups.iter_mut() {
                    derivs.shrink_to_fit();
                }
                groups.shrink_to_fit();
            }
        }
    }

    /// Applies `ops` as applying each in order would, the readers moving
    /// between groups in one pass over each group they leave or join.
    fn apply_all(&mut self, ops: &[(KeyIdx, ReaderOp)]) {
        if let [(_, op)] = ops {
            op.apply(self);
            return;
        }
        if ops.is_empty() {
            return;
        }
        if let ReaderOp::Insert(_, target_seen) = ops[0].1
            && ops
                .iter()
                .all(|(_, op)| matches!(*op, ReaderOp::Insert(_, seen) if seen == target_seen))
        {
            match self {
                Self::None => {
                    *self = with_reader_scratch(|buf| {
                        let mut sorted = true;
                        let mut prev = 0;
                        for (i, &(_, op)) in ops.iter().enumerate() {
                            let ReaderOp::Insert(deriv, _) = op else {
                                unreachable!();
                            };
                            if i > 0 && deriv <= prev {
                                sorted = false;
                            }
                            prev = deriv;
                            buf.push(deriv);
                        }
                        if !sorted {
                            buf.sort_unstable();
                            buf.dedup();
                        }
                        Self::of_one_group(target_seen, buf)
                    });
                    return;
                }
                Self::One(seen, existing) if *seen == target_seen => {
                    let existing = *existing;
                    *self = with_reader_scratch(|buf| {
                        buf.push(existing);
                        buf.extend(ops.iter().map(|(_, op)| match *op {
                            ReaderOp::Insert(deriv, _) => deriv,
                            _ => unreachable!(),
                        }));
                        buf.sort_unstable();
                        buf.dedup();
                        Self::of_one_group(target_seen, buf)
                    });
                    return;
                }
                Self::Group(group) if group.seen() == target_seen => {
                    let last = group.last();
                    let mut non_append = 0usize;
                    let mut sorted = true;
                    let mut prev = 0;
                    for (i, &(_, op)) in ops.iter().enumerate() {
                        if let ReaderOp::Insert(deriv, _) = op {
                            if deriv <= last {
                                non_append += 1;
                            }
                            if i > 0 && deriv <= prev {
                                sorted = false;
                            }
                            prev = deriv;
                        }
                    }
                    if non_append == 0 {
                        with_reader_scratch(|buf| {
                            buf.extend(ops.iter().map(|(_, op)| match *op {
                                ReaderOp::Insert(deriv, _) => deriv,
                                _ => unreachable!(),
                            }));
                            if !sorted {
                                buf.sort_unstable();
                                buf.dedup();
                            }
                            group.extend_sorted_after_last(buf);
                        });
                    } else if non_append <= 2 && ops.len() <= 8 {
                        for &(_, op) in ops {
                            if let ReaderOp::Insert(deriv, _) = op {
                                group.insert(deriv);
                            }
                        }
                    } else {
                        *group = with_reader_scratch(|buf| {
                            buf.extend(ops.iter().map(|(_, op)| match *op {
                                ReaderOp::Insert(deriv, _) => deriv,
                                _ => unreachable!(),
                            }));
                            if !sorted {
                                buf.sort_unstable();
                                buf.dedup();
                            }
                            group.merge_sorted(target_seen, buf)
                        });
                    }
                    self.refit();
                    return;
                }
                Self::Long(group) if group.seen == target_seen => {
                    with_reader_scratch(|buf| {
                        let mut sorted = true;
                        let mut prev = 0;
                        for (i, &(_, op)) in ops.iter().enumerate() {
                            let ReaderOp::Insert(deriv, _) = op else {
                                unreachable!();
                            };
                            if i > 0 && deriv <= prev {
                                sorted = false;
                            }
                            prev = deriv;
                            buf.push(deriv);
                        }
                        if !sorted {
                            buf.sort_unstable();
                            buf.dedup();
                        }
                        group.update(&[], buf);
                    });
                    return;
                }
                _ => {}
            }
        }
        // Groups in order with their sizes, and each touched reader's group
        // before the ops and after those applied so far: a group leaves the
        // order once emptied and joins at its end once its value is first
        // seen again, as one-by-one application leaves them.
        let mut order = self
            .groups()
            .map(|(seen, derivs)| (seen, derivs.len()))
            .collect::<Vec<_>>();
        let mut touched = FxHashMap::<DerivIdx, (Option<Fingerprint>, Option<Fingerprint>)>::with_capacity_and_hasher(
            ops.len(),
            Default::default(),
        );
        if let Self::Group(group) = self
            && ops.len() > 2
        {
            let seen = group.seen();
            with_reader_scratch(|buf| {
                buf.extend(ops.iter().map(|(_, op)| match *op {
                    ReaderOp::Seen(deriv, _)
                    | ReaderOp::Insert(deriv, _)
                    | ReaderOp::Remove(deriv) => deriv,
                }));
                buf.sort_unstable();
                buf.dedup();
                let mut iter = group.iter();
                let mut cur = iter.next();
                for &deriv in buf.iter() {
                    while let Some(v) = cur
                        && v < deriv
                    {
                        cur = iter.next();
                    }
                    let before = (cur == Some(deriv)).then_some(seen);
                    touched.insert(deriv, (before, before));
                }
            });
        }
        for (_, op) in ops {
            let (deriv, to) = match *op {
                ReaderOp::Seen(deriv, seen) | ReaderOp::Insert(deriv, seen) => (deriv, Some(seen)),
                ReaderOp::Remove(deriv) => (deriv, None),
            };
            let (_, now) = touched.entry(deriv).or_insert_with(|| {
                let before = self.group_of(deriv);
                (before, before)
            });
            if *now == to {
                continue;
            }
            if let Some(from) = *now {
                let at = order
                    .iter()
                    .position(|(seen, _)| *seen == from)
                    .expect("a reader's group is in the order");
                order[at].1 -= 1;
                if order[at].1 == 0 {
                    order.remove(at);
                }
            }
            if let Some(to) = to {
                match order.iter_mut().find(|(seen, _)| *seen == to) {
                    Some((_, len)) => *len += 1,
                    None => order.push((to, 1)),
                }
            }
            *now = to;
        }
        let mut leaving = Vec::new();
        let mut joining = Vec::new();
        for (deriv, (before, after)) in touched {
            if before == after {
                continue;
            }
            leaving.extend(before.map(|seen| (seen, deriv)));
            joining.extend(after.map(|seen| (seen, deriv)));
        }
        if leaving.is_empty() && joining.is_empty() {
            return;
        }
        if let Self::Group(group) = self
            && order.len() == 1
            && order[0].0 == group.seen()
            && order[0].1 >= 2
            && leaving.len() + joining.len() <= 4
        {
            for &(_, deriv) in &leaving {
                group.remove(deriv);
            }
            for &(_, deriv) in &joining {
                group.insert(deriv);
            }
            debug_assert_eq!(group.len(), order[0].1);
            return;
        }
        leaving.sort_unstable();
        joining.sort_unstable();
        if let Self::Long(group) = self
            && order.len() == 1
            && order[0].0 == group.seen
        {
            let derivs = |readers: Vec<(Fingerprint, DerivIdx)>| {
                readers
                    .into_iter()
                    .map(|(_, deriv)| deriv)
                    .collect::<Vec<_>>()
            };
            group.update(&derivs(leaving), &derivs(joining));
            debug_assert_eq!(group.len, order[0].1);
            self.refit();
            return;
        }
        let mut groups = self.take_groups();
        let mut regrouped = Vec::with_capacity(order.len());
        with_reader_scratch(|scratch| {
            for (seen, len) in order {
                let mut derivs = groups
                    .iter()
                    .position(|(group, _)| *group == seen)
                    .map(|at| groups.swap_remove(at).1)
                    .unwrap_or_default();
                let start = leaving.partition_point(|(group, _)| *group < seen);
                let end = leaving.partition_point(|(group, _)| *group <= seen);
                if start < end {
                    scratch.clear();
                    scratch.extend(leaving[start..end].iter().map(|(_, deriv)| *deriv));
                    remove_sorted(&mut derivs, scratch);
                }
                let start = joining.partition_point(|(group, _)| *group < seen);
                let end = joining.partition_point(|(group, _)| *group <= seen);
                if start < end {
                    scratch.clear();
                    scratch.extend(joining[start..end].iter().map(|(_, deriv)| *deriv));
                    insert_sorted(&mut derivs, scratch);
                }
                debug_assert_eq!(derivs.len(), len);
                regrouped.push((seen, derivs));
            }
        });
        *self = match regrouped.len() {
            0 => Self::None,
            1 => {
                let (seen, derivs) = regrouped.pop().expect("single group");
                Self::of_one_group(seen, &derivs)
            }
            _ => Self::Groups(Box::new(regrouped)),
        };
    }

    /// Takes every group out, each as a sorted list.
    fn take_groups(&mut self) -> Vec<(Fingerprint, Vec<DerivIdx>)> {
        match std::mem::take(self) {
            Self::None => Vec::new(),
            Self::One(seen, reader) => vec![(seen, vec![reader])],
            Self::Group(group) => vec![(group.seen(), group.to_vec())],
            Self::Long(group) => vec![(group.seen, group.to_vec())],
            Self::Groups(groups) => *groups,
        }
    }

    /// The group `deriv` reads in, if it is a reader.
    fn group_of(&self, deriv: DerivIdx) -> Option<Fingerprint> {
        match self {
            Self::None => None,
            Self::One(seen, reader) => (*reader == deriv).then_some(*seen),
            Self::Group(group) => group.contains(deriv).then_some(group.seen()),
            Self::Long(group) => group.contains(deriv).then_some(group.seen),
            Self::Groups(groups) => groups
                .iter()
                .find(|(_, derivs)| derivs.binary_search(&deriv).is_ok())
                .map(|(seen, _)| *seen),
        }
    }

    fn is_empty(&self) -> bool {
        matches!(self, Self::None)
    }

    /// Each group's fingerprint and its readers.
    fn groups(&self) -> impl Iterator<Item = (Fingerprint, GroupReaders<'_>)> {
        let (single, many) = match self {
            Self::None => (None, &[][..]),
            Self::One(seen, reader) => (
                Some((*seen, GroupReaders::Slice(std::slice::from_ref(reader)))),
                &[][..],
            ),
            Self::Group(group) => (
                Some((group.seen(), GroupReaders::Compact(group.iter()))),
                &[][..],
            ),
            Self::Long(group) => (Some((group.seen, GroupReaders::Long(group))), &[][..]),
            Self::Groups(groups) => (None, groups.as_slice()),
        };
        single.into_iter().chain(
            many.iter()
                .map(|(seen, derivs)| (*seen, GroupReaders::Slice(derivs.as_slice()))),
        )
    }

    fn iter(&self) -> impl Iterator<Item = (Fingerprint, DerivIdx)> + '_ {
        self.groups()
            .flat_map(|(seen, derivs)| derivs.iter().map(move |deriv| (seen, deriv)))
    }

    /// The heap bytes of the group list and of the reader lists.
    fn heap_bytes(&self) -> (usize, usize) {
        let list = |derivs: &Vec<DerivIdx>| derivs.capacity() * std::mem::size_of::<DerivIdx>();
        match self {
            Self::None | Self::One(..) => (0, 0),
            Self::Group(group) => (0, group.heap_bytes()),
            Self::Long(group) => (0, group.heap_bytes()),
            Self::Groups(groups) => (
                std::mem::size_of::<Vec<(Fingerprint, Vec<DerivIdx>)>>()
                    + groups.capacity() * std::mem::size_of::<(Fingerprint, Vec<DerivIdx>)>(),
                groups.iter().map(|(_, derivs)| list(derivs)).sum(),
            ),
        }
    }

    /// Drops emptied groups, and keeps what is left in the smallest form.
    fn collapse(&mut self) {
        let Self::Groups(groups) = self else {
            return;
        };
        groups.retain(|(_, derivs)| !derivs.is_empty());
        if groups.len() > 1 {
            return;
        }
        *self = match groups.pop() {
            None => Self::None,
            Some((seen, derivs)) => Self::of_one_group(seen, &derivs),
        };
    }
}

/// Fills `merged` with the sorted `reads`, each source of `moves` (sorted by
/// source) replaced by its target, sorted and without repeats, reusing the
/// caller's scratch buffers.
fn rename_slots_into(
    reads: DeltaVarintIter<'_>,
    moves: &[(KeyIdx, KeyIdx)],
    kept: &mut Vec<KeyIdx>,
    renamed: &mut Vec<KeyIdx>,
    merged: &mut Vec<KeyIdx>,
) {
    kept.clear();
    renamed.clear();
    merged.clear();
    let mut next = 0;
    for read in reads {
        while next < moves.len() && moves[next].0 < read {
            next += 1;
        }
        match moves.get(next) {
            Some(&(source, target)) if source == read => renamed.push(target),
            _ => kept.push(read),
        }
    }
    renamed.sort_unstable();
    renamed.dedup();
    merged.reserve(kept.len() + renamed.len());
    let (mut kept_at, mut renamed_at) = (0, 0);
    while kept_at < kept.len() && renamed_at < renamed.len() {
        if kept[kept_at] < renamed[renamed_at] {
            merged.push(kept[kept_at]);
            kept_at += 1;
        } else if kept[kept_at] > renamed[renamed_at] {
            merged.push(renamed[renamed_at]);
            renamed_at += 1;
        } else {
            merged.push(kept[kept_at]);
            kept_at += 1;
            renamed_at += 1;
        }
    }
    merged.extend_from_slice(&kept[kept_at..]);
    merged.extend_from_slice(&renamed[renamed_at..]);
}

/// The sorted `reads` with each source of `moves`, sorted by source, replaced
/// by its target, sorted and without repeats.
fn renamed_slots(reads: DeltaVarintIter<'_>, moves: &[(KeyIdx, KeyIdx)]) -> Box<[KeyIdx]> {
    let mut kept = Vec::with_capacity(reads.known_len().unwrap_or(0));
    let mut renamed = Vec::with_capacity(moves.len());
    let mut merged = Vec::new();
    rename_slots_into(reads, moves, &mut kept, &mut renamed, &mut merged);
    merged.into_boxed_slice()
}

/// Makes room in `derivs` for `more` readers, growing it by half at least:
/// the spare room a doubling leaves is kept across millions of keys.
fn reserve_readers(derivs: &mut Vec<DerivIdx>, more: usize) {
    if derivs.capacity() - derivs.len() < more {
        derivs.reserve_exact(more.max(derivs.len() / 2).max(4));
    }
}

/// Removes `deriv` from the sorted `derivs`, if there.
fn take_from(derivs: &mut Vec<DerivIdx>, deriv: DerivIdx) {
    if let Ok(index) = derivs.binary_search(&deriv) {
        derivs.remove(index);
    }
}

/// Removes the sorted `gone` from the sorted `derivs`, moving each kept run
/// once.
fn remove_sorted(derivs: &mut Vec<DerivIdx>, gone: &[DerivIdx]) {
    let (mut read, mut write) = (0, 0);
    for deriv in gone {
        let Ok(found) = derivs[read..].binary_search(deriv) else {
            continue;
        };
        let at = read + found;
        derivs.copy_within(read..at, write);
        write += at - read;
        read = at + 1;
    }
    let len = derivs.len();
    derivs.copy_within(read..len, write);
    derivs.truncate(write + len - read);
}

/// Inserts the sorted `new`, none of them in it, into the sorted `derivs`,
/// moving each existing run once.
fn insert_sorted(derivs: &mut Vec<DerivIdx>, new: &[DerivIdx]) {
    reserve_readers(derivs, new.len());
    let mut read_end = derivs.len();
    derivs.resize(read_end + new.len(), 0);
    let mut write_end = derivs.len();
    for deriv in new.iter().rev() {
        let at = derivs[..read_end].partition_point(|existing| existing < deriv);
        let run = read_end - at;
        derivs.copy_within(at..read_end, write_end - run);
        write_end -= run + 1;
        derivs[write_end] = *deriv;
        read_end = at;
    }
}

/// The hash [`ReaderGraph::deriv_slots`] files `id` under.
fn deriv_hash(id: &DerivationId) -> u64 {
    use std::hash::BuildHasher;
    rustc_hash::FxBuildHasher.hash_one(id)
}

#[derive(Debug, Clone)]
struct DerivSlot {
    id: DerivationId,
    record: Option<Record>,
}

const _: () = assert!(std::mem::size_of::<DerivSlot>() == 32);

/// Fact keys interned to slots. While the engine evaluates a group, the table
/// is lent to the recording thread so a read is interned where it is made.
#[derive(Debug, Clone)]
pub struct KeyTable {
    /// Each live slot, found by its key's hash: the key itself is kept only
    /// in its slot.
    key_slots: KeyIndex,
    keys: Paged<KeySlot>,
    /// Per-slot first producer ([`NO_PRODUCER`]: none) in the low 29 bits
    /// under [`MORE_PRODUCERS`], [`WINDOWED`] and [`HELD`].
    marks: Paged<u32>,
    /// Ephemeral log/write stamps for `keys`, allocated lazily per page and
    /// freed once reanalysis settles.
    stamps: StampPages,
    /// Ephemeral cached fingerprints for `keys`, allocated lazily per 1024-slot
    /// page and freed once diagnostics go idle.
    fp_cache: FingerprintPages,
    fp_cache_enabled: bool,
    free_keys: Vec<KeyIdx>,
    retirement: Option<Arc<AtomicBool>>,
    retirement_started: u64,
    retired: Vec<KeyIdx>,
    /// The keys read out of each base key ([`FactKey::base`]).
    derived: FxHashMap<KeyIdx, DerivedKeys>,
    /// The producers of a key past the one its slot keeps: few keys have more
    /// than one.
    more_producers: FxHashMap<KeyIdx, SmallSlots>,
    /// The stamp of the latest write or release of a live slot.
    last_written: u64,
    /// The keys an evaluation took away to compute again, each with the stamp
    /// it was written at before; see [`Self::open_window`].
    windows: FxHashMap<KeyIdx, u64>,
    /// The keys a cleared loop took away until it settles again, each with the
    /// stamp it was written at before; see [`Self::hold_window`].
    held: FxHashMap<KeyIdx, u64>,
    /// The live slots of the keys naming each file's positions, built by the
    /// first edit that renames keys and kept from then on.
    positional: Option<FxHashMap<FileId, Vec<KeyIdx>>>,
}

/// A key without a slot whose base was looked up ahead of interning it.
#[derive(Debug)]
pub(crate) struct NewKey {
    key: HashedKey,
    base: KeyBase,
}

/// The base of a [`NewKey`].
#[derive(Debug)]
enum KeyBase {
    None,
    Filed(KeyIdx),
    New(HashedKey),
}

/// A slot for a new key: a freed one, or one more of `keys` and `marks`.
fn take_slot(
    free_keys: &mut Vec<KeyIdx>,
    keys: &mut Paged<KeySlot>,
    marks: &mut Paged<u32>,
) -> KeyIdx {
    match free_keys.pop() {
        Some(slot) => {
            marks[slot as usize] = NO_PRODUCER;
            slot
        }
        None => {
            let slot =
                KeyIdx::try_from(keys.push(KeySlot::default())).expect("fewer than 2^32 fact keys");
            marks.push(NO_PRODUCER);
            slot
        }
    }
}

impl Default for KeyTable {
    fn default() -> Self {
        Self {
            key_slots: KeyIndex::default(),
            keys: Paged::default(),
            marks: Paged::default(),
            stamps: StampPages::default(),
            fp_cache: FingerprintPages::default(),
            fp_cache_enabled: true,
            free_keys: Vec::new(),
            retirement: None,
            retirement_started: 0,
            retired: Vec::new(),
            derived: FxHashMap::default(),
            more_producers: FxHashMap::default(),
            last_written: 0,
            windows: FxHashMap::default(),
            held: FxHashMap::default(),
            positional: None,
        }
    }
}

impl KeySlot {
    /// The half of its key's hash the slot is filed under.
    fn filed_half(&self) -> u32 {
        self.key
            .as_ref()
            .map_or(0, |key| HashedKey::hash_fact(key) as u32)
    }
}

/// Whether what a memo read still holds; see [`KeyTable::written_since`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Freshness {
    Unwritten,
    /// Only keys an evaluation is computing again were written since: the
    /// memo holds again if they come back as they were.
    Recomputing,
    Written,
}

impl Freshness {
    pub(super) fn and(self, other: Self) -> Self {
        Self::combine([self, other])
    }

    /// What a set of reads says together.
    pub(super) fn combine(reads: impl IntoIterator<Item = Self>) -> Self {
        let mut combined = Self::Unwritten;
        for read in reads {
            match read {
                Self::Written => return Self::Written,
                Self::Recomputing => combined = Self::Recomputing,
                Self::Unwritten => {}
            }
        }
        combined
    }
}

/// The keys read out of one base key, and the base's fingerprint when their
/// readers were last checked, told apart by the edit it came after
/// ([`UNCHECKED`]: never).
#[derive(Debug)]
struct DerivedKeys {
    slots: SmallSlots,
    checked_at: AtomicU64,
}

const UNCHECKED: Fingerprint = Fingerprint::MAX;

impl Default for DerivedKeys {
    fn default() -> Self {
        Self {
            slots: SmallSlots::Empty,
            checked_at: AtomicU64::new(UNCHECKED),
        }
    }
}

impl Clone for DerivedKeys {
    fn clone(&self) -> Self {
        Self {
            slots: self.slots.clone(),
            checked_at: AtomicU64::new(self.checked_at.load(Ordering::Relaxed)),
        }
    }
}

impl KeyTable {
    pub(crate) fn quarantine_releases(&mut self) -> super::ReleaseQuarantine {
        self.collect_retired();
        assert!(self.retirement.is_none(), "overlapping release quarantines");
        let active = Arc::new(AtomicBool::new(true));
        self.retirement = Some(Arc::clone(&active));
        self.retirement_started = super::new_stamp();
        super::ReleaseQuarantine::new(active, self.retirement_started)
    }

    pub(super) fn finish_quarantine(&mut self, active: &Arc<AtomicBool>) {
        assert!(
            self.retirement
                .as_ref()
                .is_some_and(|owned| Arc::ptr_eq(owned, active))
        );
        active.store(false, Ordering::Release);
        self.collect_retired();
    }

    pub(super) fn quarantines(&self, stamp: u64) -> bool {
        stamp > self.retirement_started
            && self
                .retirement
                .as_ref()
                .is_some_and(|active| active.load(Ordering::Acquire))
    }

    pub(super) fn quarantine_started(&self) -> Option<u64> {
        self.retirement
            .as_ref()
            .filter(|active| active.load(Ordering::Acquire))
            .map(|_| self.retirement_started)
    }

    fn collect_retired(&mut self) {
        if self
            .retirement
            .as_ref()
            .is_some_and(|active| !active.load(Ordering::Acquire))
        {
            self.retirement = None;
            self.retirement_started = 0;
            self.free_keys.append(&mut self.retired);
        }
    }

    fn retire(&mut self, slot: KeyIdx) {
        self.collect_retired();
        if self.retirement.is_some() {
            self.retired.push(slot);
        } else {
            self.free_keys.push(slot);
        }
    }

    pub(super) fn live_key(&self, slot: KeyIdx) -> Option<&FactKey> {
        self.keys.get(slot as usize)?.key.as_ref()
    }

    pub(super) fn matching_slot(
        &self,
        slot: KeyIdx,
        matches: impl FnOnce(&FactKey) -> bool,
    ) -> Option<KeyIdx> {
        let entry = self.keys.get(slot as usize)?;
        entry.key.as_ref().filter(|key| matches(key)).map(|_| slot)
    }

    /// The slot `key` is interned to.
    pub(super) fn find(&self, key: &HashedKey) -> Option<KeyIdx> {
        self.find_hashed(key.key(), key.hash() as u32)
    }

    /// The slot of `key`, whose hash has `half` as its low half.
    fn find_hashed(&self, key: &FactKey, half: u32) -> Option<KeyIdx> {
        self.key_slots.find(half, |slot| {
            self.keys[slot as usize].key.as_ref() == Some(key)
        })
    }

    /// Unfiles the live `slot`, whose key is `key`, deferring positional list
    /// pruning to [`Self::flush_removed_positional`].
    fn unfile(&mut self, key: &FactKey, slot: KeyIdx, dirty_positional: &mut FxHashSet<FileId>) {
        self.key_slots
            .remove(HashedKey::hash_fact(key) as u32, slot);
        if self.positional.is_some() {
            dirty_positional.extend(positional_files(key));
        }
    }

    /// Prunes every retired slot from the positional lists of `dirty` in one
    /// linear pass per file.
    fn flush_removed_positional(&mut self, dirty: FxHashSet<FileId>) {
        if dirty.is_empty() {
            return;
        }
        let Some(positional) = &mut self.positional else {
            return;
        };
        for file_id in dirty {
            let Some(slots) = positional.get_mut(&file_id) else {
                continue;
            };
            slots.retain(|&slot| self.keys[slot as usize].key.is_some());
            if slots.is_empty() {
                positional.remove(&file_id);
            }
        }
    }

    /// The live slots of the keys naming a position in one of `files`, in
    /// slot order.
    fn positional_slots(&mut self, files: &FxHashSet<FileId>) -> Vec<KeyIdx> {
        use rayon::prelude::*;
        let keys = &self.keys;
        let positional = self.positional.get_or_insert_with(|| {
            crate::profile::phase("reader graph: positional index", || build_positional(keys))
        });
        if files.len() == 1 {
            let file_id = files.iter().next().expect("single file");
            let Some(slots) = positional.get_mut(file_id) else {
                return Vec::new();
            };
            slots.par_sort_unstable();
            slots.dedup();
            return slots.clone();
        }
        let mut slots = files
            .iter()
            .filter_map(|file_id| positional.get(file_id))
            .flatten()
            .copied()
            .collect::<Vec<_>>();
        slots.par_sort_unstable();
        slots.dedup();
        slots
    }

    #[inline]
    fn slot_producer(&self, slot: KeyIdx) -> DerivIdx {
        self.marks[slot as usize] & NO_PRODUCER
    }

    #[inline]
    fn set_slot_producer(&mut self, slot: KeyIdx, deriv: DerivIdx) {
        let m = &mut self.marks[slot as usize];
        *m = (*m & !NO_PRODUCER) | deriv;
    }

    #[inline]
    fn slot_marked(&self, slot: KeyIdx, mark: u32) -> bool {
        (self.marks[slot as usize] & mark) != 0
    }

    #[inline]
    fn set_slot_mark(&mut self, slot: KeyIdx, mark: u32, on: bool) {
        let m = &mut self.marks[slot as usize];
        if on {
            *m |= mark;
        } else {
            *m &= !mark;
        }
    }

    /// Interns `key`. A new slot counts as written at stamp `now`: older
    /// memos cannot have read the key it now names.
    fn intern(&mut self, key: HashedKey, now: u64) -> KeyIdx {
        self.intern_created(key, now).0
    }

    /// [`Self::intern`], and for a slot it created, the slot of the key's
    /// base.
    fn intern_created(&mut self, key: HashedKey, now: u64) -> (KeyIdx, Option<Option<KeyIdx>>) {
        self.intern_under(key, now, |key| match key.base() {
            Some(base) => KeyBase::New(HashedKey::new(base)),
            None => KeyBase::None,
        })
    }

    /// `key`, which has no slot, with its base looked up.
    pub(super) fn new_key(&self, key: HashedKey) -> NewKey {
        let base = match key.base().map(HashedKey::new) {
            Some(base) => self
                .find(&base)
                .map_or_else(|| KeyBase::New(base), KeyBase::Filed),
            None => KeyBase::None,
        };
        NewKey { key, base }
    }

    /// [`Self::intern_created`] for a key looked up since a slot was last
    /// released.
    fn intern_new(&mut self, key: NewKey, now: u64) -> (KeyIdx, Option<Option<KeyIdx>>) {
        let NewKey { key, base } = key;
        self.intern_under(key, now, |_| base)
    }

    /// Interns `key` at `now`, taking its base from `base` if it has no slot.
    fn intern_under(
        &mut self,
        key: HashedKey,
        now: u64,
        base: impl FnOnce(&FactKey) -> KeyBase,
    ) -> (KeyIdx, Option<Option<KeyIdx>>) {
        self.collect_retired();
        if let Some(slot) = self.find(&key) {
            return (slot, None);
        }
        let Self {
            key_slots,
            keys,
            marks,
            free_keys,
            ..
        } = self;
        let slot = take_slot(free_keys, keys, marks);
        key_slots.insert(key.hash() as u32, slot, |slot| {
            keys[slot as usize].filed_half()
        });
        let base = base(key.key());
        self.start_slot(slot, key, now);
        let base = match base {
            KeyBase::None => None,
            KeyBase::Filed(base) => Some(base),
            KeyBase::New(base) => Some(self.intern_created(base, now).0),
        };
        if let Some(base) = base {
            self.derive(base, slot);
        }
        (slot, Some(base))
    }

    /// Has the new `slot` hold `key`, written at `now`.
    fn start_slot(&mut self, slot: KeyIdx, key: HashedKey, now: u64) {
        if let Some(positional) = &mut self.positional {
            for file_id in positional_files(&key) {
                let slots = positional.entry(file_id).or_default();
                if slots.last() != Some(&slot) {
                    slots.push(slot);
                }
            }
        }
        self.keys[slot as usize].key = Some(key.key);
        self.stamps.restart(slot, now);
        if self.fp_cache_enabled {
            self.fp_cache.ensure_len(self.keys.len());
            if let Some(fp) = self.fp_cache.get_existing(slot as usize) {
                fp.forget();
            }
        }
    }

    /// Notes that the key of `slot` is read out of that of `base`.
    fn derive(&mut self, base: KeyIdx, slot: KeyIdx) {
        debug_assert!(self.key(base).is_base(), "keys are read out of base keys");
        self.derived.entry(base).or_default().slots.push(slot);
    }

    /// [`Self::intern_new`] of each of `keys` in order, looked up on worker
    /// threads when there are many. Returns their slots.
    fn intern_all_new(&mut self, mut keys: Vec<NewKey>, now: u64) -> Vec<KeyIdx> {
        if keys.len() < PARALLEL_INTERN || rayon::current_num_threads() == 1 {
            return keys
                .into_iter()
                .map(|key| self.intern_new(key, now).0)
                .collect();
        }
        self.collect_retired();
        for key in &mut keys {
            key.base = match std::mem::replace(&mut key.base, KeyBase::None) {
                KeyBase::New(base) => KeyBase::Filed(self.intern_created(base, now).0),
                base => base,
            };
        }
        let halves = keys
            .iter()
            .map(|key| key.key.hash() as u32)
            .collect::<Vec<_>>();
        let filed = &self.keys;
        let filed_halves = self.key_slots.may_grow(&halves).then(|| {
            crate::par::map_ref(filed.pages(), 1, |page| {
                page.iter().map(KeySlot::filed_half).collect::<Vec<_>>()
            })
        });
        let claims = self.key_slots.claim(
            &halves,
            |slot, at| filed[slot as usize].key.as_ref() == Some(keys[at].key.key()),
            |one, other| keys[one].key.key() == keys[other].key.key(),
            |slot| match &filed_halves {
                Some(halves) => halves[slot as usize / PAGE][slot as usize % PAGE],
                None => filed[slot as usize].filed_half(),
            },
        );
        drop(filed_halves);
        let mut slots = Vec::with_capacity(keys.len());
        let mut derived = Vec::new();
        for (at, NewKey { key, base }) in keys.into_iter().enumerate() {
            slots.push(match claims.claimed(at) {
                Claimed::Slot(slot) => slot,
                Claimed::Same(first) => slots[first],
                Claimed::First => {
                    let slot = take_slot(&mut self.free_keys, &mut self.keys, &mut self.marks);
                    self.start_slot(slot, key, now);
                    if let KeyBase::Filed(base) = base {
                        derived.push((base, slot));
                    }
                    slot
                }
            });
        }
        let Self {
            key_slots,
            derived: by_base,
            ..
        } = self;
        rayon::join(
            || key_slots.settle(claims, &halves, &slots),
            || {
                for (base, slot) in derived {
                    by_base.entry(base).or_default().slots.push(slot);
                }
            },
        );
        slots
    }

    pub(super) fn key(&self, slot: KeyIdx) -> &FactKey {
        self.keys[slot as usize]
            .key
            .as_ref()
            .expect("a referenced key slot is live")
    }

    pub(super) fn is_query(&self, slot: KeyIdx) -> bool {
        self.keys[slot as usize].is_query()
    }

    pub(super) fn intern_read(&mut self, key: HashedKey, now: u64) -> KeyIdx {
        self.intern(key, now)
    }

    /// [`Self::intern_worker_read`] of each of `keys`, in order.
    pub(crate) fn intern_worker_reads(&mut self, keys: Vec<NewKey>) -> Vec<KeyIdx> {
        if self.windows.is_empty() && self.held.is_empty() {
            return self.intern_all_new(keys, self.retirement_started);
        }
        keys.into_iter()
            .map(|key| self.intern_worker_read(key))
            .collect()
    }

    /// Interns a key a worker read that its snapshot lacked: created when the
    /// release epoch began, whichever evaluation of the epoch publishes it first.
    pub(super) fn intern_worker_read(&mut self, key: NewKey) -> KeyIdx {
        let (slot, created) = self.intern_new(key, self.retirement_started);
        if self.windows.is_empty() && self.held.is_empty() {
            return slot;
        }
        let mut base_slot = match created {
            Some(None) => return slot,
            Some(Some(base_slot)) => base_slot,
            None => {
                let Some(base_slot) = self
                    .key(slot)
                    .base()
                    .and_then(|base| self.find(&HashedKey::new(base)))
                else {
                    return slot;
                };
                base_slot
            }
        };
        loop {
            let windowed = self.windowed(base_slot);
            let held = self.held(base_slot);
            let written = self.written_of(slot);
            if windowed {
                self.windows.entry(slot).or_insert(written);
                self.set_slot_mark(slot, WINDOWED, true);
            }
            if held {
                self.held.entry(slot).or_insert(written);
                self.set_slot_mark(slot, HELD, true);
            }
            let Some(base) = self.key(base_slot).base() else {
                return slot;
            };
            base_slot = self
                .find(&HashedKey::new(base))
                .expect("interning a key interns its bases");
        }
    }

    #[inline]
    fn stamp_of(&self, slot: KeyIdx) -> u64 {
        self.stamps.logged(slot)
    }

    #[inline]
    fn written_of(&self, slot: KeyIdx) -> u64 {
        self.stamps.written(slot)
    }

    #[inline]
    fn ensure_fp_cache(&mut self) {
        self.fp_cache_enabled = true;
        self.fp_cache.ensure_len(self.keys.len());
    }

    /// Marks `key` written at stamp `now`, if anything ever read it, and every
    /// key read out of it.
    pub(super) fn mark_written(&mut self, key: &HashedKey, now: u64) {
        if let Some(slot) = self.find(key) {
            self.last_written = self.last_written.max(now);
            self.stamps.set_written(slot, now);
            for derived in self
                .derived
                .get(&slot)
                .into_iter()
                .flat_map(|d| d.slots.as_slice())
            {
                self.stamps.set_written(*derived, now);
            }
        }
    }

    /// Whether `key` was logged at or after stamp `since`, marking it —
    /// and every key read out of it — written at `now` as [`Self::mark_written`].
    pub(super) fn mark_written_logged(&mut self, key: &HashedKey, since: u64, now: u64) -> bool {
        let Some(slot) = self.find(key) else {
            return false;
        };
        let logged = self.stamp_of(slot) >= since;
        self.last_written = self.last_written.max(now);
        self.stamps.set_written(slot, now);
        for derived in self
            .derived
            .get(&slot)
            .into_iter()
            .flat_map(|d| d.slots.as_slice())
        {
            self.stamps.set_written(*derived, now);
        }
        logged
    }

    /// Marks each of `slots` written at stamp `now`, a page of slots at a
    /// time on worker threads.
    fn mark_slots_written(&mut self, slots: &mut [KeyIdx], now: u64) {
        use rayon::prelude::*;
        if slots.is_empty() {
            return;
        }
        self.last_written = self.last_written.max(now);
        slots.par_sort_unstable();
        self.stamps.set_all_written(slots, now);
    }

    /// Marks `key`, and every key read out of it, written at stamp `now` by an
    /// evaluation that computes it again: a memo that read it before then
    /// holds again if [`Self::close_windows`] finds it came back unchanged,
    /// and nothing read from it until then is shared.
    pub(super) fn open_window(&mut self, key: &HashedKey, now: u64) {
        let Some(slot) = self.find(key) else {
            return;
        };
        self.last_written = self.last_written.max(now);
        let derived = self
            .derived
            .get(&slot)
            .into_iter()
            .flat_map(|d| d.slots.as_slice());
        for slot in std::iter::once(&slot).chain(derived) {
            let written = self.stamps.written(*slot);
            self.windows.entry(*slot).or_insert(written);
            self.stamps.set_written(*slot, now);
            self.marks[*slot as usize] |= WINDOWED;
        }
    }

    /// Closes every window: a key `unchanged` accepts, and each key read out
    /// of it, is written as it was before its window opened.
    pub(super) fn close_windows(&mut self, unchanged: impl Fn(&HashedKey) -> bool) {
        let windows = std::mem::take(&mut self.windows);
        for (slot, before) in &windows {
            self.marks[*slot as usize] &= !WINDOWED;
            let Some(key) = self.keys[*slot as usize].key.as_ref() else {
                continue;
            };
            if key.base().is_some() || !unchanged(&HashedKey::new(key.clone())) {
                continue;
            }
            self.stamps.set_written(*slot, *before);
            let derived = self
                .derived
                .get(slot)
                .into_iter()
                .flat_map(|d| d.slots.as_slice());
            for derived in derived {
                if let Some(before) = windows.get(derived) {
                    self.stamps.set_written(*derived, *before);
                }
            }
        }
    }

    /// [`Self::open_window`] for a loop of statements cleared to settle again
    /// from nothing: the window stays open across the evaluations that settle
    /// it, until [`Self::release_held`].
    pub(super) fn hold_window(&mut self, key: &HashedKey, now: u64) {
        let Some(slot) = self.find(key) else {
            return;
        };
        self.last_written = self.last_written.max(now);
        let derived = self
            .derived
            .get(&slot)
            .into_iter()
            .flat_map(|d| d.slots.as_slice());
        for slot in std::iter::once(&slot).chain(derived) {
            let written = self.stamps.written(*slot);
            self.held.entry(*slot).or_insert(written);
            self.stamps.set_written(*slot, now);
            self.marks[*slot as usize] |= HELD;
        }
    }

    /// Closes every held window: a key `unchanged` accepts, and each key read
    /// out of it, is written as it was before its window opened.
    pub(super) fn release_held(&mut self, unchanged: impl Fn(&HashedKey) -> bool) {
        let held = std::mem::take(&mut self.held);
        for (slot, before) in &held {
            self.marks[*slot as usize] &= !HELD;
            let Some(key) = self.keys[*slot as usize].key.as_ref() else {
                continue;
            };
            if key.base().is_some() || !unchanged(&HashedKey::new(key.clone())) {
                continue;
            }
            self.stamps.set_written(*slot, *before);
            let derived = self
                .derived
                .get(slot)
                .into_iter()
                .flat_map(|d| d.slots.as_slice());
            for derived in derived {
                if let Some(before) = held.get(derived) {
                    self.stamps.set_written(*derived, *before);
                }
            }
        }
    }

    /// Whether no record reads or produces the key in `slot` and no key is
    /// read out of it.
    fn unreferenced(&self, slot: KeyIdx) -> bool {
        self.unreferenced_after(slot, &FxHashMap::default())
    }

    /// [`Self::unreferenced`] with the derived keys `freed_from` counts freed
    /// out of each base already gone from the base's list.
    fn unreferenced_after(&self, slot: KeyIdx, freed_from: &FxHashMap<KeyIdx, usize>) -> bool {
        let entry = &self.keys[slot as usize];
        entry.readers.is_empty()
            && self.slot_producer(slot) == NO_PRODUCER
            && self
                .derived
                .get(&slot)
                .is_none_or(|derived| freed_from.get(&slot) == Some(&derived.slots.len()))
    }

    /// Drops the freed slots from the derived keys of each of `bases`, and
    /// the list of one left empty.
    fn drop_freed_derived(&mut self, bases: impl Iterator<Item = KeyIdx>) {
        for base in bases {
            let Some(derived) = self.derived.get_mut(&base) else {
                continue;
            };
            derived
                .slots
                .retain(|slot| self.keys[slot as usize].key.is_some());
            if derived.slots.is_empty() {
                self.derived.remove(&base);
            }
        }
    }

    fn add_producer(&mut self, slot: KeyIdx, deriv: DerivIdx) {
        if self.slot_producer(slot) == NO_PRODUCER {
            self.set_slot_producer(slot, deriv);
        } else {
            self.set_slot_mark(slot, MORE_PRODUCERS, true);
            self.more_producers.entry(slot).or_default().push(deriv);
        }
    }

    fn remove_producer(&mut self, slot: KeyIdx, deriv: DerivIdx) {
        if !self.slot_marked(slot, MORE_PRODUCERS) {
            if self.slot_producer(slot) == deriv {
                self.set_slot_producer(slot, NO_PRODUCER);
            }
            return;
        }
        let is_primary = self.slot_producer(slot) == deriv;
        let more = self
            .more_producers
            .get_mut(&slot)
            .expect("a slot marked with more producers has them");
        let replacement = if is_primary {
            Some(more.pop().expect("more producers are never empty"))
        } else {
            more.remove_value(deriv);
            None
        };
        let empty = more.is_empty();
        if let Some(replacement) = replacement {
            self.set_slot_producer(slot, replacement);
        }
        if empty {
            self.set_slot_mark(slot, MORE_PRODUCERS, false);
            self.more_producers.remove(&slot);
        }
    }

    fn producers(&self, slot: KeyIdx) -> impl Iterator<Item = DerivIdx> + '_ {
        let producer = self.slot_producer(slot);
        let more = self
            .slot_marked(slot, MORE_PRODUCERS)
            .then(|| self.more_producers.get(&slot))
            .flatten()
            .map_or(&[][..], SmallSlots::as_slice);
        (producer != NO_PRODUCER)
            .then_some(producer)
            .into_iter()
            .chain(more.iter().copied())
    }

    /// The slots of the keys read out of `slot`'s key.
    pub(super) fn derived_slots(&self, slot: KeyIdx) -> &[KeyIdx] {
        self.derived
            .get(&slot)
            .map_or(&[], |derived| derived.slots.as_slice())
    }

    /// [`Self::derived_slots`] of the `slot` that holds `key`, looked up only
    /// for a key others are read out of.
    pub(super) fn derived_slots_of(&self, slot: KeyIdx, key: &FactKey) -> &[KeyIdx] {
        if key.is_base() {
            self.derived_slots(slot)
        } else {
            &[]
        }
    }

    /// Whether `slot`'s value is being computed again.
    pub(super) fn windowed(&self, slot: KeyIdx) -> bool {
        self.slot_marked(slot, WINDOWED)
    }

    pub(super) fn held(&self, slot: KeyIdx) -> bool {
        self.slot_marked(slot, HELD)
    }

    /// Whether a read of `slot` sees a value only the evaluation reading it
    /// can rely on: one being computed again, or one a cleared loop holds
    /// until it settles.
    pub(super) fn taints(&self, slot: KeyIdx) -> bool {
        self.slot_marked(slot, WINDOWED | HELD)
    }

    pub(super) fn has_any_tainted(&self) -> bool {
        !self.windows.is_empty() || !self.held.is_empty()
    }

    pub(super) fn has_any_windowed(&self) -> bool {
        !self.windows.is_empty()
    }

    /// Whether a slot was written or released after stamp `stamp`.
    pub(super) fn written_after(&self, stamp: u64) -> bool {
        self.last_written > stamp
    }

    /// The stamp of the latest write or release of a live slot.
    pub(super) fn last_written(&self) -> u64 {
        self.last_written
    }

    /// Whether any of `slots` was written after stamp `since`.
    pub(super) fn written_since(&self, slots: &[KeyIdx], since: u64) -> Freshness {
        let mut freshness = Freshness::Unwritten;
        for slot in slots {
            if self.keys.get(*slot as usize).is_none() {
                return Freshness::Written;
            }
            if self.written_of(*slot) <= since {
                continue;
            }
            match self.held.get(slot).or_else(|| self.windows.get(slot)) {
                Some(before) if *before <= since => freshness = Freshness::Recomputing,
                _ => return Freshness::Written,
            }
        }
        freshness
    }

    /// The stamp `slot` was last logged under.
    pub(super) fn log_stamp(&self, slot: KeyIdx) -> u64 {
        self.stamp_of(slot)
    }

    /// Puts back the log stamp a nested evaluation overwrote.
    pub(super) fn restore_log_stamp(&mut self, slot: KeyIdx, stamp: u64) {
        if stamp != 0 {
            self.stamps.set_logged(slot, stamp);
        } else {
            self.stamps.forget_logged(slot);
        }
    }

    /// Whether a read of `slot` goes into a log whose innermost open frame
    /// began at stamp `frame`: `None` if it was logged since, else whether
    /// this is its first log since the evaluation began at stamp
    /// `evaluation`. Marks it logged at `frame`, and answers whether the key
    /// is a query.
    pub(super) fn log(
        &mut self,
        slot: KeyIdx,
        frame: u64,
        evaluation: u64,
    ) -> (Option<bool>, bool) {
        let is_query = self.keys[slot as usize].is_query();
        let logged = self.stamps.log(slot, frame);
        (logged.map(|before| before < evaluation), is_query)
    }
}

/// The slots to release from which [`ReaderGraph::release_keys`] checks them
/// on worker threads.
const PARALLEL_RELEASE: usize = 1 << 12;

/// The new keys from which [`KeyTable::intern_all_new`] looks them up on
/// worker threads.
const PARALLEL_INTERN: usize = 1 << 12;

/// What [`ReaderGraph::apply_edits`] did to the recorded reads.
#[derive(Debug, Default)]
pub struct AppliedEdits {
    /// The readers of keys the edits destroyed.
    pub lost: Vec<DerivationId>,
    /// The keys whose reads moved, each read still holding the fingerprint
    /// it saw before the edits.
    pub moved: Vec<HashedKey>,
    pub lost_owners: Vec<FileId>,
}

/// A source layer's record for [`ReaderGraph::replace_batch`].
pub(crate) struct SourceRecord<'a> {
    pub(crate) id: DerivationId,
    pub(crate) reads: Vec<(HashedKey, Fingerprint)>,
    pub(crate) outputs: &'a [HashedKey],
    /// Outputs already taken out of `outputs`; see
    /// [`super::Evaluation::take_own_source_outputs`].
    pub(crate) own: Vec<u32>,
}

/// The reader graph: for every derivation the facts its last evaluation read
/// (with the fingerprint it saw) and the facts it produced, plus the reverse
/// edges from a fact to its readers and producers.
///
/// Keys and derivations are interned to slots, so recording an evaluation
/// again diffs two sorted slot lists and only the edges that changed touch a
/// map. A slot nothing refers to any more is freed for reuse.
#[derive(Debug, Clone, Default)]
pub struct ReaderGraph {
    table: KeyTable,
    /// Each derivation's slot, found by its id's hash: the id itself is kept
    /// only in its slot.
    deriv_slots: SlotTable,
    derivations: Paged<DerivSlot>,
    free_derivations: Vec<DerivIdx>,
    by_file: FxHashMap<FileId, Vec<DerivIdx>>,
    /// The hashes of the keys each file's source layer writes in its own file,
    /// sorted. They are no outputs of its record: only re-analysing the file
    /// replaces them, and that writes all of them.
    own_source_outputs: FxHashMap<FileId, (DerivationId, Arc<[u32]>)>,
    /// Derivations that produce keys owned by another file, by that file,
    /// with how many such keys each produces. Removing the file's facts
    /// removes their outputs too, so they must run again when it is
    /// re-analysed.
    foreign_producers: FxHashMap<FileId, FxHashMap<DerivIdx, u32>>,
    /// Slots [`Self::file_viewed_part`] left unreferenced, kept until every
    /// viewed record naming the graph as it stood is filed.
    held_releases: Vec<KeyIdx>,
    file_fact_revisions: FxHashMap<FileId, u64>,
    next_file_fact_revision: u64,
    /// For each file with filed diagnostics, the parts that made each read
    /// their record holds, if they were told apart.
    diagnosed_parts: FxHashMap<FileId, Option<Arc<ReadParts>>>,
    /// The parts of filed diagnostics that read a fact of their own file that
    /// moved since.
    moved_own: FxHashMap<FileId, Parts>,
    /// The parts of filed diagnostics that read a fact of another file that a
    /// re-analysis since left holding another value.
    moved_foreign: FxHashMap<FileId, Parts>,
    /// How many keys there were when [`Self::pack`] last ran.
    packed_keys: usize,
    /// The derivations that settle with a loop, and whether each ran since
    /// the loop was last cleared; see [`Self::restart_loops`].
    loop_members: FxHashMap<DerivIdx, LoopMember>,
    last_loop: u32,
    /// The reads their records keep that their last run did not make.
    kept_reads: FxHashMap<DerivIdx, KeptOnLoop>,
    /// Those of `kept_reads` that ran since [`Self::take_kept_reads`].
    kept_since: Vec<DerivIdx>,
    /// Counts each time loops were cleared, an edit was taken in, every read
    /// was found to follow the edits and a re-analysis settled, which orders
    /// them among the runs.
    clears: u32,
    /// `clears` as each derivation last ran.
    ran_at: Paged<u32>,
    /// `clears` once a re-analysis last settled.
    settled_at: u32,
    /// `clears` as each edit a re-analysis has yet to settle was taken in.
    edits_at: Vec<u32>,
    /// `clears` as a derivation that did not run since was found to read what
    /// it would read now.
    followed_at: SparsePaged<u32>,
    /// `clears` as every read last followed the edits.
    all_followed_at: u32,
    /// By derivation, the loop members that read, since their loops were last
    /// cleared, what it wrote since then and writes no more.
    past_readers: FxHashMap<DerivIdx, Vec<DerivIdx>>,
    /// `past_readers` the other way around.
    past_writers: FxHashMap<DerivIdx, Vec<DerivIdx>>,
}

/// Reads a record keeps that the last run did not make, by slot.
#[derive(Debug, Clone)]
struct KeptOnLoop {
    slots: Vec<KeyIdx>,
    /// [`ReaderGraph::clears`] as they were last made or rebased.
    read_at: u32,
}

impl KeptOnLoop {
    /// These among `reads`, all a record holds, once each slot is `renamed`. A
    /// slot that a read the last run made takes too is no longer among them.
    fn renamed(
        &self,
        reads: impl Iterator<Item = KeyIdx>,
        renamed: impl Fn(KeyIdx) -> KeyIdx,
    ) -> Self {
        let (mut slots, made): (Vec<_>, FxHashSet<_>) =
            reads.partition_map(|slot| match self.slots.binary_search(&slot) {
                Ok(_) => Either::Left(renamed(slot)),
                Err(_) => Either::Right(renamed(slot)),
            });
        slots.retain(|slot| !made.contains(slot));
        slots.sort_unstable();
        slots.dedup();
        Self {
            slots,
            read_at: self.read_at,
        }
    }
}

/// A derivation whose record keeps every read it makes.
#[derive(Debug, Clone, Copy)]
struct LoopMember {
    /// The loop it was last cleared with, if any.
    number: Option<u32>,
    /// [`ReaderGraph::clears`] once it was.
    cleared_at: u32,
    /// Whether it ran since.
    ran: bool,
    /// Whether it settles with loops only as it reads them, until
    /// [`ReaderGraph::leave_read_loops`].
    beside: bool,
}

/// A fact a derivation writes no more.
#[derive(Debug, Clone, Copy)]
struct Withdrawn {
    slot: KeyIdx,
    writer: DerivIdx,
    /// [`ReaderGraph::clears`] as `writer` last wrote it.
    wrote_at: u32,
}

impl ReaderGraph {
    /// Starts the records of the members of each of `loops`, which are cleared,
    /// and of `beside`, cleared with them as they read them, over: from each
    /// one's next run on, its record keeps every read it makes but of what it
    /// writes itself until its loop is cleared again, also once it runs
    /// without it. What the loop holds can rest on such a read alone, as what
    /// one member took from it comes back to it through the others. So it can
    /// on what a derivation wrote that a member read and that wrote it no more
    /// since: such a member follows from it as if it still did.
    pub(crate) fn restart_loops(&mut self, loops: &[Vec<DerivationId>], beside: &[DerivationId]) {
        self.clears += 1;
        for members in loops {
            self.last_loop += 1;
            for member in members {
                self.restart(member, Some(self.last_loop));
            }
        }
        for reader in beside {
            self.restart(reader, None);
        }
    }

    fn restart(&mut self, member: &DerivationId, number: Option<u32>) {
        let Some(deriv) = self.deriv_slot(member) else {
            return;
        };
        self.forget_loop_member(deriv);
        let restarted = LoopMember {
            number,
            cleared_at: self.clears,
            ran: false,
            beside: number.is_none(),
        };
        self.loop_members.insert(deriv, restarted);
    }

    pub(crate) fn clears(&self) -> u32 {
        self.clears
    }

    /// Notes that a re-analysis takes in an edit: what was read so far, was
    /// read before it.
    pub(crate) fn note_edit(&mut self) {
        self.clears += 1;
        self.edits_at.push(self.clears);
    }

    /// Notes that every read of what the edits noted moved was found to hold or
    /// made anew.
    fn note_all_followed(&mut self) {
        self.clears += 1;
        self.all_followed_at = self.clears;
        self.followed_at.clear_and_free();
    }

    /// Forgets the edits noted, which settled.
    pub(crate) fn forget_edits(&mut self) {
        self.edits_at.clear();
        self.followed_at.clear_and_free();
        self.all_followed_at = 0;
    }

    /// Notes that a re-analysis settled.
    pub(crate) fn note_settled(&mut self) {
        self.clears += 1;
        self.settled_at = self.clears;
    }

    /// Whether `id` ran since a re-analysis last settled.
    pub(crate) fn ran_since_settled(&self, id: &DerivationId) -> bool {
        self.deriv_slot(id)
            .is_some_and(|deriv| self.ran_at[deriv as usize] >= self.settled_at)
    }

    /// What a read made now of a value that fingerprints to `held` is told to
    /// have seen; see [`super::seen_after`].
    pub(crate) fn as_seen_now(&self, held: Fingerprint) -> Fingerprint {
        super::seen_after(self.edits_at.len() as u32, held)
    }

    /// How many of the edits noted came before `deriv` read `slot`.
    fn edits_before(&self, slot: KeyIdx, deriv: DerivIdx) -> u32 {
        let Some(first_edit) = self.edits_at.first() else {
            return 0;
        };
        let followed = self.followed_at.get(deriv as usize).copied();
        let followed = followed.unwrap_or_default().max(self.all_followed_at);
        let ran_at = self.ran_at[deriv as usize];
        if ran_at.max(followed) < *first_edit {
            return 0;
        }
        let read_at = self
            .kept_reads
            .get(&deriv)
            .filter(|kept| ran_at > followed && kept.slots.binary_search(&slot).is_ok())
            .map_or(ran_at, |kept| kept.read_at)
            .max(followed);
        self.edits_at.partition_point(|edit| *edit <= read_at) as u32
    }

    /// Has the record of `member`, which takes turns with what it follows from,
    /// keep every read it makes, as if its loop had been cleared.
    pub(crate) fn join_loop(&mut self, member: &DerivationId) {
        if let Some(deriv) = self.deriv_slot(member) {
            self.loop_members.entry(deriv).or_insert(LoopMember {
                number: None,
                cleared_at: self.clears,
                ran: true,
                beside: false,
            });
        }
    }

    /// Whether the record of `id` keeps every read it makes.
    pub(crate) fn keeps_reads(&self, id: &DerivationId) -> bool {
        self.loop_member(id).is_some()
    }

    /// Whether `id` settles with a loop cleared by the time loops had been
    /// cleared `clears` times, and with none cleared since.
    pub(crate) fn settled_with_loop_at(&self, id: &DerivationId, clears: u32) -> bool {
        self.loop_member(id)
            .is_some_and(|member| member.number.is_some() && member.cleared_at <= clears)
    }

    fn loop_member(&self, id: &DerivationId) -> Option<&LoopMember> {
        if self.loop_members.is_empty() {
            return None;
        }
        self.loop_members.get(&self.deriv_slot(id)?)
    }

    /// The members of the loops that held members of `loops` as they were last
    /// cleared but that `loops` do not hold, sorted.
    pub(crate) fn members_left_behind(&self, loops: &[Vec<DerivationId>]) -> Vec<DerivationId> {
        let members = loops
            .iter()
            .flatten()
            .filter_map(|id| self.deriv_slot(id))
            .collect::<FxHashSet<_>>();
        let parted = members
            .iter()
            .filter_map(|deriv| self.loop_members.get(deriv)?.number)
            .collect::<FxHashSet<_>>();
        if parted.is_empty() {
            return Vec::new();
        }
        let mut left = self
            .loop_members
            .iter()
            .filter(|(deriv, member)| {
                member.number.is_some_and(|number| parted.contains(&number))
                    && !members.contains(*deriv)
            })
            .map(|(deriv, _)| self.derivations[*deriv as usize].id)
            .collect::<Vec<_>>();
        left.sort_unstable();
        left
    }

    /// Of the statements and passes that read what `members` write, those that
    /// settle with them, sorted: the ones that write a field of a table found
    /// by a type `members` write, so that where they write follows it, the
    /// others of the same statements, and those any of these reads from.
    pub(crate) fn settling_beside<'a>(
        &self,
        members: impl IntoIterator<Item = &'a DerivationId>,
    ) -> Vec<DerivationId> {
        let mut near = FxHashSet::default();
        let mut pending = Vec::new();
        for slot in members
            .into_iter()
            .filter_map(|member| self.record(*member))
            .flat_map(|(_, record)| record.outputs())
        {
            let is_type = self.key(slot).as_type_owner().is_some();
            for deriv in self.readers_of_written(slot) {
                let kind = self.derivations[deriv as usize].id.kind;
                if !kind.closes_loops() {
                    continue;
                }
                near.insert(deriv);
                if is_type && kind.writes_found_fields() {
                    pending.push(deriv);
                }
            }
        }
        pending.retain(|deriv| near.remove(deriv));
        let mut beside = Vec::new();
        while let Some(deriv) = pending.pop() {
            let id = self.derivations[deriv as usize].id;
            beside.push(id);
            let reads = self.derivations[deriv as usize]
                .record
                .as_ref()
                .into_iter()
                .flat_map(|record| record.reads());
            for other in id
                .same_statement()
                .chain(reads.flat_map(|read| self.suppliers_of_fact(self.key(read))))
            {
                if let Some(other) = self.deriv_slot(&other)
                    && near.remove(&other)
                {
                    pending.push(other);
                }
            }
        }
        beside.sort_unstable();
        beside
    }

    /// The readers of the fact at `slot` and of those read out of it.
    fn readers_of_written(&self, slot: KeyIdx) -> impl Iterator<Item = DerivIdx> + '_ {
        let derived = self.table.derived_slots_of(slot, self.table.key(slot));
        std::iter::once(slot)
            .chain(derived.iter().copied())
            .flat_map(|slot| self.table.keys[slot as usize].readers.iter())
            .map(|(_, reader)| reader)
    }

    /// Has `members` settle with no loop, their records keeping only the reads
    /// their last runs made.
    pub(crate) fn leave_loops(&mut self, members: &[DerivationId]) {
        let derivs = members
            .iter()
            .filter_map(|member| self.deriv_slot(member))
            .collect::<Vec<_>>();
        self.drop_kept_reads(derivs);
    }

    /// Has the derivations cleared with loops as they read them settle with
    /// none.
    pub(crate) fn leave_read_loops(&mut self) {
        let mut derivs = self
            .loop_members
            .iter()
            .filter(|(_, member)| member.beside)
            .map(|(deriv, _)| *deriv)
            .collect::<Vec<_>>();
        derivs.sort_unstable();
        self.drop_kept_reads(derivs);
    }

    fn drop_kept_reads(&mut self, derivs: Vec<DerivIdx>) {
        let mut released = Vec::new();
        for deriv in derivs {
            let kept = self.kept_reads.remove(&deriv);
            self.forget_loop_member(deriv);
            let Some((kept, record)) = kept.zip(self.derivations[deriv as usize].record.as_mut())
            else {
                continue;
            };
            let kept = kept.slots;
            let reads = record
                .reads()
                .filter(|read| kept.binary_search(read).is_err())
                .collect::<Vec<_>>();
            let outputs = record.outputs().collect::<Vec<_>>();
            *record = Record::new(reads.into_iter(), &outputs);
            for slot in &kept {
                self.table.keys[*slot as usize].readers.remove(deriv);
            }
            released.extend(kept);
        }
        self.release_keys(released);
    }

    /// The loops, as they were last cleared, that hold one of `ids`: the number
    /// of each, those of `ids` it holds and its other members, sorted.
    pub(crate) fn loops_holding(
        &self,
        ids: impl IntoIterator<Item = DerivationId>,
    ) -> Vec<(u32, Vec<DerivationId>, Vec<DerivationId>)> {
        let mut holding = FxHashMap::<u32, (Vec<DerivationId>, Vec<DerivationId>)>::default();
        if self.loop_members.is_empty() {
            return Vec::new();
        }
        let mut held = FxHashSet::default();
        for id in ids {
            if let Some(deriv) = self.deriv_slot(&id)
                && let Some(number) = self.loop_members.get(&deriv).and_then(|lp| lp.number)
            {
                holding.entry(number).or_default().0.push(id);
                held.insert(deriv);
            }
        }
        if holding.is_empty() {
            return Vec::new();
        }
        for (deriv, member) in &self.loop_members {
            if let Some((_, others)) = member.number.and_then(|number| holding.get_mut(&number))
                && !held.contains(deriv)
            {
                others.push(self.derivations[*deriv as usize].id);
            }
        }
        let mut loops = holding
            .into_iter()
            .map(|(number, (mut held, mut others))| {
                held.sort_unstable();
                others.sort_unstable();
                (number, held, others)
            })
            .collect::<Vec<_>>();
        loops.sort_unstable_by_key(|(number, ..)| *number);
        loops
    }

    /// Files `member`, built again as it was, back into the loop `number`,
    /// unless another loop took it since, and has its record keep `reads`,
    /// which it did not make, as having seen what stands.
    pub(crate) fn rejoin_loop(
        &mut self,
        member: &DerivationId,
        number: u32,
        reads: Vec<(HashedKey, Fingerprint)>,
    ) {
        let Some(deriv) = self.deriv_slot(member) else {
            return;
        };
        let current = self.loop_members.get(&deriv);
        if current.is_some_and(|member| member.number.is_some()) {
            return;
        }
        let Some(record) = self.derivations[deriv as usize].record.as_ref() else {
            return;
        };
        let joined = LoopMember {
            number: Some(number),
            cleared_at: self.clears,
            ran: true,
            beside: false,
        };
        self.loop_members.insert(deriv, joined);
        let mut slots = record.reads().collect::<Vec<_>>();
        let outputs = record.outputs().collect::<Vec<_>>();
        let mut kept = Vec::new();
        let now = super::new_stamp();
        for (key, stands) in reads {
            let is_output = self
                .find_slot(&key)
                .is_some_and(|slot| outputs.contains(&slot));
            if key.is_stage_rule() || is_output || !super::records_read(*member, &key, |_| false) {
                continue;
            }
            let slot = self.intern_key(key, now);
            self.table.keys[slot as usize].readers.insert(deriv, stands);
            kept.push(slot);
        }
        if !kept.is_empty() {
            kept.sort_unstable();
            kept.dedup();
            slots.extend(&kept);
            slots.sort_unstable();
            self.derivations[deriv as usize].record =
                Some(Record::new(slots.into_iter(), &outputs));
            let read_at = self.clears;
            let slots = kept;
            self.kept_reads.insert(deriv, KeptOnLoop { slots, read_at });
        }
    }

    fn forget_loop_member(&mut self, deriv: DerivIdx) {
        self.loop_members.remove(&deriv);
        self.kept_reads.remove(&deriv);
        unlink(deriv, &mut self.past_writers, &mut self.past_readers);
    }

    /// Notes the loop members that read what was `withdrawn` once it was
    /// written after their loops were cleared.
    fn note_past_writers(&mut self, withdrawn: Vec<Withdrawn>) {
        if self.loop_members.is_empty() {
            return;
        }
        let mut past = Vec::new();
        for Withdrawn {
            slot,
            writer,
            wrote_at,
        } in withdrawn
        {
            let readers = self.readers_of_written(slot).filter(|reader| {
                *reader != writer
                    && self
                        .loop_members
                        .get(reader)
                        .is_some_and(|member| member.ran && member.cleared_at <= wrote_at)
            });
            past.extend(readers.map(|reader| (writer, reader)));
        }
        past.sort_unstable();
        past.dedup();
        for (writer, reader) in past {
            let readers = self.past_readers.entry(writer).or_default();
            if !readers.contains(&reader) {
                readers.push(reader);
                self.past_writers.entry(reader).or_default().push(writer);
            }
        }
    }

    /// Notes that `deriv` ran and returns whether its record keeps the reads
    /// this run did not make.
    fn ran_on_loop(&mut self, deriv: DerivIdx) -> bool {
        let Some(member) = self.loop_members.get_mut(&deriv) else {
            return false;
        };
        self.kept_reads.remove(&deriv);
        std::mem::replace(&mut member.ran, true)
    }

    /// Notes that `deriv` runs and returns [`Self::clears`] as it last did.
    fn last_ran_at(&mut self, deriv: DerivIdx) -> u32 {
        let clears = self.clears;
        if self.ran_at[deriv as usize] == clears {
            return clears;
        }
        std::mem::replace(&mut self.ran_at[deriv as usize], clears)
    }

    pub(crate) fn has_kept_reads(&self) -> bool {
        !self.kept_since.is_empty()
    }

    /// The reads that the records of what ran since the last call keep and
    /// their last runs did not make, each with its reader.
    pub(crate) fn take_kept_reads(&mut self) -> Vec<(DerivationId, KeyIdx)> {
        let mut readers = std::mem::take(&mut self.kept_since);
        readers.sort_unstable();
        readers.dedup();
        let mut kept = readers
            .into_iter()
            .filter_map(|deriv| Some((deriv, self.kept_reads.get(&deriv)?)))
            .flat_map(|(deriv, kept)| {
                let id = self.derivations[deriv as usize].id;
                kept.slots.iter().map(move |slot| (id, *slot))
            })
            .collect::<Vec<_>>();
        kept.sort_unstable();
        kept
    }

    /// Has the read `reader`'s record keeps of `slot` see `stands`, what the
    /// fact holds, so it does not queue its reader for a move from before its
    /// last run. Returns the fact and what the read saw if it moved.
    pub(crate) fn rebase_kept_read(
        &mut self,
        reader: DerivationId,
        slot: KeyIdx,
        stands: Fingerprint,
    ) -> Option<(FactKey, Fingerprint)> {
        let deriv = self.deriv_slot(&reader)?;
        let seen = self.seen(slot, deriv);
        if seen == self.as_seen_now(stands) {
            return None;
        }
        self.table.keys[slot as usize].readers.insert(deriv, stands);
        Some((self.key(slot).clone(), seen))
    }

    /// Notes that every read the records of `readers` keep sees what stands.
    pub(crate) fn note_kept_reads_rebased(
        &mut self,
        readers: impl IntoIterator<Item = DerivationId>,
    ) {
        if self.edits_at.is_empty() {
            return;
        }
        for reader in readers {
            let deriv = self.deriv_slot(&reader);
            if let Some(kept) = deriv.and_then(|deriv| self.kept_reads.get_mut(&deriv)) {
                kept.read_at = self.clears;
            }
        }
    }

    pub(crate) fn file_fact_revision(&self, file_id: FileId) -> u64 {
        self.file_fact_revisions.get(&file_id).copied().unwrap_or(0)
    }

    pub(crate) fn bump_file_fact_revision(&mut self, file_id: FileId) {
        self.next_file_fact_revision += 1;
        self.file_fact_revisions
            .insert(file_id, self.next_file_fact_revision);
    }

    pub(crate) fn has_diagnostics(&self) -> bool {
        !self.diagnosed_parts.is_empty()
    }

    pub(crate) fn has_file_diagnostics(&self, file_id: FileId) -> bool {
        self.diagnosed_parts.contains_key(&file_id)
    }

    /// The files whose diagnostics were filed.
    pub(crate) fn diagnosed_files(&self) -> impl Iterator<Item = FileId> + '_ {
        self.diagnosed_parts.keys().copied()
    }

    /// Whether `file_id`'s diagnostics are filed and its own facts stand as
    /// they read them.
    pub(crate) fn holds_diagnostics(&self, file_id: FileId) -> bool {
        self.contains(DerivationId::diagnostics(file_id))
            && self.moved_own_parts(file_id).is_empty()
    }

    fn moved_own_parts(&self, file_id: FileId) -> Parts {
        self.moved_own.get(&file_id).copied().unwrap_or_default()
    }

    /// The parts of `file_id`'s filed diagnostics that read `key`, a fact of
    /// the file.
    pub(crate) fn parts_reading_own(&self, file_id: FileId, key: &HashedKey) -> Parts {
        match self.diagnosed_parts.get(&file_id) {
            Some(Some(parts)) if super::is_own_fact(file_id, key) => parts.of_own(key),
            Some(_) => Parts::ALL,
            None => Parts::NONE,
        }
    }

    /// Notes that facts of `file_id` that `parts` of its filed diagnostics
    /// read moved.
    pub(crate) fn own_facts_moved(&mut self, file_id: FileId, parts: Parts) {
        self.bump_file_fact_revision(file_id);
        if self.has_file_diagnostics(file_id) {
            *self.moved_own.entry(file_id).or_default() |= parts;
        }
    }

    /// Notes that a settled re-analysis left `parts` of `file_id`'s filed
    /// diagnostics stale.
    pub(crate) fn foreign_facts_moved(&mut self, file_id: FileId, parts: Parts) {
        if self.has_file_diagnostics(file_id) {
            *self.moved_foreign.entry(file_id).or_default() |= parts;
        }
    }

    /// The parts of `file_id`'s filed diagnostics that read a fact that moved
    /// since, or `None` if they were not told apart.
    pub(crate) fn moved_parts(
        &self,
        file_id: FileId,
        fingerprint: impl Fn(&FactKey) -> Fingerprint,
    ) -> Option<Parts> {
        self.diagnosed_parts.get(&file_id)?.as_ref()?;
        let foreign = self.moved_foreign.get(&file_id).copied();
        let moved = self.moved_own_parts(file_id) | foreign.unwrap_or_default();
        debug_assert!(
            self.stale_parts(file_id, fingerprint)
                .is_some_and(|stale| stale.without(moved).is_empty()),
            "what made {file_id:?}'s diagnostics stale was not noted"
        );
        Some(moved)
    }

    /// The parts of `file_id`'s filed diagnostics that read `slots`.
    pub(crate) fn parts_reading(
        &self,
        file_id: FileId,
        slots: impl Iterator<Item = KeyIdx>,
    ) -> Parts {
        let slots = slots.collect::<FxHashSet<_>>();
        self.part_reads(file_id).map_or(Parts::ALL, |reads| {
            reads
                .filter(|(slot, ..)| slots.contains(slot))
                .fold(Parts::NONE, |held, (.., parts)| held | parts)
        })
    }

    /// The parts of `file_id`'s filed diagnostics that read a fact that holds
    /// another value now, or `None` if they were not told apart.
    pub(crate) fn stale_parts(
        &self,
        file_id: FileId,
        fingerprint: impl Fn(&FactKey) -> Fingerprint,
    ) -> Option<Parts> {
        let mut moved = self.moved_own_parts(file_id);
        for (slot, seen, parts) in self.part_reads(file_id)? {
            if !parts.without(moved).is_empty() && self.slot_fingerprint(slot, &fingerprint) != seen
            {
                moved |= parts;
            }
        }
        Some(moved)
    }

    /// What the parts of `file_id`'s filed diagnostics other than `checked`
    /// read.
    pub(crate) fn kept_reads(&self, file_id: FileId, checked: Parts) -> KeptReads {
        let mut kept = KeptReads::default();
        let Some(reads) = self.part_reads(file_id) else {
            return kept;
        };
        kept.slots.extend(
            reads
                .map(|(slot, seen, parts)| (slot, seen, parts.without(checked)))
                .filter(|(.., parts)| !parts.is_empty()),
        );
        let parts = self
            .diagnosed_parts
            .get(&file_id)
            .and_then(Option::as_deref);
        kept.keep_own(parts, checked);
        kept
    }

    fn part_reads(
        &self,
        file_id: FileId,
    ) -> Option<impl Iterator<Item = (KeyIdx, Fingerprint, Parts)> + '_> {
        let parts = self.diagnosed_parts.get(&file_id)?.as_deref()?;
        let (deriv, record) = self.record(DerivationId::diagnostics(file_id))?;
        debug_assert_eq!(record.reads_len(), parts.reads().len());
        Some(
            record
                .reads()
                .zip(parts.reads())
                .map(move |(slot, parts)| (slot, self.seen(slot, deriv), parts)),
        )
    }

    pub(crate) fn quarantine_releases(&mut self) -> super::ReleaseQuarantine {
        self.table.quarantine_releases()
    }

    /// Trims spare capacity in reader lists and frees ephemeral per-reanalysis
    /// stamp arrays after a bulk build settles.
    pub fn shrink_reader_sets(&mut self) {
        self.clear_stamps_if_settled();
        for derivs in self.by_file.values_mut() {
            derivs.shrink_to_fit();
        }
        if self.table.keys.len() < 10_000 {
            return;
        }
        if self.table.keys.len() >= 2 * self.packed_keys {
            self.pack();
            return;
        }
        crate::par::for_each_mut(self.table.keys.pages_mut(), |page| {
            for slot in page.iter_mut() {
                slot.readers.shrink_to_fit();
            }
        });
    }

    /// Moves every reader list and record into allocations of its exact size,
    /// made one after another: a build grows them bit by bit, which leaves
    /// them spread over half-empty allocator pages.
    fn pack(&mut self) {
        crate::par::for_each_mut(self.table.keys.pages_mut(), |page| {
            let packed = page
                .iter()
                .map(|slot| slot.readers.clone())
                .collect::<Vec<_>>();
            for (slot, readers) in page.iter_mut().zip(packed) {
                slot.readers = readers;
            }
        });
        crate::par::for_each_mut(self.derivations.pages_mut(), |page| {
            let packed = page
                .iter()
                .map(|slot| slot.record.clone())
                .collect::<Vec<_>>();
            for (slot, record) in page.iter_mut().zip(packed) {
                slot.record = record;
            }
        });
        self.packed_keys = self.table.keys.len();
    }

    /// Frees ephemeral per-reanalysis stamp arrays when no windows are open.
    pub fn clear_stamps_if_settled(&mut self) {
        if self.table.windows.is_empty() && self.table.held.is_empty() {
            self.table.stamps.clear_and_free();
        }
    }

    /// Drops cached fingerprint pages while leaving caching enabled so later
    /// readers (such as diagnostics) only allocate pages for keys they touch.
    pub fn clear_fingerprint_cache(&mut self) {
        self.table.fp_cache.clear_and_free();
    }

    /// Frees the ephemeral fingerprint cache (and stamps if no windows are open)
    /// once diagnostics have settled; re-enabled automatically on the next
    /// reanalysis. Returns whether any cache pages were freed.
    pub fn release_fingerprint_cache(&mut self) -> bool {
        let mut had = !self.table.fp_cache.is_empty();
        self.table.fp_cache_enabled = false;
        self.table.fp_cache.clear_and_free();
        if self.table.windows.is_empty()
            && self.table.held.is_empty()
            && !self.table.stamps.is_empty()
        {
            self.table.stamps.clear_and_free();
            had = true;
        }
        had
    }

    /// Counts and estimated heap sizes of the graph's parts, for the profile.
    pub fn census(&self) -> String {
        use crate::profile::{hash_table_bytes, megabytes};
        use std::mem::size_of;
        let table = &self.table;
        let live = table.keys.iter().filter(|slot| slot.key.is_some()).count();
        let groups: usize = table
            .keys
            .iter()
            .map(|slot| slot.readers.groups().count())
            .sum();
        let edges: usize = table
            .keys
            .iter()
            .map(|slot| slot.readers.iter().count())
            .sum();
        let (group_bytes, set_bytes) = table
            .keys
            .iter()
            .map(|slot| slot.readers.heap_bytes())
            .fold((0, 0), |(groups, sets), (group, set)| {
                (groups + group, sets + set)
            });
        let producer_bytes = hash_table_bytes(
            table.more_producers.capacity(),
            size_of::<(KeyIdx, SmallSlots)>(),
        ) + table
            .more_producers
            .values()
            .map(SmallSlots::heap_bytes)
            .sum::<usize>();
        let (reads, outputs, records) = self
            .derivations
            .iter()
            .filter_map(|slot| slot.record.as_ref())
            .fold((0, 0, 0), |(reads, outputs, bytes), record| {
                (
                    reads + record.reads_len(),
                    outputs + record.outputs().count(),
                    bytes + record.heap_bytes(),
                )
            });
        let key_map = table.key_slots.heap_bytes();
        let key_slots = table.keys.capacity() * size_of::<KeySlot>()
            + table.marks.capacity() * size_of::<u32>()
            + table.stamps.heap_bytes()
            + table.fp_cache.heap_bytes();
        let derivation_maps =
            self.deriv_slots.heap_bytes() + self.derivations.capacity() * size_of::<DerivSlot>();
        let total = key_map
            + key_slots
            + group_bytes
            + set_bytes
            + producer_bytes
            + records
            + derivation_maps;
        let mut by_variant =
            FxHashMap::<std::mem::Discriminant<FactKey>, (usize, &FactKey)>::default();
        for key in table.keys.iter().filter_map(|slot| slot.key.as_ref()) {
            by_variant
                .entry(std::mem::discriminant(key))
                .or_insert((0, key))
                .0 += 1;
        }
        let mut by_variant = by_variant
            .into_values()
            .map(|(count, sample)| {
                let name = format!("{sample:?}");
                let name = name.split(['(', ' ']).next().unwrap_or_default().to_owned();
                (count, name)
            })
            .collect::<Vec<_>>();
        by_variant.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        let top = by_variant
            .iter()
            .take(12)
            .map(|(count, variant)| format!("{variant} {count}"))
            .collect::<Vec<_>>()
            .join(", ");
        format!(
            "keys {} (live {live}; {top}), reader groups {groups}, edges {edges}, derivations {}, record reads {reads}, outputs {outputs}; MB: key map {}, key slots {}, reader groups {}, reader sets {}, producers {}, records {}, derivation maps {}, total ~{}",
            table.keys.len(),
            self.derivations.len(),
            megabytes(key_map),
            megabytes(key_slots),
            megabytes(group_bytes),
            megabytes(set_bytes),
            megabytes(producer_bytes),
            megabytes(records),
            megabytes(derivation_maps),
            megabytes(total)
        )
    }

    /// Lends the key table out, until [`Self::restore_keys`].
    pub fn lend_keys(&mut self) -> KeyTable {
        std::mem::take(&mut self.table)
    }

    pub fn restore_keys(&mut self, table: KeyTable) {
        debug_assert!(self.table.keys.is_empty(), "keys restored twice");
        self.table = table;
    }

    /// Marks `keys` written now and forgets their cached fingerprints.
    /// Memos that read them no longer hold, and a window opened on one
    /// later restores to this stamp.
    pub(crate) fn mark_written<'a>(
        &mut self,
        keys: impl rayon::iter::IntoParallelIterator<Item = &'a HashedKey>,
    ) {
        use rayon::prelude::*;
        let now = super::new_stamp();
        let table = &self.table;
        let mut slots = keys
            .into_par_iter()
            .filter_map(|key| table.find(key))
            .flat_map_iter(|slot| {
                std::iter::once(slot).chain(table.derived_slots(slot).iter().copied())
            })
            .inspect(|&slot| self.forget_slot_fingerprint(slot))
            .collect::<Vec<_>>();
        self.table.mark_slots_written(&mut slots, now);
    }

    pub(crate) fn mark_written_slots(&mut self, written_slots: &mut Vec<KeyIdx>) {
        use rayon::prelude::*;
        if written_slots.is_empty() {
            return;
        }
        let now = super::new_stamp();
        if written_slots.len() > 256 {
            written_slots.par_sort_unstable();
        } else {
            written_slots.sort_unstable();
        }
        written_slots.dedup();
        let table = &self.table;
        let mut slots = if written_slots.len() >= 256 {
            written_slots
                .par_iter()
                .copied()
                .filter_map(|slot| Some((slot, table.live_key(slot)?)))
                .flat_map_iter(|(slot, key)| {
                    std::iter::once(slot).chain(table.derived_slots_of(slot, key).iter().copied())
                })
                .inspect(|&slot| self.forget_slot_fingerprint(slot))
                .collect::<Vec<_>>()
        } else {
            let mut out = Vec::with_capacity(written_slots.len());
            for &slot in written_slots.iter() {
                let Some(key) = table.live_key(slot) else {
                    continue;
                };
                self.forget_slot_fingerprint(slot);
                out.push(slot);
                for &derived in table.derived_slots_of(slot, key) {
                    self.forget_slot_fingerprint(derived);
                    out.push(derived);
                }
            }
            out
        };
        self.table.mark_slots_written(&mut slots, now);
    }

    /// Holds `keys` written until [`Self::release_held`]; see
    /// [`KeyTable::hold_window`].
    pub fn hold_windows<'a>(&mut self, keys: impl IntoIterator<Item = &'a HashedKey>) {
        let now = super::new_stamp();
        for key in keys {
            self.table.hold_window(key, now);
        }
    }

    /// See [`KeyTable::release_held`].
    pub fn release_held(&mut self, unchanged: impl Fn(&HashedKey) -> bool) {
        self.table.release_held(unchanged);
    }

    /// `key`'s fingerprint, taken by `fingerprint` once per value: a read
    /// key's slot keeps it until [`Self::forget_fingerprint`] or
    /// [`Self::forget_fingerprints`].
    pub fn current_fingerprint(
        &self,
        key: &HashedKey,
        fingerprint: impl FnOnce(&FactKey) -> Fingerprint,
    ) -> Fingerprint {
        match self.table.find(key) {
            Some(slot) => self.slot_fingerprint(slot, fingerprint),
            None => fingerprint(key),
        }
    }

    /// The fingerprint of the key in `slot`, cached as
    /// [`Self::current_fingerprint`] caches it.
    pub(crate) fn slot_fingerprint(
        &self,
        slot: KeyIdx,
        fingerprint: impl FnOnce(&FactKey) -> Fingerprint,
    ) -> Fingerprint {
        let Some(fp) = self.table.fp_cache.get_or_init(slot as usize) else {
            return fingerprint(self.key(slot));
        };
        if let Some(cached) = fp.get() {
            return cached;
        }
        let current = fingerprint(self.key(slot));
        fp.set(current);
        current
    }

    /// Forgets the cached fingerprints of `key` and of every key read out of
    /// it: their values may have moved.
    pub fn forget_fingerprint(&self, key: &HashedKey) {
        if self.table.fp_cache.is_empty() {
            return;
        }
        if let Some(slot) = self.table.find(key) {
            self.forget_fingerprint_slot(slot);
        }
    }

    /// Forgets what is cached of `key`, held by `slot`, which a superstep
    /// moved, and has the keys read out of it checked again.
    pub(crate) fn forget_moved_slot(&self, slot: KeyIdx, key: &FactKey) {
        if key.is_base() {
            self.forget_fingerprint_slot(slot);
            self.uncheck_derived_slot(slot);
        } else {
            self.forget_slot_fingerprint(slot);
        }
    }

    pub fn forget_fingerprint_slot(&self, slot: KeyIdx) {
        if self.table.fp_cache.is_empty() {
            return;
        }
        for slot in std::iter::once(slot).chain(self.table.derived_slots(slot).iter().copied()) {
            self.forget_slot_fingerprint(slot);
        }
    }

    fn forget_slot_fingerprint(&self, slot: KeyIdx) {
        if let Some(fp) = self.table.fp_cache.get_existing(slot as usize) {
            fp.forget();
        }
    }

    /// The keys read out of `key` ([`FactKey::base`]) that something reads.
    pub fn derived_keys(&self, key: &HashedKey) -> Vec<HashedKey> {
        self.table
            .find(key)
            .and_then(|slot| self.table.derived.get(&slot))
            .into_iter()
            .flat_map(|derived| derived.slots.as_slice())
            .map(|slot| HashedKey::new(self.key(*slot).clone()))
            .collect()
    }

    /// Whether any key read out of `slot` was ever interned.
    pub fn has_derived_keys_slot(&self, slot: KeyIdx) -> bool {
        self.table.derived.contains_key(&slot)
    }

    /// The facts the source layers of `files` write that a derivation reads or
    /// another key is read out of.
    pub(crate) fn live_source_outputs(&self, files: &FxHashSet<FileId>) -> Vec<HashedKey> {
        self.table
            .keys
            .iter()
            .enumerate()
            .filter(|(slot, entry)| {
                !entry.readers.is_empty() || self.table.derived.contains_key(&(*slot as KeyIdx))
            })
            .filter_map(|(_, entry)| entry.key.clone().map(HashedKey::new))
            .filter(|key| {
                self.producers(key).any(|producer| {
                    producer.kind == DerivationKind::Source && files.contains(&producer.file_id)
                })
            })
            .collect()
    }

    /// The keys read out of `slot` whose readers have to be checked now that
    /// `slot` fingerprints as `now`: none when they were last checked at that
    /// value and no edit was noted since, as each is a function of it.
    pub fn derived_keys_to_check_slot(&self, slot: KeyIdx, now: Fingerprint) -> Vec<HashedKey> {
        let Some(derived) = self.table.derived.get(&slot) else {
            return Vec::new();
        };
        let edited_at = self.edits_at.last().copied().unwrap_or_default();
        let now = super::seen_after(edited_at, now);
        if derived.checked_at.swap(now, Ordering::Relaxed) == now {
            return Vec::new();
        }
        derived
            .slots
            .as_slice()
            .iter()
            .map(|slot| HashedKey::new(self.key(*slot).clone()))
            .collect()
    }

    /// Every derivation with a record, sorted.
    pub(crate) fn recorded_derivations(&self) -> Vec<DerivationId> {
        let mut ids = self
            .derivations
            .iter()
            .filter(|slot| slot.record.is_some())
            .map(|slot| slot.id)
            .collect::<Vec<_>>();
        ids.sort_unstable();
        ids
    }

    /// Every recorded derivation of the kinds `follows` accepts, in no order.
    pub(crate) fn recorded_of(
        &self,
        follows: impl Fn(DerivationKind) -> bool,
    ) -> impl Iterator<Item = DerivationId> {
        self.derivations
            .iter()
            .filter(|slot| slot.record.is_some())
            .map(|slot| slot.id)
            .filter(move |id| follows(id.kind))
    }

    /// Has the next [`Self::derived_keys_to_check_slot`] of `slot` check
    /// its derived keys whatever the base's fingerprint.
    pub(crate) fn uncheck_derived_slot(&self, slot: KeyIdx) {
        if let Some(derived) = self.table.derived.get(&slot) {
            derived.checked_at.store(UNCHECKED, Ordering::Relaxed);
        }
    }

    /// Forgets every cached fingerprint.
    pub fn forget_fingerprints(&mut self) {
        self.table.fp_cache.clear_and_free();
        self.table.ensure_fp_cache();
    }

    /// Every key whose fingerprint is cached, with it.
    pub fn cached_fingerprints(&self) -> impl Iterator<Item = (&FactKey, Fingerprint)> {
        self.table.fp_cache.iter_existing().filter_map(|(idx, fp)| {
            let current = fp.get()?;
            Some((self.table.keys.get(idx)?.key.as_ref()?, current))
        })
    }

    /// Replaces `id`'s record with the reads and outputs of its latest
    /// evaluation. Returns the outputs the previous evaluation produced and
    /// this one did not.
    #[cfg(test)]
    pub fn replace(
        &mut self,
        id: DerivationId,
        reads: Vec<(HashedKey, Option<Fingerprint>)>,
        outputs: Vec<HashedKey>,
        fingerprint: impl Fn(&FactKey) -> Fingerprint,
    ) -> Vec<HashedKey> {
        let now = super::new_stamp();
        let slots = reads
            .into_iter()
            .map(|(key, seen)| (self.intern_key(key, now), seen))
            .collect();
        let mut released = Vec::new();
        let dropped = self.replace_slots(
            id,
            slots,
            outputs,
            Vec::new(),
            fingerprint,
            &mut released,
            now,
        );
        self.release_keys(released);
        dropped
    }

    /// Files each of `records`, reads made viewing this graph as it stands, as
    /// its derivation's record, then frees the slots none of them keeps. The
    /// new keys are interned in order, and each record is kept and diffed on
    /// worker threads.
    pub fn file_viewed(&mut self, records: Vec<(DerivationId, super::ViewedReads)>) {
        let mut released = Vec::new();
        self.file_viewed_into(records, &mut released);
        self.release_keys(released);
    }

    /// [`Self::file_viewed`], the slots it would free added to `released`
    /// instead, for the caller to free with [`Self::release_keys`] once the
    /// records it still holds, which may name them, are filed too.
    pub fn file_viewed_into(
        &mut self,
        records: Vec<(DerivationId, super::ViewedReads)>,
        released: &mut Vec<KeyIdx>,
    ) {
        released.append(&mut self.held_releases);
        self.keep_viewed(records, released);
    }

    /// [`Self::file_viewed`] for some of the records viewing this graph, the
    /// slots it leaves unreferenced kept for the rest, which may still name
    /// them, until [`Self::file_viewed`] files those.
    pub fn file_viewed_part(&mut self, records: Vec<(DerivationId, super::ViewedReads)>) {
        let mut released = std::mem::take(&mut self.held_releases);
        self.keep_viewed(records, &mut released);
        self.held_releases = released;
    }

    fn keep_viewed(
        &mut self,
        records: Vec<(DerivationId, super::ViewedReads)>,
        released: &mut Vec<KeyIdx>,
    ) {
        let now = super::new_stamp();
        let records = records
            .into_iter()
            .map(|(id, reads)| {
                let revision = reads.file_revision;
                let (mut slots, keys, parts) = reads.into_parts();
                slots.extend(
                    keys.into_iter()
                        .map(|(key, seen)| (self.intern_key(key, now), seen)),
                );
                if id.kind == DerivationKind::Diagnostics {
                    let parts = parts
                        .map(|parts| parts.reordered(slots.iter().map(|(slot, _)| *slot)))
                        .map(Arc::new);
                    self.diagnosed_parts.insert(id.file_id, parts);
                    if revision.is_none_or(|seen| seen == self.file_fact_revision(id.file_id)) {
                        self.moved_own.remove(&id.file_id);
                    } else {
                        self.moved_own.insert(id.file_id, Parts::ALL);
                    }
                    self.moved_foreign.remove(&id.file_id);
                }
                (id, slots)
            })
            .collect::<Vec<_>>();
        let table = &self.table;
        let records = crate::par::map(records, |(id, slots)| table.keep_viewed(id, slots));
        self.replace_all_kept(records, released, || now);
    }

    /// Frees each slot of `slots` nothing refers to any more. A large batch
    /// is first cut, on worker threads, to the slots that are live and
    /// unreferenced: a slot referenced now is freed only along with its last
    /// derived key, so its own turn changes nothing.
    pub fn release_keys(&mut self, slots: Vec<KeyIdx>) {
        use rayon::prelude::*;
        let slots = if slots.len() < PARALLEL_RELEASE {
            slots
        } else {
            let table = &self.table;
            slots
                .into_par_iter()
                .filter(|slot| table.live_key(*slot).is_some() && table.unreferenced(*slot))
                .collect()
        };
        self.release_slots(slots);
    }

    /// [`Self::replace`] with the reads already interned at `now`. The slots
    /// of reads the record no longer keeps (see [`super::records_read`]) go to
    /// `released`, to free with [`Self::release_keys`] once every record of
    /// the group sharing the lent table is replaced: another member may hold
    /// the same slot.
    pub fn replace_slots(
        &mut self,
        id: DerivationId,
        slots: Vec<(KeyIdx, Option<Fingerprint>)>,
        outputs: Vec<HashedKey>,
        guesses: Vec<super::guesses::Guess>,
        fingerprint: impl Fn(&FactKey) -> Fingerprint,
        released: &mut Vec<KeyIdx>,
        now: u64,
    ) -> Vec<HashedKey> {
        let guesses = if guesses.is_empty() {
            Vec::new()
        } else {
            let seen = slots
                .iter()
                .map(|(slot, seen)| {
                    let now = || self.slot_fingerprint(*slot, &fingerprint);
                    (*slot, seen.unwrap_or_else(now))
                })
                .collect();
            self.table
                .keep_guesses(id, guesses, sorted_by_slot(seen).into_iter())
        };
        let output_set = outputs.iter().map(HashedKey::key).collect::<FxHashSet<_>>();
        let (reads, dropped_reads) = kept_reads(
            id,
            slots,
            |slot| self.key(slot),
            |key| output_set.contains(key),
        );
        drop(output_set);
        let reads = reads
            .into_iter()
            .map(|(slot, seen)| {
                let seen = seen.unwrap_or_else(|| self.slot_fingerprint(slot, &fingerprint));
                (slot, seen)
            })
            .collect();
        let (outputs, new_outputs) = self.table.filed_outputs(outputs);
        let record = KeptRecord {
            id,
            reads,
            dropped_reads,
            outputs,
            new_outputs,
            guesses,
        };
        if id.kind != DerivationKind::LocalFallbacks {
            return self.replace_kept(record, released, now);
        }
        self.records_of_fallbacks(record)
            .flat_map(|record| self.replace_kept(record, released, now))
            .collect()
    }

    /// [`Self::replace_slots`] with a record [`KeyTable::keep_record`]
    /// prepared.
    pub fn replace_kept(
        &mut self,
        record: KeptRecord,
        released: &mut Vec<KeyIdx>,
        now: u64,
    ) -> Vec<HashedKey> {
        let deriv = self.intern_derivation(record.id);
        let prepared = self.prepare_kept(record, deriv, now);
        let diffed = prepared.diff(
            self.derivations[deriv as usize].record.as_ref(),
            &self.table,
            true,
        );
        let mut withdrawn = Vec::new();
        let (dropped, ops) = self.finish_kept(diffed, released, None, true, None, &mut withdrawn);
        for (slot, op) in ops {
            op.apply(&mut self.table.keys[slot as usize].readers);
        }
        self.note_past_writers(withdrawn);
        dropped
    }

    /// The records that file `record`, of local fallbacks: its own, which
    /// keeps only its reads, one for each guess it made, holding what it wrote
    /// for it, and one emptied for each filed guess it did not make again.
    fn records_of_fallbacks(
        &self,
        mut record: KeptRecord,
    ) -> impl Iterator<Item = KeptRecord> + use<> {
        record.outputs = Vec::new();
        record.new_outputs = Vec::new();
        let made = std::mem::take(&mut record.guesses);
        let gone = self
            .guesses_of(record.id.file_id)
            .filter(|id| made.binary_search_by(|guess| guess.id.cmp(id)).is_err())
            .map(KeptRecord::empty)
            .collect::<Vec<_>>();
        std::iter::once(record).chain(made).chain(gone)
    }

    /// `records` with those of local fallbacks filed under the guesses they
    /// made. Returns the guesses none was filed for yet.
    pub(crate) fn file_guesses(&self, records: &mut Vec<KeptRecord>) -> Vec<DerivationId> {
        let mut guesses = Vec::new();
        for record in records.iter_mut() {
            if record.id.kind == DerivationKind::LocalFallbacks {
                let taken = std::mem::replace(record, KeptRecord::empty(record.id));
                let mut filed = self.records_of_fallbacks(taken);
                *record = filed.next().expect("the fallbacks' own record");
                guesses.extend(filed);
            }
        }
        let new = guesses
            .iter()
            .map(|guess| guess.id)
            .filter(|id| !self.guesses(*id))
            .collect();
        records.extend(guesses);
        new
    }

    /// Replaces many derivations' records in one batched graph update.
    pub(crate) fn replace_batch<'a>(&mut self, batch: impl IntoIterator<Item = SourceRecord<'a>>) {
        let now = super::new_stamp();
        let mut kept = Vec::new();
        for SourceRecord {
            id,
            reads,
            outputs,
            mut own,
        } in batch
        {
            let mut out_slots = Vec::new();
            for key in outputs {
                if super::is_own_source_output(id, key) {
                    own.push(key.hash() as u32);
                } else {
                    out_slots.push(self.intern_key(key.clone(), now));
                }
            }
            if id.kind == DerivationKind::Source {
                own.sort_unstable();
                own.dedup();
                self.own_source_outputs.insert(id.file_id, (id, own.into()));
            }
            if out_slots.len() > 1 {
                out_slots.sort_unstable();
                out_slots.dedup();
            }
            let mut read_slots = Vec::with_capacity(reads.len());
            let mut dropped_reads = Vec::new();
            for (key, fp) in reads {
                if id.kind == DerivationKind::Source && key.owning_file() == Some(id.file_id) {
                    continue;
                }
                let slot = self.intern_key(key, now);
                let is_out = !out_slots.is_empty()
                    && if out_slots.len() <= 8 {
                        out_slots.contains(&slot)
                    } else {
                        out_slots.binary_search(&slot).is_ok()
                    };
                if super::records_read(id, self.key(slot), |_| is_out) {
                    read_slots.push((slot, fp));
                } else {
                    dropped_reads.push(slot);
                }
            }
            let mut read_slots = sorted_by_slot(read_slots);
            read_slots.dedup_by_key(|(slot, _)| *slot);
            if dropped_reads.len() > 1 {
                dropped_reads.sort_unstable();
                dropped_reads.dedup();
            }
            kept.push(KeptRecord {
                id,
                reads: read_slots,
                dropped_reads,
                outputs: out_slots,
                new_outputs: Vec::new(),
                guesses: Vec::new(),
            });
        }
        if kept.is_empty() {
            return;
        }
        let mut released = Vec::new();
        self.replace_all_kept(kept, &mut released, super::new_stamp);
        self.release_keys(released);
    }

    /// [`Self::replace_kept`] for each of `records` in order, at the stamp
    /// `stamp` gives each. Each record is diffed against the one it replaces
    /// on worker threads, unless the batch files one derivation twice, and
    /// the readers of the keys they read are updated a page of slots at a
    /// time on worker threads.
    pub fn replace_all_kept(
        &mut self,
        records: Vec<KeptRecord>,
        released: &mut Vec<KeyIdx>,
        stamp: impl FnMut() -> u64,
    ) {
        self.replace_all_kept_tracking_dropped(records, released, None, stamp);
    }

    pub fn replace_all_kept_tracking_dropped(
        &mut self,
        records: Vec<KeptRecord>,
        released: &mut Vec<KeyIdx>,
        mut dropped_producers: Option<&mut FxHashMap<KeyIdx, Vec<DerivationId>>>,
        mut stamp: impl FnMut() -> u64,
    ) {
        let mut ids = FxHashSet::with_capacity_and_hasher(records.len(), Default::default());
        let distinct = records.iter().all(|record| ids.insert(record.id));
        drop(ids);
        let mut unsorted_files = FxHashSet::default();
        if distinct {
            let known = crate::profile::phase("records: kept known", || {
                crate::par::map_ref(&records, 1, |record| self.deriv_slot(&record.id))
            });
            let mut records = records.into_iter().zip(known).peekable();
            while records.peek().is_some() {
                let prepared = crate::profile::phase("records: kept prepare", || {
                    let mut taken = Vec::new();
                    let mut reads = 0;
                    while reads < FILED_READS
                        && let Some((record, known)) = records.next()
                    {
                        reads += record.reads.len();
                        let deriv = known.unwrap_or_else(|| self.new_derivation(record.id));
                        taken.push((record, deriv));
                    }
                    self.prepare_all_kept(taken, stamp())
                });
                self.file_prepared(prepared, released, dropped_producers.as_deref_mut());
            }
        } else {
            let mut ops = Vec::with_capacity(records.len());
            let mut withdrawn = Vec::new();
            for record in records {
                // A later record of the same derivation diffs against
                // readers the earlier one's ops have yet to move.
                let now = stamp();
                let deriv = self.intern_derivation(record.id);
                let prepared = self.prepare_kept(record, deriv, now);
                let diffed = prepared.diff(
                    self.derivations[deriv as usize].record.as_ref(),
                    &self.table,
                    false,
                );
                ops.push(
                    self.finish_kept(
                        diffed,
                        released,
                        Some(&mut unsorted_files),
                        false,
                        dropped_producers.as_deref_mut(),
                        &mut withdrawn,
                    )
                    .1,
                );
            }
            crate::profile::phase("records: apply reader ops", || {
                apply_reader_ops(&mut self.table.keys, ops, false)
            });
            self.note_past_writers(withdrawn);
        }
        for file in unsorted_files {
            self.by_file
                .get_mut(&file)
                .expect("a filed record")
                .sort_unstable();
        }
    }

    /// Files `prepared`, records of distinct derivations, as
    /// [`Self::finish_kept`] files each in order: worker threads diff runs of
    /// them, then update the producers and readers of the keys they name and
    /// the records themselves, each slot's changes in record order.
    fn file_prepared(
        &mut self,
        prepared: Vec<PreparedRecord>,
        released: &mut Vec<KeyIdx>,
        dropped_producers: Option<&mut FxHashMap<KeyIdx, Vec<DerivationId>>>,
    ) {
        use rayon::prelude::*;
        let (derivations, table) = (&self.derivations, &self.table);
        let parts = crate::profile::phase("records: kept diff", || {
            prepared
                .into_par_iter()
                .with_min_len(RECORDS_PER_JOB)
                .fold(FiledPart::default, |mut part, prepared| {
                    let old = derivations[prepared.deriv as usize].record.as_ref();
                    let first = old.is_none();
                    part.take(prepared.diff(old, table, true), first, table);
                    part
                })
                .collect::<Vec<_>>()
        });
        crate::profile::phase("records: kept finish", || {
            let total = |len: fn(&FiledPart) -> usize| parts.iter().map(len).sum::<usize>();
            released.reserve(total(|part| part.released.len()));
            let mut producers = Vec::with_capacity(total(|part| part.producers.len()));
            let mut records = Vec::with_capacity(total(|part| part.records.len()));
            let mut ops = Vec::with_capacity(parts.len());
            let mut noted = Vec::with_capacity(parts.len());
            let mut withdrawn = Vec::new();
            for part in parts {
                released.extend(part.released);
                withdrawn.extend(part.withdrawn);
                self.kept_since
                    .extend(part.kept.iter().map(|(deriv, _)| *deriv));
                self.kept_reads.extend(part.kept);
                producers.extend(part.producers);
                records.extend(part.records);
                ops.push(part.ops);
                noted.push((part.dropped, part.foreign, part.first));
            }
            let Self {
                derivations,
                table,
                by_file,
                foreign_producers,
                ..
            } = self;
            let note = move || {
                let mut dropped_producers = dropped_producers;
                let mut unsorted_files = FxHashSet::default();
                for (dropped, foreign, first) in noted {
                    if let Some(dropped_producers) = dropped_producers.as_deref_mut() {
                        for (key, id) in dropped {
                            dropped_producers.entry(key).or_default().push(id);
                        }
                    }
                    for (owner, deriv, op) in foreign {
                        count_foreign(foreign_producers, owner, deriv, op);
                    }
                    for (file_id, deriv) in first {
                        let derivs = by_file.entry(file_id).or_default();
                        if derivs.last().is_some_and(|last| *last >= deriv) {
                            unsorted_files.insert(file_id);
                        }
                        derivs.push(deriv);
                    }
                }
                for file_id in unsorted_files {
                    by_file
                        .get_mut(&file_id)
                        .expect("a filed record")
                        .sort_unstable();
                }
            };
            let keep = || {
                rayon::join(note, || {
                    records.par_sort_unstable_by_key(|(deriv, _)| *deriv);
                    reached_runs(derivations, &mut records, |(deriv, _)| *deriv)
                        .into_par_iter()
                        .for_each(|(base, slots, records)| {
                            for (deriv, record) in records {
                                slots[*deriv as usize - base].record = Some(std::mem::take(record));
                            }
                        });
                })
            };
            rayon::join(keep, || {
                table.apply_edge_ops(producers, ops);
            });
            self.note_past_writers(withdrawn);
        });
    }

    /// [`Self::prepare_kept`] of each of `records`, in order.
    fn prepare_all_kept(
        &mut self,
        mut records: Vec<(KeptRecord, DerivIdx)>,
        now: u64,
    ) -> Vec<PreparedRecord> {
        let mut added = Vec::with_capacity(records.len());
        let mut new_outputs = Vec::new();
        for (record, _) in &mut records {
            added.push(record.new_outputs.len());
            new_outputs.append(&mut record.new_outputs);
        }
        let mut slots = self.table.intern_all_new(new_outputs, now).into_iter();
        records
            .into_iter()
            .zip(added)
            .map(|((mut record, deriv), added)| {
                record.outputs.extend(slots.by_ref().take(added));
                self.prepare_kept(record, deriv, now)
            })
            .collect()
    }

    /// Interns the outputs of `record`, which is `deriv`'s, at `now`.
    fn prepare_kept(&mut self, record: KeptRecord, deriv: DerivIdx, now: u64) -> PreparedRecord {
        let KeptRecord {
            id,
            reads,
            dropped_reads,
            mut outputs,
            new_outputs,
            ..
        } = record;
        if !new_outputs.is_empty() {
            outputs.extend(
                new_outputs
                    .into_iter()
                    .map(|key| self.table.intern_new(key, now).0),
            );
        }
        let keeps_reads = if id.kind == DerivationKind::LocalGuess && outputs.is_empty() {
            self.forget_loop_member(deriv);
            false
        } else {
            self.ran_on_loop(deriv)
        };
        PreparedRecord {
            id,
            deriv,
            last_ran_at: self.last_ran_at(deriv),
            reads,
            keeps_reads,
            dropped_reads,
            outputs,
        }
    }

    /// Files what diffing a record found but for the changes to its reads'
    /// readers, which it returns in the order they apply, with the facts the
    /// record no longer produces.
    fn finish_kept(
        &mut self,
        diffed: DiffedRecord,
        released: &mut Vec<KeyIdx>,
        unsorted_files: Option<&mut FxHashSet<FileId>>,
        collect_dropped: bool,
        mut dropped_producers: Option<&mut FxHashMap<KeyIdx, Vec<DerivationId>>>,
        withdrawn: &mut Vec<Withdrawn>,
    ) -> (Vec<HashedKey>, Vec<(KeyIdx, ReaderOp)>) {
        withdrawn.extend(diffed.withdrawn());
        let DiffedRecord {
            id,
            deriv,
            last_ran_at,
            ops,
            unread,
            kept: slots,
            dropped_reads,
            added,
            dropped,
            record,
        } = diffed;
        if !slots.is_empty() {
            let read_at = last_ran_at;
            self.kept_reads.insert(deriv, KeptOnLoop { slots, read_at });
            self.kept_since.push(deriv);
        }
        for key in added {
            self.produce(key, deriv, id.file_id);
        }
        let dropped = if collect_dropped {
            dropped
                .into_iter()
                .map(|key| {
                    if let Some(map) = dropped_producers.as_deref_mut() {
                        map.entry(key).or_default().push(id);
                    }
                    let fact = HashedKey::new(self.key(key).clone());
                    self.unproduce(key, deriv, id.file_id);
                    released.push(key);
                    fact
                })
                .collect()
        } else {
            for key in dropped {
                if let Some(map) = dropped_producers.as_deref_mut() {
                    map.entry(key).or_default().push(id);
                }
                self.unproduce(key, deriv, id.file_id);
                released.push(key);
            }
            Vec::new()
        };
        // Only now: a key this evaluation stopped reading may be one it
        // started producing.
        released.extend(unread);
        released.extend(dropped_reads);
        if let Some(record) = record
            && self.derivations[deriv as usize]
                .record
                .replace(record)
                .is_none()
        {
            let derivs = self.by_file.entry(id.file_id).or_default();
            if derivs.last().copied() < Some(deriv) {
                derivs.push(deriv);
            } else if let Some(unsorted_files) = unsorted_files {
                derivs.push(deriv);
                unsorted_files.insert(id.file_id);
            } else if let Err(at) = derivs.binary_search(&deriv) {
                derivs.insert(at, deriv);
            }
        }
        (dropped, ops)
    }

    /// Forgets every derivation of `file_ids`, returning each with the facts
    /// it produced, in derivation order.
    #[cfg(test)]
    pub fn remove_files(&mut self, file_ids: &[FileId]) -> Vec<(DerivationId, Box<[HashedKey]>)> {
        self.replace_file_derivations(file_ids, &FxHashMap::default())
    }

    /// [`Self::remove_files`], but each derivation in `keep` stays, with its
    /// record, under the id it maps to. What its record names moves with
    /// [`Self::apply_edits`].
    pub fn replace_file_derivations(
        &mut self,
        file_ids: &[FileId],
        keep: &FxHashMap<DerivationId, DerivationId>,
    ) -> Vec<(DerivationId, Box<[HashedKey]>)> {
        let mut kept = Vec::with_capacity(keep.len());
        let mut leaving = Vec::new();
        for file_id in file_ids {
            self.file_fact_revisions.remove(file_id);
            self.diagnosed_parts.remove(file_id);
            self.moved_own.remove(file_id);
            self.moved_foreign.remove(file_id);
            self.own_source_outputs.remove(file_id);
            let derivs = self.by_file.remove(file_id).unwrap_or_default();
            let mut staying = Vec::new();
            for deriv in derivs {
                let id = self.derivations[deriv as usize].id;
                match keep.get(&id) {
                    Some(moved) => {
                        kept.push((deriv, id, *moved));
                        staying.push(deriv);
                    }
                    None => leaving.push(deriv),
                }
            }
            if !staying.is_empty() {
                self.by_file.insert(*file_id, staying);
            }
        }
        // One id's new place can be another's old one, so every id leaves the
        // table before any takes its new place.
        for (deriv, old, _) in &kept {
            self.deriv_slots.remove(deriv_hash(old), *deriv);
        }
        for (deriv, _, moved) in &kept {
            self.derivations[*deriv as usize].id = *moved;
        }
        let removed = self.remove_derivations(leaving);
        let derivations = &self.derivations;
        for (deriv, _, moved) in &kept {
            self.deriv_slots.insert(deriv_hash(moved), *deriv, |deriv| {
                deriv_hash(&derivations[deriv as usize].id)
            });
        }
        removed
    }

    /// Forgets `ids`, returning each with the facts it produced, in derivation
    /// order.
    pub fn detach_derivations(
        &mut self,
        ids: &[DerivationId],
    ) -> Vec<(DerivationId, Box<[HashedKey]>)> {
        let derivs = ids.iter().filter_map(|id| self.deriv_slot(id)).collect();
        self.remove_derivations(derivs)
    }

    fn remove_derivations(
        &mut self,
        derivs: Vec<DerivIdx>,
    ) -> Vec<(DerivationId, Box<[HashedKey]>)> {
        use rayon::prelude::*;
        // Each key's readers lose every derivation at once. A key a derivation
        // detached later still reads stays filed until then, as detaching them
        // one at a time leaves it.
        let mut leaving = derivs
            .iter()
            .flat_map(|deriv| {
                self.derivations[*deriv as usize]
                    .record
                    .iter()
                    .flat_map(|record| record.reads())
                    .map(|key| (key, *deriv))
            })
            .collect::<Vec<_>>();
        leaving.par_sort_unstable();
        let mut candidate_slots = leaving
            .chunk_by(|(left, _), (right, _)| left == right)
            .map(|same_key| same_key[0].0)
            .collect::<Vec<_>>();
        let ops = crate::par::map(leaving, |(slot, deriv)| (slot, ReaderOp::Remove(deriv)));
        apply_reader_ops(&mut self.table.keys, vec![ops], true);
        let mut removed: Vec<_> = derivs
            .into_iter()
            .map(|deriv| {
                let id = self.derivations[deriv as usize].id;
                (id, self.detach(deriv, &mut candidate_slots))
            })
            .collect();
        self.release_slots(candidate_slots);
        removed.sort_by_key(|entry| entry.0);
        removed
    }

    /// Has the record of `id` hold `reads` besides its own, each with the
    /// fingerprint of the value it saw. A read it holds already keeps what it
    /// saw.
    pub(crate) fn add_reads(&mut self, id: DerivationId, reads: &[(HashedKey, Fingerprint)]) {
        let Some(deriv) = self.deriv_slot(&id) else {
            return;
        };
        let Some(record) = self.derivations[deriv as usize].record.as_ref() else {
            return;
        };
        let mut slots = record.reads().collect::<Vec<_>>();
        let held = slots.len();
        let outputs = record.outputs().collect::<Vec<_>>();
        let now = super::new_stamp();
        for (key, seen) in reads {
            let slot = self.intern_key(key.clone(), now);
            if !slots[..held].contains(&slot) {
                self.table.keys[slot as usize].readers.insert(deriv, *seen);
                slots.push(slot);
            }
        }
        if slots.len() > held {
            slots.sort_unstable();
            self.derivations[deriv as usize].record =
                Some(Record::new(slots.into_iter(), &outputs));
        }
    }

    /// The derivations of other files that produced a key owned by `file_id`.
    pub fn foreign_producers(&self, file_id: FileId) -> Vec<DerivationId> {
        let mut ids: Vec<_> = self
            .foreign_producers
            .get(&file_id)
            .into_iter()
            .flat_map(FxHashMap::keys)
            .map(|deriv| self.derivations[*deriv as usize].id)
            .collect();
        ids.sort();
        ids
    }

    /// The derivations whose recorded read of `key` no longer holds:
    /// `holds(seen)` says whether the value a reader saw is still current.
    #[cfg(test)]
    pub(crate) fn stale_readers<'a>(
        &'a self,
        key: &HashedKey,
        holds: impl Fn(Fingerprint) -> bool + 'a,
    ) -> impl Iterator<Item = DerivationId> + 'a {
        self.stale_readers_seen(key, holds).map(|(id, _)| id)
    }

    /// [`Self::stale_readers`], each with the fingerprint it saw.
    pub fn stale_readers_seen<'a>(
        &'a self,
        key: &HashedKey,
        holds: impl Fn(Fingerprint) -> bool + 'a,
    ) -> impl Iterator<Item = (DerivationId, Fingerprint)> + 'a {
        self.table
            .find(key)
            .map(|slot| self.stale_readers_seen_slot(slot, holds))
            .into_iter()
            .flatten()
    }

    /// Slot-indexed counterpart of [`Self::stale_readers_seen`].
    pub fn stale_readers_seen_slot<'a>(
        &'a self,
        slot: KeyIdx,
        holds: impl Fn(Fingerprint) -> bool + 'a,
    ) -> impl Iterator<Item = (DerivationId, Fingerprint)> + 'a {
        let groups = self.table.keys[slot as usize].readers.groups();
        let (as_filed, across_edits) = if self.edits_at.is_empty() {
            let stale = groups
                .filter(move |(seen, _)| !holds(*seen))
                .flat_map(|(seen, derivs)| derivs.iter().map(move |deriv| (deriv, seen)));
            (Some(stale), Vec::new())
        } else {
            (None, self.stale_across_edits(slot, groups, holds))
        };
        as_filed
            .into_iter()
            .flatten()
            .chain(across_edits)
            .map(|(deriv, seen)| (self.derivations[deriv as usize].id, seen))
    }

    /// The readers of `slot` among `groups` whose reads `holds` rejects, each
    /// told from which side of the edits noted it saw what it did.
    fn stale_across_edits<'a>(
        &self,
        slot: KeyIdx,
        groups: impl Iterator<Item = (Fingerprint, GroupReaders<'a>)>,
        holds: impl Fn(Fingerprint) -> bool,
    ) -> Vec<(DerivIdx, Fingerprint)> {
        let mut stale = Vec::new();
        for (held, derivs) in groups {
            let mut judged: Option<(u32, Fingerprint, bool)> = None;
            for deriv in derivs.iter() {
                let edits = self.edits_before(slot, deriv);
                let (_, seen, holds) = match judged {
                    Some(judged) if judged.0 == edits => judged,
                    _ => {
                        let seen = super::seen_after(edits, held);
                        *judged.insert((edits, seen, holds(seen)))
                    }
                };
                if !holds {
                    stale.push((deriv, seen));
                }
            }
        }
        stale
    }

    #[inline]
    fn has_cached_fingerprint(&self, slot: KeyIdx) -> bool {
        self.table
            .fp_cache
            .get_existing(slot as usize)
            .is_some_and(|fp| fp.get().is_some())
    }

    /// Takes, on worker threads, the fingerprint of every key the records of
    /// `ids` read, so the checks that follow find each cached. Query outputs
    /// are left to the checks, as taking one may compute the query.
    pub fn warm_reads(
        &self,
        ids: impl Iterator<Item = DerivationId>,
        fingerprint: impl Fn(&FactKey) -> Fingerprint + Sync,
    ) {
        if !self.table.fp_cache_enabled {
            return;
        }
        let slots = ids
            .filter_map(|id| self.record(id))
            .flat_map(|(_, record)| record.reads())
            .filter(|&slot| !self.table.is_query(slot) && !self.has_cached_fingerprint(slot))
            .collect();
        self.warm_slots(slots, fingerprint);
    }

    fn warm_slots(
        &self,
        mut slots: Vec<KeyIdx>,
        fingerprint: impl Fn(&FactKey) -> Fingerprint + Sync,
    ) {
        if slots.is_empty() {
            return;
        }
        slots.sort_unstable();
        slots.dedup();
        crate::par::for_each(slots, |slot| {
            self.slot_fingerprint(slot, &fingerprint);
        });
    }

    /// Whether what `id` last did is recorded and kept.
    pub(crate) fn stands(&self, id: DerivationId) -> bool {
        self.contains(id)
            && (id.kind != DerivationKind::Diagnostics || self.holds_diagnostics(id.file_id))
    }

    /// Whether any read `id` last made no longer holds: it saw another
    /// fingerprint than the key's current one, and `holds_moved` does not
    /// excuse the difference.
    pub fn is_stale(
        &self,
        id: DerivationId,
        fingerprint: impl Fn(&FactKey) -> Fingerprint,
        holds_moved: impl Fn(&HashedKey, Fingerprint) -> bool,
    ) -> bool {
        let Some((deriv, record)) = self.record(id).filter(|_| self.stands(id)) else {
            return true;
        };
        record.reads().any(|slot| {
            let seen = self.seen(slot, deriv);
            seen != self.as_seen_now(self.slot_fingerprint(slot, &fingerprint))
                && !holds_moved(&HashedKey::new(self.key(slot).clone()), seen)
        })
    }

    /// `id`'s recorded reads by slot, with what it saw of each.
    pub fn recorded_slots(&self, id: DerivationId) -> Vec<(KeyIdx, Fingerprint)> {
        self.record(id)
            .map(|(deriv, record)| {
                record
                    .reads()
                    .map(|slot| (slot, self.seen(slot, deriv)))
                    .collect()
            })
            .unwrap_or_default()
    }

    /// How many reads `id` last made.
    pub(crate) fn recorded_len(&self, id: DerivationId) -> usize {
        self.record(id).map_or(0, |(_, record)| record.reads_len())
    }

    /// [`Self::recorded_slots`] of the slots among `slots`.
    pub(crate) fn recorded_slots_among(
        &self,
        id: DerivationId,
        slots: &FxHashSet<KeyIdx>,
    ) -> Vec<(KeyIdx, Fingerprint)> {
        self.record(id)
            .into_iter()
            .flat_map(|(deriv, record)| record.reads().map(move |slot| (slot, deriv)))
            .filter(|(slot, _)| slots.contains(slot))
            .map(|(slot, deriv)| (slot, self.seen(slot, deriv)))
            .collect()
    }

    /// Adds to `slots` those a write of `key` moves: its own, and those of
    /// the keys read out of it.
    pub(crate) fn add_written_slots(&self, key: &HashedKey, slots: &mut FxHashSet<KeyIdx>) {
        if let Some(slot) = self.table.find(key) {
            slots.insert(slot);
            slots.extend(self.table.derived_slots_of(slot, key.key()));
        }
    }

    /// The reads `id` last recorded of the keys in `written`, by slot, with
    /// what it saw of each.
    pub(crate) fn reads_among<'a>(
        &'a self,
        id: DerivationId,
        written: &'a FxHashSet<KeyIdx>,
    ) -> impl Iterator<Item = (KeyIdx, &'a FactKey, Fingerprint)> + 'a {
        self.record(id)
            .into_iter()
            .flat_map(|(deriv, record)| record.reads().map(move |slot| (slot, deriv)))
            .filter(|(slot, _)| written.contains(slot))
            .map(|(slot, deriv)| (slot, self.table.key(slot), self.seen(slot, deriv)))
    }

    /// The keys `id` last read.
    pub fn reads_of(&self, id: DerivationId) -> impl Iterator<Item = &FactKey> + '_ {
        self.record(id)
            .into_iter()
            .flat_map(|(_, record)| record.reads())
            .map(|key| self.key(key))
    }

    /// Records that `id` saw each fingerprint of `moved` of its slot.
    pub fn set_fingerprints(&mut self, id: DerivationId, moved: Vec<(KeyIdx, Fingerprint)>) {
        let Some(deriv) = self.deriv_slot(&id) else {
            return;
        };
        for (slot, fingerprint) in moved {
            self.table.keys[slot as usize]
                .readers
                .insert(deriv, fingerprint);
        }
        if !self.edits_at.is_empty() {
            *self.followed_at.slot_mut(deriv as usize) = self.clears;
        }
    }

    /// Has the reads of each of `moved`, keys with what each held before every
    /// edit noted, oldest first, and holds now, see what it holds now if they
    /// saw what it held, and nothing it can come to hold if they did not: what
    /// they saw names positions of a text that is gone.
    pub(crate) fn follow_edits(&mut self, moved: Vec<(HashedKey, Vec<Fingerprint>, Fingerprint)>) {
        for (key, held, now) in moved {
            let Some(slot) = self.table.find(&key) else {
                continue;
            };
            let sees = |seen, deriv| {
                let edits = self.edits_before(slot, deriv);
                match held.get(edits as usize) {
                    Some(held) if *held != now && seen == *held => now,
                    Some(held) if *held != now => super::UNSEEN,
                    _ => seen,
                }
            };
            let mut whole = Vec::new();
            let mut parted = Vec::new();
            for (seen, derivs) in self.table.keys[slot as usize].readers.groups() {
                let sees = derivs
                    .iter()
                    .map(|deriv| (deriv, sees(seen, deriv)))
                    .collect::<Vec<_>>();
                let first = sees.first().map_or(seen, |(_, sees)| *sees);
                if sees.iter().any(|(_, sees)| *sees != first) {
                    parted.extend(sees);
                } else if first != seen {
                    whole.push((seen, first));
                }
            }
            // The group that saw what the key holds now by chance leaves it
            // before those that follow the edits join it.
            whole.sort_by_key(|(_, sees)| *sees != super::UNSEEN);
            let readers = &mut self.table.keys[slot as usize].readers;
            for (seen, sees) in whole {
                readers.relabel(seen, sees);
            }
            for (deriv, sees) in parted {
                readers.insert(deriv, sees);
            }
        }
        self.note_all_followed();
    }

    /// Whether a derivation reads `key`.
    pub(crate) fn is_read(&self, key: &HashedKey) -> bool {
        self.table
            .find(key)
            .is_some_and(|slot| !self.table.keys[slot as usize].readers.is_empty())
    }

    /// Every live key owned by one of `files` that has readers or derived keys.
    /// File-owned `Source` outputs are not stored in `Source`'s record, so
    /// removal snapshots them from the live read keys in the table instead.
    pub fn file_owned_read_keys(&mut self, files: &FxHashSet<FileId>) -> Vec<HashedKey> {
        if files.is_empty() || self.table.keys.is_empty() {
            return Vec::new();
        }
        let slots = self.table.positional_slots(files);
        slots
            .into_iter()
            .filter_map(|slot| {
                let entry = &self.table.keys[slot as usize];
                let key = entry.key.as_ref()?;
                let owned = key
                    .owning_file()
                    .is_some_and(|file_id| files.contains(&file_id));
                let observed = !entry.readers.is_empty() || self.table.derived.contains_key(&slot);
                (owned && observed).then(|| HashedKey::new(key.clone()))
            })
            .collect()
    }

    /// Renames every recorded read and write of a key `edits` moved to the
    /// key's new position, keeping the fingerprint the reader saw.
    pub fn apply_edits(&mut self, edits: &EditMaps) -> AppliedEdits {
        use rayon::prelude::*;
        let files: FxHashSet<FileId> = edits.files().collect();
        let positional = crate::profile::phase("rename reads: positional slots", || {
            self.table.positional_slots(&files)
        });
        let mapped = crate::profile::phase("rename reads: map keys", || {
            let keys = &self.table.keys;
            let marks = &self.table.marks;
            positional
                .par_iter()
                .filter_map(|slot| {
                    let entry = &keys[*slot as usize];
                    let key = entry.key.as_ref().filter(|_| {
                        !entry.readers.is_empty()
                            || (marks[*slot as usize] & NO_PRODUCER) != NO_PRODUCER
                    })?;
                    match edits.map_key(key) {
                        Some(moved) if moved == *key => None,
                        moved => Some((*slot, moved.map(HashedKey::new))),
                    }
                })
                .collect::<Vec<_>>()
        });
        let mapped_keys = mapped.len();
        let mut sources = Vec::new();
        let mut new_keys = Vec::new();
        let mut lost = Vec::new();
        let mut lost_owners = Vec::new();
        for (slot, moved) in mapped {
            match moved {
                Some(moved) => {
                    sources.push(slot);
                    new_keys.push(moved);
                }
                None => {
                    let entry = &self.table.keys[slot as usize];
                    lost_owners.extend(entry.key.as_ref().and_then(FactKey::owning_file));
                    lost.extend(
                        entry
                            .readers
                            .iter()
                            .map(|(_, deriv)| self.derivations[deriv as usize].id),
                    );
                }
            }
        }
        lost.sort();
        lost.dedup();
        let moved_to = crate::par::map_ref(&new_keys, 1, HashedKey::clone);
        // Every moved key gives up its readers and producers before any takes
        // new ones: positions shift in chains, where one key's new place is
        // another's old one.
        let taken = sources
            .iter()
            .map(|slot| std::mem::take(&mut self.table.keys[*slot as usize].readers))
            .collect::<Vec<_>>();
        let produced = sources
            .iter()
            .map(|slot| {
                let producers = self.table.producers(*slot).collect::<Vec<_>>();
                for deriv in &producers {
                    self.unproduce(*slot, *deriv, self.derivations[*deriv as usize].id.file_id);
                }
                producers
            })
            .collect::<Vec<_>>();
        let now = super::new_stamp();
        let targets = crate::profile::phase("rename reads: intern moved keys", || {
            new_keys
                .into_iter()
                .map(|key| self.table.intern(key, now))
                .collect::<Vec<_>>()
        });
        let (edges, rewritten) = crate::profile::phase("rename reads: rewrite records", || {
            let mut moves = sources
                .par_iter()
                .zip(&targets)
                .zip(&taken)
                .flat_map_iter(|((source, target), readers)| {
                    let (source, target) = (*source, *target);
                    readers
                        .iter()
                        .map(move |(_, deriv)| (deriv, source, target))
                })
                .collect::<Vec<_>>();
            moves.par_sort_unstable();
            let (derivations, diagnosed_parts) = (&self.derivations, &self.diagnosed_parts);
            let kept_reads = &self.kept_reads;
            let rewritten = moves
                .par_chunk_by(|left, right| left.0 == right.0)
                .map_init(
                    || {
                        (
                            Vec::<(KeyIdx, KeyIdx)>::new(),
                            Vec::<KeyIdx>::new(),
                            Vec::<KeyIdx>::new(),
                            Vec::<KeyIdx>::new(),
                        )
                    },
                    |(shifts, kept, renamed, merged), group| {
                        let deriv = group[0].0;
                        let DerivSlot { id, record } = &derivations[deriv as usize];
                        let record = record.as_ref()?;
                        shifts.clear();
                        shifts.extend(group.iter().map(|&(_, source, target)| (source, target)));
                        rename_slots_into(record.reads(), shifts, kept, renamed, merged);
                        let renamed = |slot| {
                            shifts
                                .binary_search_by_key(&slot, |(source, _)| *source)
                                .map_or(slot, |at| shifts[at].1)
                        };
                        let parts = (id.kind == DerivationKind::Diagnostics)
                            .then(|| diagnosed_parts.get(&id.file_id)?.as_deref())
                            .flatten()
                            .map(|parts| {
                                let reads = record.reads().map(renamed);
                                (id.file_id, Arc::new(parts.reordered(reads)))
                            });
                        let on_loop = kept_reads
                            .get(&deriv)
                            .map(|on_loop| on_loop.renamed(record.reads(), renamed));
                        Some((
                            deriv,
                            record.with_reads(merged),
                            merged.len(),
                            parts,
                            on_loop,
                        ))
                    },
                )
                .flatten()
                .collect::<Vec<_>>();
            (moves.len(), rewritten)
        });
        let rewrite_stats = crate::profile::phase_enabled().then(|| {
            let reads = rewritten.iter().map(|(_, _, len, ..)| *len).sum::<usize>();
            (rewritten.len(), reads)
        });
        for (deriv, new_record, _, parts, on_loop) in rewritten {
            if let Some((file_id, parts)) = parts {
                self.diagnosed_parts.insert(file_id, Some(parts));
            }
            if let Some(on_loop) = on_loop {
                self.kept_reads.insert(deriv, on_loop);
            }
            if let Some(record) = self.derivations[deriv as usize].record.as_mut() {
                *record = new_record;
            }
        }
        let mut output_moves = sources
            .iter()
            .zip(&targets)
            .zip(&produced)
            .flat_map(|((source, target), producers)| {
                producers
                    .iter()
                    .map(move |deriv| (*deriv, *source, *target))
            })
            .collect::<Vec<_>>();
        output_moves.sort_unstable();
        for group in output_moves.chunk_by(|left, right| left.0 == right.0) {
            let deriv = group[0].0;
            let shifts = group
                .iter()
                .map(|&(_, source, target)| (source, target))
                .collect::<Vec<_>>();
            if let Some(record) = self.derivations[deriv as usize].record.as_mut() {
                *record = record.with_outputs(&renamed_slots(record.outputs(), &shifts));
            }
        }
        for (target, producers) in targets.iter().zip(produced) {
            for deriv in producers {
                self.produce(*target, deriv, self.derivations[deriv as usize].id.file_id);
            }
        }
        let moved = targets.len();
        crate::profile::phase("rename reads: file readers", || {
            for (target, readers) in targets.into_iter().zip(taken) {
                let filed = &mut self.table.keys[target as usize].readers;
                if filed.is_empty() {
                    *filed = readers;
                } else {
                    for (seen, deriv) in readers.iter() {
                        filed.insert(deriv, seen);
                    }
                }
            }
        });
        crate::profile::phase("rename reads: release vacated", || {
            self.release_keys(sources)
        });
        if let Some((records, reads)) = rewrite_stats {
            eprintln!(
                "[phase] rename reads: {} positional keys, {moved} moved, {} lost, {edges} reader edges, {records} records rewritten over {reads} reads, {} key slots ({} free)",
                positional.len(),
                mapped_keys - moved,
                self.table.keys.len(),
                self.table.free_keys.len()
            );
        }
        lost_owners.sort_unstable();
        lost_owners.dedup();
        AppliedEdits {
            lost,
            moved: moved_to,
            lost_owners,
        }
    }

    /// Every key some derivation read.
    #[cfg(test)]
    pub fn read_keys(&self) -> impl Iterator<Item = &FactKey> {
        self.table
            .keys
            .iter()
            .filter(|slot| !slot.readers.is_empty())
            .filter_map(|slot| slot.key.as_ref())
    }

    /// Every derivation with a record.
    #[cfg(test)]
    pub fn derivations(&self) -> impl Iterator<Item = DerivationId> + '_ {
        self.derivations
            .iter()
            .filter(|slot| slot.record.is_some())
            .map(|slot| slot.id)
    }

    /// `ids`, what evaluates each, and every derivation that shares a primary
    /// output key with one of them, transitively, in canonical order, walking
    /// slots directly without cloning or hashing fact keys.
    pub fn co_producers_of(
        &self,
        ids: impl IntoIterator<Item = DerivationId>,
    ) -> Vec<DerivationId> {
        let mut group = Vec::new();
        let mut seen = FxHashSet::<DerivIdx>::default();
        let mut pending = Vec::new();
        for id in ids {
            group.push(id);
            let evaluator = id.evaluator();
            if evaluator != id {
                group.push(evaluator);
            }
            if let Some(slot) = self.deriv_slot(&id)
                && seen.insert(slot)
            {
                pending.push(slot);
            }
        }
        while let Some(deriv) = pending.pop() {
            let Some(record) = self.derivations[deriv as usize].record.as_ref() else {
                continue;
            };
            for key_slot in record.outputs() {
                if !self.key(key_slot).is_primary() {
                    continue;
                }
                for producer in self.table.producers(key_slot) {
                    let prod_id = self.derivations[producer as usize].id;
                    if prod_id.kind != DerivationKind::Source && seen.insert(producer) {
                        group.push(prod_id);
                        pending.push(producer);
                    }
                }
            }
        }
        group.sort_unstable();
        group.dedup();
        group
    }

    /// Keeps only the loops in `loops` none of whose members is downstream of
    /// any output of `upstream` through derivations accepted by `follows`.
    pub fn filter_loops_not_downstream_of_derivs(
        &self,
        upstream: impl IntoIterator<Item = DerivationId>,
        loops: Vec<Vec<DerivationId>>,
        follows: impl Fn(DerivationKind) -> bool,
    ) -> Vec<Vec<DerivationId>> {
        let mut loops_of = FxHashMap::<DerivIdx, SmallSlots>::default();
        let mut pending_loops = Vec::with_capacity(loops.len());
        let mut remaining = 0usize;
        for lp in &loops {
            let idx = u32::try_from(pending_loops.len()).expect("fewer than 2^32 loops");
            let mut has_slot = false;
            for slot in lp.iter().filter_map(|member| self.deriv_slot(member)) {
                loops_of.entry(slot).or_default().push(idx);
                has_slot = true;
            }
            pending_loops.push(has_slot);
            remaining += usize::from(has_slot);
        }
        if remaining == 0 {
            return loops;
        }
        let mut marked = vec![false; self.derivations.len()];
        let mut seen_slots = vec![0u64; self.table.keys.len().div_ceil(64)];
        let mut pending = Vec::new();
        let mut on_mark = |deriv: DerivIdx| -> ControlFlow<()> {
            if let Some(loop_idxs) = loops_of.get(&deriv) {
                for &idx in loop_idxs.as_slice() {
                    remaining -= usize::from(std::mem::take(&mut pending_loops[idx as usize]));
                }
            }
            if remaining == 0 {
                ControlFlow::Break(())
            } else {
                ControlFlow::Continue(())
            }
        };
        'walk: {
            for id in upstream {
                let Some(deriv) = self.deriv_slot(&id) else {
                    continue;
                };
                let Some(record) = self.derivations[deriv as usize].record.as_ref() else {
                    continue;
                };
                for output in record.outputs() {
                    if self
                        .mark_readers(
                            output,
                            &mut seen_slots,
                            &mut marked,
                            &mut pending,
                            &follows,
                            &mut on_mark,
                        )
                        .is_break()
                    {
                        break 'walk;
                    }
                }
            }
            let _ = self.mark_downstream(
                &mut seen_slots,
                &mut marked,
                pending,
                &follows,
                &mut on_mark,
            );
        }
        loops
            .into_iter()
            .filter(|lp| {
                !lp.iter()
                    .any(|member| self.deriv_slot(member).is_some_and(|d| marked[d as usize]))
            })
            .collect()
    }

    /// Marks, from the marked derivations in `pending`, every derivation of
    /// the kinds `follows` accepts that reads what a marked one writes, calling
    /// `on_mark` on each as it is marked; stops as soon as `on_mark` breaks.
    fn mark_downstream(
        &self,
        seen_slots: &mut [u64],
        marked: &mut [bool],
        mut pending: Vec<DerivIdx>,
        follows: &impl Fn(DerivationKind) -> bool,
        on_mark: &mut impl FnMut(DerivIdx) -> ControlFlow<()>,
    ) -> ControlFlow<()> {
        while let Some(deriv) = pending.pop() {
            let Some(record) = self.derivations[deriv as usize].record.as_ref() else {
                continue;
            };
            for output in record.outputs() {
                self.mark_readers(output, seen_slots, marked, &mut pending, follows, on_mark)?;
            }
        }
        ControlFlow::Continue(())
    }

    /// Marks the unmarked readers of `slot`, and of the keys read out of it,
    /// of the kinds `follows` accepts, adds them to `pending`, and calls
    /// `on_mark` on each as it is marked; stops as soon as `on_mark` breaks.
    fn mark_readers(
        &self,
        slot: KeyIdx,
        seen_slots: &mut [u64],
        marked: &mut [bool],
        pending: &mut Vec<DerivIdx>,
        follows: &impl Fn(DerivationKind) -> bool,
        on_mark: &mut impl FnMut(DerivIdx) -> ControlFlow<()>,
    ) -> ControlFlow<()> {
        let derived = self
            .table
            .derived
            .get(&slot)
            .map_or(&[][..], |derived| derived.slots.as_slice());
        for &slot in std::iter::once(&slot).chain(derived) {
            let word = &mut seen_slots[slot as usize >> 6];
            let mask = 1u64 << (slot & 63);
            if *word & mask != 0 {
                continue;
            }
            *word |= mask;
            for (_, readers) in self.table.keys[slot as usize].readers.groups() {
                for reader in readers.iter() {
                    if !marked[reader as usize]
                        && follows(self.derivations[reader as usize].id.kind)
                    {
                        marked[reader as usize] = true;
                        pending.push(reader);
                        on_mark(reader)?;
                    }
                }
            }
        }
        ControlFlow::Continue(())
    }

    /// The loops that hold one of `roots`, among the derivations of the kinds
    /// `follows` accepts, that `selects`, and that read, through what they
    /// read, from no other such loop: each set of two or more of them that
    /// read, through one another, what each writes, members sorted. None once
    /// `stop` is requested.
    pub fn read_loops(
        &self,
        roots: impl IntoIterator<Item = DerivationId>,
        follows: impl Fn(DerivationKind) -> bool + Sync,
        selects: impl FnMut(&[DerivationId]) -> bool,
        stop: &Stop,
    ) -> Vec<Vec<DerivationId>> {
        self.read_loops_along_writes(roots, follows, selects, NODES_PER_JOB, stop)
    }

    /// [`Self::read_loops`] along what each derivation writes: worker threads
    /// list what the derivations downstream of `roots` reach, at least
    /// `per_job` of them each, and one walk over the lists finds the loops.
    /// Those roots read nothing from, through what they read, are left out
    /// once a walk the other way, kept as long as the first, has found all
    /// they do.
    fn read_loops_along_writes(
        &self,
        roots: impl IntoIterator<Item = DerivationId>,
        follows: impl Fn(DerivationKind) -> bool + Sync,
        mut selects: impl FnMut(&[DerivationId]) -> bool,
        per_job: usize,
        stop: &Stop,
    ) -> Vec<Vec<DerivationId>> {
        const UNVISITED: u32 = 0;
        const FINISHED: u32 = u32::MAX;
        let roots = roots
            .into_iter()
            .filter_map(|root| self.deriv_slot(&root))
            .collect::<Vec<_>>();
        if roots.is_empty() {
            return Vec::new();
        }
        let walk = self.walk_along_writes(&roots, follows, per_job, stop);
        // Tarjan's algorithm: a row is numbered as it is visited, from one,
        // until its component is known, and `low` holds the lowest number it
        // reaches.
        let mut numbers = vec![UNVISITED; walk.nodes.len()];
        let mut low = vec![UNVISITED; walk.nodes.len()];
        let mut last_number = UNVISITED;
        let mut stack = Vec::<usize>::new();
        let mut calls = Vec::<(usize, usize)>::new();
        let mut selected = Vec::<Vec<usize>>::new();
        let mut loops = Vec::new();
        for root in 0..walk.nodes.len() {
            if numbers[root] != UNVISITED {
                continue;
            }
            let mut next = Some(root);
            loop {
                if let Some(row) = next.take() {
                    if stop.requested() {
                        return Vec::new();
                    }
                    last_number += 1;
                    numbers[row] = last_number;
                    low[row] = last_number;
                    stack.push(row);
                    calls.push((row, walk.reached_by(row).start));
                }
                let Some((row, at)) = calls.last_mut() else {
                    break;
                };
                let row = *row;
                if *at < walk.ends[row] {
                    let reached = walk.reached[*at] as usize;
                    *at += 1;
                    match numbers[reached] {
                        UNVISITED if walk.reached_by(reached).is_empty() => {
                            numbers[reached] = FINISHED;
                        }
                        UNVISITED => next = Some(reached),
                        FINISHED => {}
                        number => low[row] = low[row].min(number),
                    }
                    continue;
                }
                calls.pop();
                if low[row] != numbers[row] {
                    if let Some((parent, _)) = calls.last() {
                        low[*parent] = low[*parent].min(low[row]);
                    }
                    continue;
                }
                let first = stack
                    .iter()
                    .rposition(|member| *member == row)
                    .expect("on the stack");
                let members = &stack[first..];
                for member in members {
                    numbers[*member] = FINISHED;
                }
                let mut component = members
                    .iter()
                    .filter_map(|member| match Reached::from_code(walk.nodes[*member]) {
                        Reached::Reader(deriv) => Some(self.derivations[deriv as usize].id),
                        Reached::Shared(_) => None,
                    })
                    .collect::<Vec<_>>();
                if component.len() > 1 && members.iter().any(|member| *member < walk.roots) {
                    component.sort_unstable();
                    if selects(&component) {
                        selected.push(members.to_vec());
                        loops.push(component);
                    }
                }
                stack.truncate(first);
            }
        }
        if loops.len() > 1 {
            let mut downstream = walk.downstream_of_others(&selected).into_iter();
            loops.retain(|_| !downstream.next().expect("an answer per loop"));
        }
        loops.sort_unstable();
        loops
    }

    /// What `roots` reach along what each derivation writes, through
    /// derivations of the kinds `follows` accepts: worker threads take at
    /// least `per_job` of those each step reaches first.
    fn walk_along_writes(
        &self,
        roots: &[DerivIdx],
        follows: impl Fn(DerivationKind) -> bool + Sync,
        per_job: usize,
        stop: &Stop,
    ) -> WrittenWalk {
        use rayon::prelude::*;
        use std::collections::hash_map::Entry;
        assert!(
            self.derivations.len().max(self.table.keys.len()) <= SHARED_NODE as usize,
            "every slot fits a node code"
        );
        let claims = (0..self.derivations.len().div_ceil(64))
            .map(|_| AtomicU64::new(0))
            .collect::<Vec<_>>();
        let shared_claims = (0..self.table.keys.len().div_ceil(64))
            .map(|_| AtomicU64::new(0))
            .collect::<Vec<_>>();
        let claimed = |deriv: DerivIdx| {
            claims[deriv as usize >> 6].load(Ordering::Relaxed) & (1u64 << (deriv & 63)) != 0
        };
        let claim = |deriv: DerivIdx| {
            let mask = 1u64 << (deriv & 63);
            claims[deriv as usize >> 6].fetch_or(mask, Ordering::Relaxed) & mask == 0
        };
        let claim_shared = |slot: KeyIdx| {
            let mask = 1u64 << (slot & 63);
            shared_claims[slot as usize >> 6].fetch_or(mask, Ordering::Relaxed) & mask == 0
        };
        let has_outputs = |deriv: DerivIdx| {
            self.derivations[deriv as usize]
                .record
                .as_ref()
                .is_some_and(|record| record.outputs().next().is_some())
        };
        let mut upstream = UpstreamWalk::from(self, roots);
        let expand = |nodes: &[u32], upstream: &UpstreamWalk| {
            let mut step = WalkStep::default();
            for node in nodes {
                let node = Reached::from_code(*node);
                let left_out = matches!(node, Reached::Reader(deriv) if upstream.leaves_out(deriv));
                if left_out || stop.requested() {
                    step.ends.push(step.reached.len());
                    continue;
                }
                for next in self.reached_from(node) {
                    match next {
                        Reached::Reader(reader) => {
                            if upstream.leaves_out(reader) {
                                continue;
                            }
                            if !claimed(reader) {
                                if !follows(self.derivations[reader as usize].id.kind)
                                    || !has_outputs(reader)
                                {
                                    continue;
                                }
                                if claim(reader) {
                                    step.claimed.push(reader);
                                }
                            }
                        }
                        Reached::Shared(slot) => {
                            if claim_shared(slot) {
                                step.shared.push(slot);
                            }
                        }
                    }
                    step.reached.push(next.code());
                }
                step.ends.push(step.reached.len());
            }
            step
        };
        let mut nodes = Vec::new();
        let mut deriv_rows = vec![0u32; self.derivations.len()];
        let mut shared_rows = FxHashMap::<KeyIdx, u32>::default();
        let row_of_next =
            |nodes: &Vec<u32>| u32::try_from(nodes.len()).expect("fewer than 2^32 nodes");
        for root in roots {
            if has_outputs(*root) && claim(*root) {
                deriv_rows[*root as usize] = row_of_next(&nodes);
                nodes.push(Reached::Reader(*root).code());
            }
        }
        let root_rows = nodes.len();
        let mut ends = Vec::new();
        let mut reached = Vec::new();
        let mut reached_by_roots = 0;
        while ends.len() < nodes.len() {
            let frontier = &nodes[ends.len()..];
            if ends.len() == root_rows {
                reached_by_roots = reached.len();
            }
            if ends.len() >= root_rows {
                let walked = reached.len() - reached_by_roots + frontier.len();
                upstream.advance(self, &follows, walked, stop);
            }
            let steps = if frontier.len() <= per_job {
                vec![expand(frontier, &upstream)]
            } else {
                frontier
                    .par_chunks(per_job)
                    .map(|nodes| expand(nodes, &upstream))
                    .collect()
            };
            for step in steps {
                let start = reached.len();
                ends.extend(step.ends.iter().map(|end| start + end));
                reached.extend(step.reached);
                for deriv in step.claimed {
                    deriv_rows[deriv as usize] = row_of_next(&nodes);
                    nodes.push(Reached::Reader(deriv).code());
                }
                for slot in step.shared {
                    if let Entry::Vacant(entry) = shared_rows.entry(slot) {
                        entry.insert(row_of_next(&nodes));
                        nodes.push(Reached::Shared(slot).code());
                    }
                }
            }
        }
        let to_row = |node: &mut u32| {
            *node = match Reached::from_code(*node) {
                Reached::Reader(deriv) => deriv_rows[deriv as usize],
                Reached::Shared(slot) => shared_rows[&slot],
            };
        };
        if reached.len() <= NODES_RENAMED_PER_JOB {
            reached.iter_mut().for_each(to_row);
        } else {
            reached
                .par_iter_mut()
                .with_min_len(NODES_RENAMED_PER_JOB)
                .for_each(to_row);
        }
        WrittenWalk {
            nodes,
            roots: root_rows,
            ends,
            reached,
        }
    }

    /// What `from` writes reaches: the readers of each key it writes and of
    /// the keys read out of it, or the key itself when others write it too,
    /// and the loop members that follow from what it wrote before (see
    /// [`Self::restart_loops`]); for such a key, its readers.
    fn reached_from(&self, from: Reached) -> impl Iterator<Item = Reached> + '_ {
        let (outputs, shared) = match from {
            Reached::Reader(deriv) => (
                self.derivations[deriv as usize]
                    .record
                    .as_ref()
                    .map(Record::outputs),
                None,
            ),
            Reached::Shared(slot) => (None, Some(slot)),
        };
        let written = outputs
            .into_iter()
            .flatten()
            .map(|slot| (slot, self.table.slot_marked(slot, MORE_PRODUCERS)));
        let past = match from {
            Reached::Reader(deriv) => self.past_readers.get(&deriv),
            Reached::Shared(_) => None,
        };
        let past = past.into_iter().flatten().copied().map(Reached::Reader);
        shared
            .map(|slot| (slot, false))
            .into_iter()
            .chain(written)
            .flat_map(move |(slot, shared)| {
                let readers = (!shared).then(|| self.readers_of_written(slot).map(Reached::Reader));
                shared
                    .then_some(Reached::Shared(slot))
                    .into_iter()
                    .chain(readers.into_iter().flatten())
            })
            .chain(past)
    }

    /// Where the table holds `keys`.
    pub(crate) fn key_slots<'k>(&self, keys: impl IntoIterator<Item = &'k HashedKey>) -> KeySlots {
        let mut slots = KeySlots {
            bits: vec![0u64; self.table.keys.len().div_ceil(64)],
            bases: FxHashMap::default(),
        };
        for key in keys {
            let Some(slot) = self.table.find(key) else {
                continue;
            };
            slots.bits[slot as usize >> 6] |= 1u64 << (slot & 63);
            if let Some(base_key) = key.key().base()
                && let Some(base_slot) = self.table.find(&HashedKey::new(base_key))
            {
                slots.bases.insert(slot, base_slot);
            }
        }
        slots
    }

    /// Of the first `asked` of `loops`, each with a stamp, the latest stamp of
    /// the others each reads from, through keys among `moved` and derivations
    /// of the kinds `follows` accepts, that do not read from it in turn. The
    /// search keeps to what the loops' moved outputs reach, and answers
    /// nothing once `stop` is requested.
    pub(crate) fn latest_upstream_loops(
        &self,
        loops: &[(&[DerivationId], usize)],
        asked: usize,
        moved: &KeySlots,
        follows: impl Fn(DerivationKind) -> bool,
        stop: &Stop,
    ) -> Vec<Option<usize>> {
        let KeySlots {
            bits: moved_bits,
            bases: derived_to_base,
        } = moved;
        // Each loop is one node, numbered `0..loops.len()`; each other
        // derivation Tarjan visits gets an index starting at `loops.len()`.
        let mut reachable_derivs = vec![0u64; self.derivations.len().div_ceil(64)];
        let mut loop_of = FxHashMap::<DerivIdx, u32>::default();
        let mut loop_members = Vec::<Vec<DerivIdx>>::with_capacity(loops.len());
        let mut pending = Vec::<DerivIdx>::new();
        for (node_idx, (lp, _)) in loops.iter().enumerate() {
            let node = u32::try_from(node_idx).expect("fewer than 2^32 loops");
            let members = lp
                .iter()
                .filter_map(|id| self.deriv_slot(id))
                .collect::<Vec<_>>();
            for &member in &members {
                loop_of.insert(member, node);
                let w = &mut reachable_derivs[member as usize >> 6];
                let m = 1u64 << (member & 63);
                if *w & m == 0 {
                    *w |= m;
                    pending.push(member);
                }
            }
            loop_members.push(members);
        }
        let mut seen_bfs_slots = vec![0u64; self.table.keys.len().div_ceil(64)];
        while let Some(deriv) = pending.pop() {
            if stop.requested() {
                return vec![None; asked];
            }
            let Some(record) = self.derivations[deriv as usize].record.as_ref() else {
                continue;
            };
            for output in record.outputs() {
                if moved_bits[output as usize >> 6] & (1u64 << (output & 63)) == 0 {
                    continue;
                }
                let word = &mut seen_bfs_slots[output as usize >> 6];
                let mask = 1u64 << (output & 63);
                if *word & mask != 0 {
                    continue;
                }
                *word |= mask;
                for &slot in std::iter::once(&output).chain(self.table.derived_slots(output)) {
                    for (_, readers) in self.table.keys[slot as usize].readers.groups() {
                        for reader in readers.iter() {
                            let w = &mut reachable_derivs[reader as usize >> 6];
                            let m = 1u64 << (reader & 63);
                            if *w & m == 0 && follows(self.derivations[reader as usize].id.kind) {
                                *w |= m;
                                pending.push(reader);
                            }
                        }
                    }
                }
            }
        }
        // Tarjan's algorithm along reads from each loop, as in
        // [`Self::read_loops`]: each component carries the latest stamp of the
        // loops in or upstream of it, and each loop the latest its component
        // reads from another.
        struct Visit {
            node: u32,
            start: usize,
            next: usize,
        }
        const UNVISITED: u32 = u32::MAX;
        let loop_count = loops.len();
        let mut extra_node_of = FxHashMap::<DerivIdx, u32>::default();
        let mut extra_derivs = Vec::<DerivIdx>::new();
        let mut order = vec![(UNVISITED, UNVISITED); loop_count];
        let mut next_index = 0u32;
        let mut stack = Vec::<u32>::new();
        let mut on_stack = vec![false; loop_count];
        let mut component_of = vec![usize::MAX; loop_count];
        let mut latest = Vec::<Option<usize>>::new();
        let mut reads_latest = vec![None::<usize>; loop_count];
        let mut upstream = vec![None; loop_count];
        let mut calls = Vec::new();
        let mut members = Vec::new();
        let mut producers = Vec::<u32>::new();
        let mut producer_stack = Vec::<u32>::new();
        let has_derived = !derived_to_base.is_empty();

        macro_rules! push_producer {
            ($p:expr, $node:expr, $producers:expr) => {{
                let p: DerivIdx = $p;
                if (reachable_derivs[p as usize >> 6] & (1u64 << (p & 63))) != 0 {
                    let p_node = if let Some(&ln) = loop_of.get(&p) {
                        ln
                    } else if let Some(&en) = extra_node_of.get(&p) {
                        en
                    } else {
                        let next_node = u32::try_from(loop_count + extra_derivs.len())
                            .expect("fewer than 2^32 nodes");
                        extra_derivs.push(p);
                        extra_node_of.insert(p, next_node);
                        order.push((UNVISITED, UNVISITED));
                        on_stack.push(false);
                        component_of.push(usize::MAX);
                        reads_latest.push(None);
                        next_node
                    };
                    if p_node != $node {
                        $producers.push(p_node);
                    }
                }
            }};
        }

        macro_rules! visit_node {
            ($node:expr) => {{
                let node: u32 = $node;
                order[node as usize] = (next_index, next_index);
                next_index += 1;
                stack.push(node);
                on_stack[node as usize] = true;
                producers.clear();
                let single;
                let derivs: &[DerivIdx] = if (node as usize) < loop_count {
                    &loop_members[node as usize]
                } else {
                    single = [extra_derivs[node as usize - loop_count]];
                    &single
                };
                for &deriv in derivs {
                    let Some(record) = self.derivations[deriv as usize].record.as_ref() else {
                        continue;
                    };
                    for slot in record.reads() {
                        if moved_bits[slot as usize >> 6] & (1u64 << (slot & 63)) == 0 {
                            continue;
                        }
                        for p in self.table.producers(slot) {
                            push_producer!(p, node, producers);
                        }
                        if has_derived && let Some(&base) = derived_to_base.get(&slot) {
                            for p in self.table.producers(base) {
                                push_producer!(p, node, producers);
                            }
                        }
                    }
                }
                producers.sort_unstable();
                producers.dedup();
                let start = producer_stack.len();
                producer_stack.extend_from_slice(&producers);
                Visit {
                    node,
                    start,
                    next: start,
                }
            }};
        }

        for root in 0..u32::try_from(asked).expect("fewer than 2^32 loops") {
            if order[root as usize].0 != UNVISITED {
                continue;
            }
            calls.push(visit_node!(root));
            while let Some(top) = calls.last_mut() {
                if stop.requested() {
                    return vec![None; asked];
                }
                if let Some(producer) = producer_stack.get(top.next).copied() {
                    top.next += 1;
                    let reader = top.node as usize;
                    let at = producer as usize;
                    if order[at].0 == UNVISITED {
                        let call = visit_node!(producer);
                        calls.push(call);
                    } else if on_stack[at] {
                        order[reader].1 = order[reader].1.min(order[at].0);
                    } else {
                        reads_latest[reader] = reads_latest[reader].max(latest[component_of[at]]);
                    }
                    continue;
                }
                let finished = calls.pop().expect("a call");
                producer_stack.truncate(finished.start);
                let (index, low) = order[finished.node as usize];
                if let Some(parent) = calls.last() {
                    let parent_low = &mut order[parent.node as usize].1;
                    *parent_low = (*parent_low).min(low);
                }
                if index != low {
                    continue;
                }
                members.clear();
                loop {
                    let member = stack.pop().expect("on the stack");
                    on_stack[member as usize] = false;
                    members.push(member);
                    if member == finished.node {
                        break;
                    }
                }
                let component = latest.len();
                for member in &members {
                    component_of[*member as usize] = component;
                }
                let read = members
                    .iter()
                    .map(|member| reads_latest[*member as usize])
                    .max()
                    .flatten();
                let mut reached = read;
                for member in members
                    .iter()
                    .filter(|member| (**member as usize) < loop_count)
                {
                    upstream[*member as usize] = read;
                    reached = reached.max(Some(loops[*member as usize].1));
                }
                latest.push(reached);
                if let Some(parent) = calls.last() {
                    let parent = &mut reads_latest[parent.node as usize];
                    *parent = (*parent).max(reached);
                }
            }
        }
        upstream.truncate(asked);
        upstream
    }

    pub fn contains(&self, id: DerivationId) -> bool {
        self.record(id).is_some()
    }

    pub fn outputs_of(&self, id: DerivationId) -> impl Iterator<Item = &FactKey> + '_ {
        self.output_slots_of(id).map(|(_, key)| key)
    }

    /// [`Self::outputs_of`], each with its slot. What local fallbacks wrote
    /// is filed under their guesses.
    pub(crate) fn output_slots_of(
        &self,
        id: DerivationId,
    ) -> impl Iterator<Item = (KeyIdx, &FactKey)> + '_ {
        let guesses = (id.kind == DerivationKind::LocalFallbacks)
            .then(|| self.guesses_of(id.file_id))
            .into_iter()
            .flatten();
        std::iter::once(id)
            .chain(guesses)
            .filter_map(|id| self.record(id))
            .flat_map(|(_, record)| record.outputs())
            .map(|slot| (slot, self.key(slot)))
    }

    /// The guesses filed for `file_id`'s local fallbacks.
    pub fn guesses_of(&self, file_id: FileId) -> impl Iterator<Item = DerivationId> + '_ {
        self.derivations_of_file(file_id)
            .filter(|id| id.kind == DerivationKind::LocalGuess && self.guesses(*id))
    }

    /// Whether the guess `id` holds a type. The record of one its file's local
    /// fallbacks no longer make stays, empty.
    fn guesses(&self, id: DerivationId) -> bool {
        self.record(id)
            .is_some_and(|(_, record)| record.outputs().next().is_some())
    }

    /// The derivations whose evaluation writes `key`.
    pub fn producers(&self, key: &HashedKey) -> impl Iterator<Item = DerivationId> + '_ {
        self.producers_at(self.table.find(key))
            .map(DerivationId::evaluator)
            .chain(self.own_source_of(key.key(), key.hash() as u32))
    }

    pub(crate) fn producers_of_fact(
        &self,
        key: &FactKey,
    ) -> impl Iterator<Item = DerivationId> + use<'_> {
        let hash = HashedKey::hash_fact(key) as u32;
        self.producers_at(self.table.find_hashed(key, hash))
            .chain(self.own_source_of(key, hash))
    }

    /// The derivations a reader of `key` rests on: those that write it, and
    /// those that write the key it is read out of (see [`FactKey::base`]).
    pub(crate) fn suppliers_of_fact(
        &self,
        key: &FactKey,
    ) -> impl Iterator<Item = DerivationId> + '_ {
        let base = key.base().map(|base| self.producers_of_fact(&base));
        self.producers_of_fact(key)
            .chain(base.into_iter().flatten())
    }

    /// The derivations other than a source layer whose evaluation writes
    /// `key`.
    pub(crate) fn evaluated_producers_of_fact(
        &self,
        key: &FactKey,
    ) -> impl Iterator<Item = DerivationId> + '_ {
        self.producers_at(
            self.table
                .find_hashed(key, HashedKey::hash_fact(key) as u32),
        )
        .map(DerivationId::evaluator)
        .filter(|id| id.kind != DerivationKind::Source)
    }

    /// The source layer of the file owning `key`, if it writes the key.
    fn own_source_of(&self, key: &FactKey, hash: u32) -> Option<DerivationId> {
        let (source, own) = self.own_source_outputs.get(&key.owning_file()?)?;
        own.binary_search(&hash).is_ok().then_some(*source)
    }

    fn producers_at(&self, slot: Option<KeyIdx>) -> impl Iterator<Item = DerivationId> + '_ {
        slot.into_iter()
            .flat_map(|slot| self.table.producers(slot))
            .map(|deriv| self.derivations[deriv as usize].id)
    }

    pub fn derivations_of_file(&self, file_id: FileId) -> impl Iterator<Item = DerivationId> + '_ {
        self.by_file
            .get(&file_id)
            .into_iter()
            .flatten()
            .map(|deriv| self.derivations[*deriv as usize].id)
    }

    /// For every file, the other files whose derivations read a fact it
    /// owns.
    pub fn dependent_files(&self) -> FxHashMap<FileId, FxHashSet<FileId>> {
        let mut dependents: FxHashMap<FileId, FxHashSet<FileId>> = FxHashMap::default();
        for slot in self.table.keys.iter() {
            let Some(owner) = slot.key.as_ref().and_then(FactKey::owning_file) else {
                continue;
            };
            for (_, deriv) in slot.readers.iter() {
                let reader = self.derivations[deriv as usize].id;
                if reader.kind != DerivationKind::Diagnostics
                    && reader.file_id != owner
                    && reader.file_id != FileId::VIRTUAL
                {
                    dependents.entry(owner).or_default().insert(reader.file_id);
                }
            }
        }
        dependents
    }

    fn record(&self, id: DerivationId) -> Option<(DerivIdx, &Record)> {
        let deriv = self.deriv_slot(&id)?;
        Some((deriv, self.derivations[deriv as usize].record.as_ref()?))
    }

    /// What `deriv`'s recorded read of `slot` saw; see [`super::seen_after`].
    fn seen(&self, slot: KeyIdx, deriv: DerivIdx) -> Fingerprint {
        let held = self.table.keys[slot as usize].readers.seen_by(deriv);
        super::seen_after(self.edits_before(slot, deriv), held)
    }

    /// The slot `key` is interned to.
    pub(crate) fn find_slot(&self, key: &HashedKey) -> Option<KeyIdx> {
        self.table.find(key)
    }

    /// The key table, for checking memoised values against it.
    pub(super) fn keys(&self) -> &KeyTable {
        &self.table
    }

    pub(crate) fn live_key(&self, slot: KeyIdx) -> Option<&FactKey> {
        self.table.live_key(slot)
    }

    pub(super) fn key(&self, slot: KeyIdx) -> &FactKey {
        self.table.key(slot)
    }

    /// What a group member that ended at stamp `ended` saw of each of
    /// `slots`, the key table's windows closed. A key a later member moved
    /// since, other than one the group reset before the member ran, which
    /// `reset_before` accepts, is [`super::UNSEEN`]; any other key it saw as
    /// it stands, which recording takes. A key that came back as it was
    /// before its window reads as unwritten, so only a moved one is unseen.
    pub fn seen_by_member(
        &self,
        slots: Vec<KeyIdx>,
        ended: u64,
        reset_before: impl Fn(&HashedKey) -> bool,
    ) -> Vec<(KeyIdx, Option<Fingerprint>)> {
        slots
            .into_iter()
            .map(|slot| {
                let moved = self.table.written_of(slot) > ended
                    && !reset_before(&HashedKey::new(self.key(slot).clone()));
                (slot, moved.then_some(super::UNSEEN))
            })
            .collect()
    }

    /// Interns `key` as `now`-stamped: a record's interns share one stamp,
    /// since a new slot only has to count as written after every live stamp.
    fn intern_key(&mut self, key: HashedKey, now: u64) -> KeyIdx {
        self.table.intern(key, now)
    }

    #[cfg(test)]
    pub fn intern_read(&mut self, key: HashedKey) -> KeyIdx {
        self.table.intern(key, super::new_stamp())
    }

    /// Interns a read made while no key table was lent, stamped `now` so a
    /// batch of interns shares one stamp.
    pub fn intern_read_at(&mut self, key: HashedKey, now: u64) -> KeyIdx {
        self.table.intern(key, now)
    }

    /// Frees `slot` if no record reads or produces it. A freed slot reads as
    /// written after every memo, so none replays it.
    #[cfg(test)]
    fn release_key(&mut self, slot: KeyIdx) {
        self.release_slots([slot]);
    }

    /// Frees each of `slots` that no record reads or produces and no key is
    /// read out of, and the bases that leaves unreferenced. A base's list
    /// of derived keys drops its freed slots once, after the last is freed.
    fn release_slots(&mut self, slots: impl IntoIterator<Item = KeyIdx>) {
        let mut freed_from = FxHashMap::default();
        let mut dirty_positional = FxHashSet::default();
        for slot in slots {
            self.release_one(slot, &mut freed_from, &mut dirty_positional);
        }
        self.table.drop_freed_derived(freed_from.into_keys());
        self.table.flush_removed_positional(dirty_positional);
    }

    /// [`Self::release_slots`] for one slot, counting in `freed_from` the
    /// derived keys freed out of each base.
    fn release_one(
        &mut self,
        slot: KeyIdx,
        freed_from: &mut FxHashMap<KeyIdx, usize>,
        dirty_positional: &mut FxHashSet<FileId>,
    ) {
        if !self.table.unreferenced_after(slot, freed_from) {
            return;
        }
        let entry = &mut self.table.keys[slot as usize];
        let Some(key) = entry.key.take() else {
            return;
        };
        self.table.set_slot_mark(slot, HELD | WINDOWED, false);
        if !self.table.stamps.is_empty() {
            self.table.stamps.set_written(slot, u64::MAX);
        }
        self.table.held.remove(&slot);
        self.table.windows.remove(&slot);
        self.table.last_written = super::new_stamp();
        self.table.unfile(&key, slot, dirty_positional);
        self.table.retire(slot);
        let Some(base) = key
            .base()
            .and_then(|base| self.table.find(&HashedKey::new(base)))
        else {
            return;
        };
        let Some(derived) = self.table.derived.get(&base) else {
            return;
        };
        let derived_keys = derived.slots.len();
        let freed = freed_from.entry(base).or_default();
        *freed += 1;
        if *freed == derived_keys {
            self.release_one(base, freed_from, dirty_positional);
        }
    }

    /// The slot `id` is interned to, until its file's derivations are removed.
    pub(crate) fn deriv_slot(&self, id: &DerivationId) -> Option<DerivIdx> {
        self.deriv_slots.find(deriv_hash(id), |deriv| {
            self.derivations[deriv as usize].id == *id
        })
    }

    fn intern_derivation(&mut self, id: DerivationId) -> DerivIdx {
        if let Some(slot) = self.deriv_slot(&id) {
            return slot;
        }
        self.new_derivation(id)
    }

    /// Gives `id`, which has no slot, one.
    fn new_derivation(&mut self, id: DerivationId) -> DerivIdx {
        let entry = DerivSlot { id, record: None };
        let slot = match self.free_derivations.pop() {
            Some(slot) => {
                self.derivations[slot as usize] = entry;
                self.ran_at[slot as usize] = 0;
                slot
            }
            None => {
                self.ran_at.push(0);
                DerivIdx::try_from(self.derivations.push(entry))
                    .ok()
                    .filter(|slot| *slot < NO_PRODUCER)
                    .expect("fewer than 2^29 derivations")
            }
        };
        let derivations = &self.derivations;
        self.deriv_slots.insert(deriv_hash(&id), slot, |deriv| {
            deriv_hash(&derivations[deriv as usize].id)
        });
        slot
    }

    /// Adds `deriv`, a derivation of `file_id`, to `key`'s producers unless it
    /// is one.
    fn produce(&mut self, key: KeyIdx, deriv: DerivIdx, file_id: FileId) {
        if self.table.producers(key).any(|producer| producer == deriv) {
            return;
        }
        self.table.add_producer(key, deriv);
        if let Some(owner) = self.key(key).owning_file()
            && owner != file_id
        {
            count_foreign(&mut self.foreign_producers, owner, deriv, ProducerOp::Add);
        }
    }

    /// Removes `deriv` from `key`'s producers, leaving the slot allocated.
    fn unproduce(&mut self, key: KeyIdx, deriv: DerivIdx, file_id: FileId) {
        self.table.remove_producer(key, deriv);
        if let Some(owner) = self.key(key).owning_file()
            && owner != file_id
        {
            count_foreign(
                &mut self.foreign_producers,
                owner,
                deriv,
                ProducerOp::Remove,
            );
        }
    }

    /// Removes `deriv`'s record and edges and frees its slot, its reads'
    /// readers having left them, each counted out of `still_read`. Returns the
    /// facts it produced.
    fn detach(&mut self, deriv: DerivIdx, candidate_slots: &mut Vec<KeyIdx>) -> Box<[HashedKey]> {
        let id = self.derivations[deriv as usize].id;
        let record = self.derivations[deriv as usize]
            .record
            .take()
            .unwrap_or_default();
        let outputs = record
            .outputs()
            .map(|key| {
                let fact = HashedKey::new(self.key(key).clone());
                self.unproduce(key, deriv, id.file_id);
                candidate_slots.push(key);
                fact
            })
            .collect();
        if let Some(derivs) = self.by_file.get_mut(&id.file_id) {
            if let Ok(at) = derivs.binary_search(&deriv) {
                derivs.remove(at);
            }
            if derivs.is_empty() {
                self.by_file.remove(&id.file_id);
            }
        }
        self.deriv_slots.remove(deriv_hash(&id), deriv);
        self.forget_loop_member(deriv);
        unlink(deriv, &mut self.past_readers, &mut self.past_writers);
        self.free_derivations.push(deriv);
        outputs
    }
}

/// Removes `deriv` from `links`, and from what it led to there in `back`, which
/// holds them the other way around.
fn unlink(
    deriv: DerivIdx,
    links: &mut FxHashMap<DerivIdx, Vec<DerivIdx>>,
    back: &mut FxHashMap<DerivIdx, Vec<DerivIdx>>,
) {
    for to in links.remove(&deriv).into_iter().flatten() {
        if let Some(from) = back.get_mut(&to) {
            from.retain(|other| *other != deriv);
            if from.is_empty() {
                back.remove(&to);
            }
        }
    }
}

/// A node of the walk along writes: a derivation, or a key several write.
#[derive(Debug, Clone, Copy)]
enum Reached {
    Reader(DerivIdx),
    Shared(KeyIdx),
}

/// Set in the code of a [`Reached::Shared`] node.
const SHARED_NODE: u32 = 1 << 31;

impl Reached {
    fn code(self) -> u32 {
        match self {
            Self::Reader(deriv) => deriv,
            Self::Shared(slot) => slot | SHARED_NODE,
        }
    }

    fn from_code(code: u32) -> Self {
        if code & SHARED_NODE == 0 {
            Self::Reader(code)
        } else {
            Self::Shared(code & !SHARED_NODE)
        }
    }
}

/// The fewest nodes one worker job lists what they reach.
const NODES_PER_JOB: usize = 64;

/// The fewest reached nodes one worker job looks up the rows of.
const NODES_RENAMED_PER_JOB: usize = 1 << 14;

/// What a run of nodes reaches: node codes, up to an end per node, with the
/// derivations the run is the first to reach and the shared keys it reaches.
#[derive(Default)]
struct WalkStep {
    ends: Vec<usize>,
    reached: Vec<u32>,
    claimed: Vec<DerivIdx>,
    shared: Vec<KeyIdx>,
}

/// A walk from the roots of a [`WrittenWalk`] to what they rest on, through
/// what each derivation reads.
struct UpstreamWalk {
    /// The derivations found, a bit each.
    found: Vec<u64>,
    seen_slots: Vec<u64>,
    pending: Vec<DerivIdx>,
    /// How many reads it has listed.
    listed: usize,
}

impl UpstreamWalk {
    fn from(graph: &ReaderGraph, roots: &[DerivIdx]) -> Self {
        let mut walk = Self {
            found: vec![0; graph.derivations.len().div_ceil(64)],
            seen_slots: vec![0; graph.table.keys.len().div_ceil(64)],
            pending: Vec::new(),
            listed: 0,
        };
        for root in roots {
            walk.find(*root);
        }
        walk
    }

    fn find(&mut self, deriv: DerivIdx) {
        if set_bit(&mut self.found, deriv) {
            self.pending.push(deriv);
        }
    }

    /// Goes on through derivations of the kinds `follows` accepts until it has
    /// listed `walked` reads, or found everything.
    fn advance(
        &mut self,
        graph: &ReaderGraph,
        follows: impl Fn(DerivationKind) -> bool,
        walked: usize,
        stop: &Stop,
    ) {
        while self.listed < walked && !stop.requested() {
            let Some(deriv) = self.pending.pop() else {
                return;
            };
            let Some(record) = graph.derivations[deriv as usize].record.as_ref() else {
                continue;
            };
            for writer in graph.past_writers.get(&deriv).into_iter().flatten() {
                if follows(graph.derivations[*writer as usize].id.kind) {
                    self.find(*writer);
                }
            }
            for slot in record.reads() {
                self.listed += 1;
                if !set_bit(&mut self.seen_slots, slot) {
                    continue;
                }
                let base = graph.table.key(slot).base();
                let base = base.and_then(|base| graph.table.find(&HashedKey::new(base)));
                for slot in std::iter::once(slot).chain(base) {
                    for producer in graph.table.producers(slot) {
                        if follows(graph.derivations[producer as usize].id.kind) {
                            self.find(producer);
                        }
                    }
                }
            }
        }
    }

    /// Whether it has found everything, and `deriv` not among it.
    fn leaves_out(&self, deriv: DerivIdx) -> bool {
        self.pending.is_empty() && self.found[deriv as usize >> 6] & (1 << (deriv & 63)) == 0
    }
}

/// Sets bit `at` of `bits`; whether it was clear.
fn set_bit(bits: &mut [u64], at: u32) -> bool {
    let word = &mut bits[at as usize >> 6];
    let mask = 1u64 << (at & 63);
    let clear = *word & mask == 0;
    *word |= mask;
    clear
}

/// The nodes a walk along writes reaches, a row each: its code, and the rows
/// it reaches, which end in `reached` at its entry of `ends`. The order of the
/// rows depends on the schedule, but the first `roots` are the walk's roots.
struct WrittenWalk {
    nodes: Vec<u32>,
    roots: usize,
    ends: Vec<usize>,
    reached: Vec<u32>,
}

impl WrittenWalk {
    /// Where `reached` holds the rows `row` reaches.
    fn reached_by(&self, row: usize) -> std::ops::Range<usize> {
        let start = row.checked_sub(1).map_or(0, |before| self.ends[before]);
        start..self.ends[row]
    }

    /// For each of `loops`, the rows of distinct strongly connected
    /// components, whether another reaches it.
    fn downstream_of_others(&self, loops: &[Vec<usize>]) -> Vec<bool> {
        let mut downstream = vec![false; loops.len()];
        let mut loop_of = vec![None; self.nodes.len()];
        let mut visited = vec![false; self.nodes.len()];
        let mut pending = Vec::new();
        for (at, members) in loops.iter().enumerate() {
            for row in members {
                loop_of[*row] = Some(at);
            }
            pending.extend_from_slice(members);
        }
        while let Some(row) = pending.pop() {
            for next in &self.reached[self.reached_by(row)] {
                let next = *next as usize;
                match loop_of[next] {
                    Some(at) => downstream[at] |= loop_of[row] != Some(at),
                    None if !visited[next] => {
                        visited[next] = true;
                        pending.push(next);
                    }
                    None => {}
                }
            }
        }
        downstream
    }
}

/// A record whose derivation and outputs are interned, to diff against the
/// record it replaces.
struct PreparedRecord {
    id: DerivationId,
    deriv: DerivIdx,
    /// [`ReaderGraph::clears`] as the derivation ran before.
    last_ran_at: u32,
    reads: Vec<(KeyIdx, Fingerprint)>,
    /// Whether the record keeps the reads of the one it replaces.
    keeps_reads: bool,
    dropped_reads: Vec<KeyIdx>,
    /// Those without a slot when the record was kept come last.
    outputs: Vec<KeyIdx>,
}

/// What a record changes of the one it replaces: its reads' readers, the
/// reads it stopped making, the outputs it added and dropped, and the
/// record to keep, `None` when it is the one replaced.
struct DiffedRecord {
    id: DerivationId,
    deriv: DerivIdx,
    last_ran_at: u32,
    ops: Vec<(KeyIdx, ReaderOp)>,
    unread: Vec<KeyIdx>,
    /// The reads it keeps of the one it replaces.
    kept: Vec<KeyIdx>,
    dropped_reads: Vec<KeyIdx>,
    added: Vec<KeyIdx>,
    dropped: Vec<KeyIdx>,
    record: Option<Record>,
}

impl DiffedRecord {
    /// What the derivation wrote after a loop was first cleared and writes no
    /// more.
    fn withdrawn(&self) -> impl Iterator<Item = Withdrawn> + '_ {
        let dropped = if self.last_ran_at == 0 {
            &[]
        } else {
            self.dropped.as_slice()
        };
        dropped.iter().map(|slot| Withdrawn {
            slot: *slot,
            writer: self.deriv,
            wrote_at: self.last_ran_at,
        })
    }
}

impl PreparedRecord {
    /// Diffs against the record `old` it replaces, if the derivation has one.
    /// A read made again at the value its reader group in `table` holds needs
    /// no op if that group is `current`.
    fn diff(self, old: Option<&Record>, table: &KeyTable, current: bool) -> DiffedRecord {
        let Self {
            id,
            deriv,
            last_ran_at,
            reads,
            keeps_reads,
            dropped_reads,
            mut outputs,
        } = self;
        if !outputs.is_sorted_by(|left, right| left < right) {
            outputs.sort_unstable();
            outputs.dedup();
        }
        let Some(old) = old else {
            let ops = reads
                .iter()
                .map(|&(new_key, new_seen)| (new_key, ReaderOp::Insert(deriv, new_seen)))
                .collect::<Vec<_>>();
            let record = Some(Record::new(reads.iter().map(|(key, _)| *key), &outputs));
            return DiffedRecord {
                id,
                deriv,
                last_ran_at,
                ops,
                unread: Vec::new(),
                kept: Vec::new(),
                dropped_reads,
                added: outputs,
                dropped: Vec::new(),
                record,
            };
        };
        let mut ops = Vec::new();
        let mut unread = Vec::new();
        let mut kept = Vec::new();
        let keeps = |slot: KeyIdx| {
            let key = table.key(slot);
            keeps_reads
                && !key.is_stage_rule()
                && outputs.binary_search(&slot).is_err()
                && super::records_read(id, key, |_| false)
        };
        let (mut old_reads, mut new_reads) =
            (old.reads().peekable(), reads.iter().copied().peekable());
        loop {
            match (old_reads.peek().copied(), new_reads.peek().copied()) {
                (Some(old_key), Some((new_key, new_seen))) if old_key == new_key => {
                    if !current || table.keys[new_key as usize].readers.seen_by(deriv) != new_seen {
                        ops.push((new_key, ReaderOp::Seen(deriv, new_seen)));
                    }
                    old_reads.next();
                    new_reads.next();
                }
                (Some(old_key), next) if next.is_none_or(|(new_key, _)| old_key < new_key) => {
                    if keeps(old_key) {
                        kept.push(old_key);
                    } else {
                        ops.push((old_key, ReaderOp::Remove(deriv)));
                        unread.push(old_key);
                    }
                    old_reads.next();
                }
                (_, Some((new_key, new_seen))) => {
                    ops.push((new_key, ReaderOp::Insert(deriv, new_seen)));
                    new_reads.next();
                }
                (None, None) => break,
                (Some(_), None) => unreachable!("handled above"),
            }
        }
        let mut dropped = Vec::new();
        let mut added = Vec::new();
        merge_sorted(
            old.outputs(),
            outputs.iter().copied(),
            |key| dropped.push(key),
            |key| added.push(key),
        );
        let same_reads = ops.iter().all(|(_, op)| matches!(op, ReaderOp::Seen(..)));
        let unchanged = same_reads && added.is_empty() && dropped.is_empty();
        let record = (!unchanged).then(|| {
            let mut reads = reads.iter().map(|(key, _)| *key).collect::<Vec<_>>();
            if !kept.is_empty() {
                reads.extend(&kept);
                reads.sort_unstable();
            }
            Record::new(reads.into_iter(), &outputs)
        });
        DiffedRecord {
            id,
            deriv,
            last_ran_at,
            ops,
            unread,
            kept,
            dropped_reads,
            added,
            dropped,
            record,
        }
    }
}

/// What a run of records changes of the ones they replace, in record order.
#[derive(Default)]
struct FiledPart {
    ops: Vec<(KeyIdx, ReaderOp)>,
    producers: Vec<(KeyIdx, DerivIdx, ProducerOp)>,
    /// The changes to producers of a key another file owns, by that file.
    foreign: Vec<(FileId, DerivIdx, ProducerOp)>,
    /// The outputs the derivations no longer produce.
    dropped: Vec<(KeyIdx, DerivationId)>,
    withdrawn: Vec<Withdrawn>,
    released: Vec<KeyIdx>,
    /// The reads records keep of the ones they replace.
    kept: Vec<(DerivIdx, KeptOnLoop)>,
    records: Vec<(DerivIdx, Record)>,
    /// The derivations that had no record, by file.
    first: Vec<(FileId, DerivIdx)>,
}

impl FiledPart {
    /// Adds what a record changes; `first` when it replaces none.
    fn take(&mut self, diffed: DiffedRecord, first: bool, table: &KeyTable) {
        self.withdrawn.extend(diffed.withdrawn());
        let DiffedRecord {
            id,
            deriv,
            last_ran_at,
            ops,
            unread,
            kept: slots,
            dropped_reads,
            added,
            dropped,
            record,
        } = diffed;
        if !slots.is_empty() {
            let read_at = last_ran_at;
            self.kept.push((deriv, KeptOnLoop { slots, read_at }));
        }
        let changes = added
            .iter()
            .map(|key| (*key, ProducerOp::Add))
            .chain(dropped.iter().map(|key| (*key, ProducerOp::Remove)));
        for (key, op) in changes {
            self.producers.push((key, deriv, op));
            if let Some(owner) = table.key(key).owning_file()
                && owner != id.file_id
            {
                self.foreign.push((owner, deriv, op));
            }
        }
        self.dropped.extend(dropped.iter().map(|key| (*key, id)));
        self.ops.extend(ops);
        self.released.extend(dropped);
        self.released.extend(unread);
        self.released.extend(dropped_reads);
        if let Some(record) = record {
            self.records.push((deriv, record));
            if first {
                self.first.push((id.file_id, deriv));
            }
        }
    }
}

/// The fewest records one worker job diffs.
const RECORDS_PER_JOB: usize = 32;

/// A change a record makes to the producers of one of its outputs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ProducerOp {
    Add,
    Remove,
}

/// Counts in `foreign` `deriv` as producing one more, or one fewer, of the keys
/// file `owner` owns, which is not its own.
fn count_foreign(
    foreign: &mut FxHashMap<FileId, FxHashMap<DerivIdx, u32>>,
    owner: FileId,
    deriv: DerivIdx,
    op: ProducerOp,
) {
    match op {
        ProducerOp::Add => {
            *foreign.entry(owner).or_default().entry(deriv).or_default() += 1;
        }
        ProducerOp::Remove => {
            if let Some(derivs) = foreign.get_mut(&owner)
                && let Some(count) = derivs.get_mut(&deriv)
            {
                *count -= 1;
                if *count == 0 {
                    derivs.remove(&deriv);
                    if derivs.is_empty() {
                        foreign.remove(&owner);
                    }
                }
            }
        }
    }
}

/// The runs of `slots` that `changes`, sorted by the slot `slot_of` gives
/// each, reach: the slot each starts at, its slots and their changes.
fn reached_runs<'a, T, C>(
    slots: &'a mut Paged<T>,
    changes: &'a mut [C],
    slot_of: impl Fn(&C) -> u32,
) -> Vec<(usize, &'a mut [T], &'a mut [C])> {
    const RUN: usize = 1 << 11;
    const _: () = assert!(PAGE.is_multiple_of(RUN));
    let run_of = |change: &C| slot_of(change) as usize / RUN;
    let mut changes = changes
        .chunk_by_mut(|left, right| run_of(left) == run_of(right))
        .peekable();
    slots
        .pages_mut()
        .iter_mut()
        .enumerate()
        .flat_map(|(page, slots)| {
            slots
                .chunks_mut(RUN)
                .enumerate()
                .map(move |(at, slots)| (page * (PAGE / RUN) + at, slots))
        })
        .filter_map(|(run, slots)| {
            changes
                .next_if(|changes| run_of(&changes[0]) == run)
                .map(|changes| (run * RUN, slots, changes))
        })
        .collect()
}

/// A change a record makes to the readers of one of its reads.
#[derive(Debug, Clone, Copy)]
enum ReaderOp {
    /// The reader now saw this, if it saw something else before.
    Seen(DerivIdx, Fingerprint),
    Insert(DerivIdx, Fingerprint),
    Remove(DerivIdx),
}

impl ReaderOp {
    #[inline]
    fn deriv(self) -> DerivIdx {
        match self {
            Self::Seen(deriv, _) | Self::Insert(deriv, _) | Self::Remove(deriv) => deriv,
        }
    }

    fn apply(self, readers: &mut Readers) {
        match self {
            Self::Seen(deriv, seen) => {
                if readers.seen_by(deriv) != seen {
                    readers.insert(deriv, seen);
                }
            }
            Self::Insert(deriv, seen) => readers.insert(deriv, seen),
            Self::Remove(deriv) => readers.remove(deriv),
        }
    }
}

impl KeyTable {
    /// Applies `producers` in order, on worker threads but for the keys that
    /// have, or come to have, several, and `readers` as [`apply_reader_ops`]
    /// does.
    fn apply_edge_ops(
        &mut self,
        producers: Vec<(KeyIdx, DerivIdx, ProducerOp)>,
        readers: Vec<Vec<(KeyIdx, ReaderOp)>>,
    ) {
        let Self { keys, marks, .. } = self;
        let (several, ()) = rayon::join(
            || apply_first_producer_ops(marks, producers),
            || {
                crate::profile::phase("records: apply reader ops", || {
                    apply_reader_ops(keys, readers, true)
                })
            },
        );
        for (slot, deriv, op) in several {
            match op {
                ProducerOp::Add if self.producers(slot).any(|producer| producer == deriv) => {}
                ProducerOp::Add => self.add_producer(slot, deriv),
                ProducerOp::Remove => self.remove_producer(slot, deriv),
            }
        }
    }
}

/// Applies `ops` in order to the producers `marks` keeps, and returns those
/// left, in order, from the first that finds or gives a key several producers.
fn apply_first_producer_ops(
    marks: &mut Paged<u32>,
    mut ops: Vec<(KeyIdx, DerivIdx, ProducerOp)>,
) -> Vec<(KeyIdx, DerivIdx, ProducerOp)> {
    use rayon::prelude::*;
    ops.par_sort_by_key(|(slot, ..)| *slot);
    reached_runs(marks, &mut ops, |(slot, ..)| *slot)
        .into_par_iter()
        .flat_map_iter(|(base, marks, ops)| {
            let mut several = Vec::new();
            for ops in ops.chunk_by(|(left, ..), (right, ..)| left == right) {
                let mark = &mut marks[ops[0].0 as usize - base];
                for (at, (_, deriv, op)) in ops.iter().enumerate() {
                    let producer = *mark & NO_PRODUCER;
                    *mark = match op {
                        _ if *mark & MORE_PRODUCERS != 0 => {
                            several.extend_from_slice(&ops[at..]);
                            break;
                        }
                        ProducerOp::Add if producer == NO_PRODUCER => {
                            (*mark & !NO_PRODUCER) | deriv
                        }
                        ProducerOp::Add if producer != *deriv => {
                            several.extend_from_slice(&ops[at..]);
                            break;
                        }
                        ProducerOp::Remove if producer == *deriv => *mark | NO_PRODUCER,
                        ProducerOp::Add | ProducerOp::Remove => *mark,
                    };
                }
            }
            several
        })
        .collect()
}

const READER_CHUNK: usize = 1 << 13;

/// How many reads the records filed together come to before the changes they
/// make to those reads' readers are applied.
const FILED_READS: usize = 1 << 17;

const _: () = assert!(PAGE.is_multiple_of(READER_CHUNK));

/// Applies each record's `ops`, each slot's together in record order:
/// small batches sort and apply directly; large batches split runs of
/// records by chunk with exact pre-sized buckets, then each chunk gathers
/// its ops from the runs in order, sorts them by slot, a slot's keeping
/// record order, and applies them in parallel, the pages its ops
/// concentrate on with their slots split into disjoint chunks.
fn apply_reader_ops(
    keys: &mut Paged<KeySlot>,
    mut ops: Vec<Vec<(KeyIdx, ReaderOp)>>,
    distinct: bool,
) {
    use rayon::prelude::*;
    let total_ops: usize = ops.iter().map(Vec::len).sum();
    if total_ops == 0 {
        return;
    }
    if total_ops <= READER_CHUNK {
        let mut flat = Vec::with_capacity(total_ops);
        for record_ops in ops {
            flat.extend_from_slice(&record_ops);
        }
        if distinct {
            flat.sort_unstable_by_key(|(slot, op)| (*slot, op.deriv()));
        } else {
            flat.sort_by_key(|(slot, _)| *slot);
        }
        for same_slot in flat.chunk_by(|(left, _), (right, _)| left == right) {
            keys[same_slot[0].0 as usize].readers.apply_all(same_slot);
        }
        return;
    }
    const SUB_PAGE: usize = 2048;
    const SUB_PAGE_SHIFT: usize = 11;
    const CHUNKS_PER_PAGE: usize = PAGE / SUB_PAGE;
    const _: () = assert!(1 << SUB_PAGE_SHIFT == SUB_PAGE);
    const _: () = assert!(PAGE == CHUNKS_PER_PAGE * SUB_PAGE);

    struct ChunkBuckets {
        data: Vec<std::mem::MaybeUninit<(KeyIdx, ReaderOp)>>,
        offsets: Vec<usize>,
    }
    impl ChunkBuckets {
        #[inline]
        fn chunk(&self, chunk: usize) -> &[(KeyIdx, ReaderOp)] {
            let start = self.offsets[chunk];
            let end = self.offsets[chunk + 1];
            // SAFETY: Every slot in `0..offsets[num_chunks]` was initialized during scatter.
            unsafe { std::slice::from_raw_parts(self.data.as_ptr().add(start).cast(), end - start) }
        }
    }
    let num_chunks = keys.pages().len() * CHUNKS_PER_PAGE;
    let records_per_run = ops.len().div_ceil(rayon::current_num_threads()).max(1);
    let runs = ops
        .par_chunks_mut(records_per_run)
        .map(|records| {
            let mut counts = vec![0usize; num_chunks];
            for &(slot, _) in records.iter().flatten() {
                counts[(slot as usize) >> SUB_PAGE_SHIFT] += 1;
            }
            let mut offsets = Vec::with_capacity(num_chunks + 1);
            let mut total = 0usize;
            for &c in &counts {
                offsets.push(total);
                total += c;
            }
            offsets.push(total);
            let mut write_pos = counts;
            write_pos.copy_from_slice(&offsets[..num_chunks]);
            let mut data = Vec::<std::mem::MaybeUninit<(KeyIdx, ReaderOp)>>::with_capacity(total);
            #[allow(clippy::uninit_vec)]
            // SAFETY: Every slot in `0..total` is written once in the scatter loop below.
            unsafe {
                data.set_len(total);
            }
            for (slot, op) in records.iter_mut().flat_map(std::mem::take) {
                let chunk = (slot as usize) >> SUB_PAGE_SHIFT;
                let idx = write_pos[chunk];
                write_pos[chunk] = idx + 1;
                data[idx].write((slot, op));
            }
            ChunkBuckets { data, offsets }
        })
        .collect::<Vec<_>>();
    let reached = keys
        .pages_mut()
        .iter_mut()
        .enumerate()
        .flat_map(|(page, page_slots)| {
            let base_chunk = page * CHUNKS_PER_PAGE;
            page_slots
                .chunks_mut(SUB_PAGE)
                .enumerate()
                .map(move |(sub, slots)| (base_chunk + sub, slots))
        })
        .filter(|(chunk, _)| runs.iter().any(|run| !run.chunk(*chunk).is_empty()))
        .collect::<Vec<_>>();
    reached.into_par_iter().for_each_init(
        || {
            (
                Vec::<(KeyIdx, ReaderOp)>::new(),
                Vec::<std::mem::MaybeUninit<(KeyIdx, ReaderOp)>>::new(),
            )
        },
        |(small_ops, buf), (chunk, chunk_slots)| {
            let cap: usize = runs.iter().map(|run| run.chunk(chunk).len()).sum();
            let chunk_at = chunk << SUB_PAGE_SHIFT;
            if cap <= 512 {
                small_ops.clear();
                small_ops.reserve(cap);
                for run in &runs {
                    small_ops.extend_from_slice(run.chunk(chunk));
                }
                if distinct {
                    small_ops.sort_unstable_by_key(|(slot, op)| (*slot, op.deriv()));
                } else {
                    small_ops.sort_by_key(|(slot, _)| *slot);
                }
                apply_page_ops(small_ops, chunk_at, chunk_slots);
                return;
            }
            let mut counts = [0u32; SUB_PAGE];
            for run in &runs {
                for &(slot, _) in run.chunk(chunk) {
                    counts[slot as usize - chunk_at] += 1;
                }
            }
            let mut pos = [0usize; SUB_PAGE];
            let mut sum = 0usize;
            for i in 0..SUB_PAGE {
                pos[i] = sum;
                sum += counts[i] as usize;
            }
            buf.clear();
            buf.reserve(cap);
            #[allow(clippy::uninit_vec)]
            // SAFETY: Every slot in `0..cap` is written once in the scatter loop below.
            unsafe {
                buf.set_len(cap);
            }
            for run in &runs {
                for &(slot, op) in run.chunk(chunk) {
                    let off = slot as usize - chunk_at;
                    let dst = pos[off];
                    pos[off] = dst + 1;
                    buf[dst].write((slot, op));
                }
            }
            let chunk_ops: &[(KeyIdx, ReaderOp)] =
                    // SAFETY: Every slot in `0..cap` was initialized above.
                    unsafe { std::slice::from_raw_parts(buf.as_ptr().cast(), cap) };
            apply_page_ops(chunk_ops, chunk_at, chunk_slots);
        },
    );
}

fn apply_page_ops(page_ops: &[(KeyIdx, ReaderOp)], page_at: usize, page_slots: &mut [KeySlot]) {
    use rayon::prelude::*;
    if page_ops.is_empty() {
        return;
    }
    let lo = page_ops[0].0 as usize - page_at;
    let hi = page_ops[page_ops.len() - 1].0 as usize - page_at + 1;
    let slots = &mut page_slots[lo..hi];
    if page_ops.len() <= READER_CHUNK {
        apply_slot_ops(page_ops, page_at + lo, slots);
        return;
    }
    let chunks = page_ops.len().div_ceil(READER_CHUNK);
    let stride = slots.len().div_ceil(chunks).max(1);
    slots
        .par_chunks_mut(stride)
        .enumerate()
        .for_each(|(chunk, slots)| {
            let at = page_at + lo + chunk * stride;
            let start = page_ops.partition_point(|(slot, _)| (*slot as usize) < at);
            let end = page_ops.partition_point(|(slot, _)| (*slot as usize) < at + slots.len());
            apply_slot_ops(&page_ops[start..end], at, slots);
        });
}

fn apply_slot_ops(ops: &[(KeyIdx, ReaderOp)], at: usize, slots: &mut [KeySlot]) {
    for same_slot in ops.chunk_by(|(left, _), (right, _)| left == right) {
        slots[same_slot[0].0 as usize - at]
            .readers
            .apply_all(same_slot);
    }
}

/// A task evaluation's record with the reads it keeps sorted and those it
/// drops set apart, for [`ReaderGraph::replace_kept`].
pub struct KeptRecord {
    id: DerivationId,
    reads: Vec<(KeyIdx, Fingerprint)>,
    dropped_reads: Vec<KeyIdx>,
    /// The slots of the outputs the table already has, sorted.
    outputs: Vec<KeyIdx>,
    /// The outputs it has no slot for, interned in this order.
    new_outputs: Vec<NewKey>,
    /// The records of the guesses it made, which hold what it wrote.
    guesses: Vec<KeptRecord>,
}

impl KeptRecord {
    /// The record of `id` reading and writing nothing.
    fn empty(id: DerivationId) -> Self {
        Self {
            id,
            reads: Vec::new(),
            dropped_reads: Vec::new(),
            outputs: Vec::new(),
            new_outputs: Vec::new(),
            guesses: Vec::new(),
        }
    }
}

impl KeyTable {
    /// The records of `guesses`, which `id` made, having seen what `seen`, in
    /// slot order, holds beside each of its reads. The rules that queue it
    /// are no read of theirs.
    fn keep_guesses(
        &self,
        id: DerivationId,
        guesses: Vec<super::guesses::Guess>,
        seen: impl Iterator<Item = (KeyIdx, Fingerprint)>,
    ) -> Vec<KeptRecord> {
        if guesses.is_empty() {
            return Vec::new();
        }
        let seen = seen
            .filter(|(slot, _)| {
                let key = self.key(*slot);
                !key.is_stage_rule() && super::records_read(id, key, |_| false)
            })
            .collect::<Vec<_>>();
        guesses
            .into_iter()
            .map(|mut guess| {
                let (outputs, new_outputs) = self.filed_outputs(guess.outputs);
                guess.reads.sort_unstable();
                guess.reads.dedup();
                let mut reads = Vec::with_capacity(guess.reads.len());
                let mut ahead = seen.as_slice();
                for slot in guess.reads {
                    ahead = &ahead[ahead.partition_point(|(read, _)| *read < slot)..];
                    let Some(read) = ahead.first().filter(|(read, _)| *read == slot) else {
                        continue;
                    };
                    if outputs.binary_search(&slot).is_err() || !self.key(slot).is_primary() {
                        reads.push(*read);
                    }
                }
                KeptRecord {
                    id: guess.id,
                    reads,
                    dropped_reads: Vec::new(),
                    outputs,
                    new_outputs,
                    guesses: Vec::new(),
                }
            })
            .collect()
    }

    pub fn read_queries_of(&self, read: &[KeyIdx]) -> Vec<HashedKey> {
        read.iter()
            .filter(|slot| self.is_query(**slot))
            .map(|slot| HashedKey::new(self.key(*slot).clone()))
            .collect()
    }

    /// The record of `slots`, read by `id` with the fingerprint beside each
    /// and producing nothing.
    fn keep_viewed(&self, id: DerivationId, slots: Vec<(KeyIdx, Fingerprint)>) -> KeptRecord {
        let (reads, dropped_reads) = kept_reads(id, slots, |slot| self.key(slot), |_| false);
        KeptRecord {
            id,
            reads,
            dropped_reads,
            outputs: Vec::new(),
            new_outputs: Vec::new(),
            guesses: Vec::new(),
        }
    }

    /// The slots of those of `written` that have one, sorted, and the others
    /// in order.
    fn filed_outputs(
        &self,
        written: impl IntoIterator<Item = HashedKey>,
    ) -> (Vec<KeyIdx>, Vec<NewKey>) {
        let written = written.into_iter();
        let mut outputs = Vec::with_capacity(written.size_hint().0);
        let mut new_outputs = Vec::new();
        for key in written {
            match self.find(&key) {
                Some(slot) => outputs.push(slot),
                None => new_outputs.push(self.new_key(key)),
            }
        }
        if outputs.len() > 1 {
            outputs.sort_unstable();
            outputs.dedup();
        }
        (outputs, new_outputs)
    }

    pub(crate) fn keep_ended_record(
        &self,
        evaluation: super::EndedEvaluation,
        read_pool: &[KeyIdx],
        seen: Vec<Fingerprint>,
    ) -> KeptRecord {
        let (id, read_range, written, guesses) = evaluation.into_recorded_raw();
        let raw_reads = &read_pool[read_range];
        debug_assert_eq!(raw_reads.len(), seen.len());
        let mut order = slot_order(raw_reads.iter().copied());
        order.dedup_by_key(|entry| *entry >> 32);
        let read_at = |entry: u64| ((entry >> 32) as KeyIdx, seen[entry as u32 as usize]);
        let guesses = self.keep_guesses(id, guesses, order.iter().map(|entry| read_at(*entry)));
        let (outputs, new_outputs) = self.filed_outputs(written);
        let mut reads = Vec::with_capacity(order.len());
        let mut dropped_reads = Vec::new();
        for (slot, seen) in order.into_iter().map(read_at) {
            let is_out = !outputs.is_empty()
                && if outputs.len() <= 8 {
                    outputs.contains(&slot)
                } else {
                    outputs.binary_search(&slot).is_ok()
                };
            if super::records_read(id, self.key(slot), |_| is_out) {
                reads.push((slot, seen));
            } else {
                dropped_reads.push(slot);
            }
        }
        KeptRecord {
            id,
            reads,
            dropped_reads,
            outputs,
            new_outputs,
            guesses,
        }
    }
}

/// The reads of `slots` a record of `id` keeps, sorted by slot, and the
/// slots of those it drops; see [`super::records_read`].
fn kept_reads<'a, T: Copy>(
    id: DerivationId,
    slots: Vec<(KeyIdx, T)>,
    key: impl Fn(KeyIdx) -> &'a FactKey,
    is_output: impl Fn(&FactKey) -> bool,
) -> (Vec<(KeyIdx, T)>, Vec<KeyIdx>) {
    let mut dropped = Vec::new();
    let mut reads = Vec::with_capacity(slots.len());
    for (slot, seen) in slots {
        if super::records_read(id, key(slot), &is_output) {
            reads.push((slot, seen));
        } else {
            dropped.push(slot);
        }
    }
    (sorted_by_slot(reads), dropped)
}

/// The order that sorts `slots`: each in the high half of a word, with its
/// place in the low half.
fn slot_order(slots: impl Iterator<Item = KeyIdx>) -> Vec<u64> {
    let mut order = (0u64..)
        .zip(slots)
        .map(|(at, slot)| u64::from(slot) << 32 | at)
        .collect::<Vec<_>>();
    order.sort_unstable();
    order
}

/// `reads` in slot order.
fn sorted_by_slot<T: Copy>(reads: Vec<(KeyIdx, T)>) -> Vec<(KeyIdx, T)> {
    if reads.is_sorted_by_key(|(slot, _)| *slot) {
        return reads;
    }
    slot_order(reads.iter().map(|(slot, _)| *slot))
        .into_iter()
        .map(|entry| reads[entry as u32 as usize])
        .collect()
}

/// Walks two sorted slot lists, calling `only_old` for each slot only `old`
/// has and `only_new` for each slot only `new` has.
fn merge_sorted(
    old: impl Iterator<Item = KeyIdx>,
    new: impl Iterator<Item = KeyIdx>,
    mut only_old: impl FnMut(KeyIdx),
    mut only_new: impl FnMut(KeyIdx),
) {
    let mut old = old.peekable();
    let mut new = new.peekable();
    loop {
        match (old.peek().copied(), new.peek().copied()) {
            (Some(left), Some(right)) if left == right => {
                old.next();
                new.next();
            }
            (Some(left), Some(right)) if left < right => {
                only_old(left);
                old.next();
            }
            (_, Some(right)) => {
                only_new(right);
                new.next();
            }
            (Some(left), None) => {
                only_old(left);
                old.next();
            }
            (None, None) => break,
        }
    }
}

#[cfg(test)]
mod tests {
    use glua_parser::{LuaSyntaxId, LuaSyntaxKind};
    use rowan::{TextRange, TextSize};

    use super::*;
    use crate::db_index::derivation::DerivationKind;

    fn id(file: u32, start: u32) -> DerivationId {
        DerivationId::new(
            DerivationKind::LocalStat,
            FileId::new(file),
            LuaSyntaxId::new(
                LuaSyntaxKind::LocalStat.into(),
                TextRange::at(TextSize::new(start), TextSize::new(1)),
            ),
        )
    }

    fn key(file: u32) -> HashedKey {
        HashedKey::new(FactKey::DeclTree(FileId::new(file)))
    }

    #[test]
    fn stored_fact_handles_reject_reused_slots_and_diverged_forks() {
        let mut graph = ReaderGraph::default();
        let slot = graph.intern_read(key(1));
        let mut fork = graph.clone();
        graph.release_key(slot);
        fork.release_key(slot);
        let original = |fact: &FactKey| fact == key(1).key();
        assert_eq!(graph.keys().matching_slot(slot, original), None);
        assert_eq!(graph.intern_read(key(2)), slot);
        assert_eq!(fork.intern_read(key(3)), slot);
        assert_eq!(graph.keys().matching_slot(slot, original), None);
        let fork_key = |fact: &FactKey| fact == key(3).key();
        assert_eq!(graph.keys().matching_slot(slot, fork_key), None);
        assert_eq!(fork.keys().matching_slot(slot, fork_key), Some(slot));
    }

    #[test]
    fn stale_readers_are_those_that_saw_another_fingerprint() {
        let mut graph = ReaderGraph::default();
        graph.replace(id(1, 0), vec![(key(9), Some(5))], vec![key(1)], |_| 0);
        graph.replace(id(2, 0), vec![(key(9), Some(6))], vec![key(2)], |_| 0);

        let stale: Vec<_> = graph.stale_readers(&key(9), |seen| seen == 6).collect();

        assert_eq!(stale, vec![id(1, 0)]);
    }

    /// An edit may move what a base leads to and leave the base as it was.
    #[test]
    fn keys_read_out_of_a_base_are_checked_after_each_edit() {
        let signature = crate::LuaSignatureId::new(FileId::new(1), TextSize::new(0));
        let derived = HashedKey::new(FactKey::SignatureCall(signature));
        let mut graph = ReaderGraph::default();
        let base = graph.intern_read(HashedKey::new(FactKey::Signature(signature)));
        graph.intern_read(derived.clone());

        for _ in 0..2 {
            graph.forget_edits();
            graph.note_edit();

            let checked = [(); 2].map(|()| graph.derived_keys_to_check_slot(base, 7));

            assert_eq!(checked, [vec![derived.clone()], Vec::new()]);
        }
    }

    #[test]
    fn a_member_leaving_its_loop_keeps_only_the_reads_its_last_run_made() {
        let mut graph = ReaderGraph::default();
        graph.replace(id(1, 0), vec![(key(9), Some(5))], vec![key(1)], |_| 0);
        graph.rejoin_loop(&id(1, 0), 1, vec![(key(8), 6)]);
        assert_eq!(graph.reads_of(id(1, 0)).count(), 2);

        graph.leave_loops(&[id(1, 0)]);

        let reads = graph.reads_of(id(1, 0)).collect::<Vec<_>>();
        assert_eq!(reads, [key(9).key()]);
    }

    /// The place an edit moves a read of the last run to can be the one a kept
    /// read had.
    #[test]
    fn a_member_leaving_its_loop_after_an_edit_keeps_the_reads_its_last_run_made() {
        use crate::{LuaDeclId, PositionMap};
        let decl = |position: u32| {
            HashedKey::new(FactKey::Decl(LuaDeclId::new(
                FileId::new(1),
                TextSize::new(position),
            )))
        };
        let mut graph = ReaderGraph::default();
        graph.replace(id(2, 0), vec![(decl(10), Some(5))], vec![key(1)], |_| 0);
        graph.rejoin_loop(&id(2, 0), 1, vec![(decl(20), 6)]);
        let old_text = "a".repeat(40);
        let new_text = format!("{}{old_text}", "b".repeat(10));

        graph.apply_edits(&EditMaps::new([(
            FileId::new(1),
            PositionMap::new(&old_text, &new_text),
        )]));
        graph.leave_loops(&[id(2, 0)]);

        let reads = graph.reads_of(id(2, 0)).collect::<Vec<_>>();
        assert_eq!(reads, [decl(20).key()]);
        assert_eq!(graph.stale_readers(&decl(30), |_| false).count(), 0);
    }

    #[test]
    fn replace_drops_old_edges_and_reports_outputs_no_longer_produced() {
        let mut graph = ReaderGraph::default();
        graph.replace(
            id(1, 0),
            vec![(key(9), Some(5))],
            vec![key(1), key(2)],
            |_| 0,
        );

        let dropped = graph.replace(id(1, 0), vec![(key(8), Some(1))], vec![key(2)], |_| 0);

        assert_eq!(dropped, vec![key(1)]);
        assert_eq!(graph.stale_readers(&key(9), |seen| seen == 0).count(), 0);
        assert_eq!(graph.producers(&key(1)).count(), 0);
        assert_eq!(graph.producers(&key(2)).collect::<Vec<_>>(), vec![id(1, 0)]);
    }

    #[test]
    fn a_read_kept_across_evaluations_holds_the_latest_fingerprint() {
        let mut graph = ReaderGraph::default();
        graph.replace(
            id(1, 0),
            vec![(key(9), Some(5)), (key(8), Some(1))],
            vec![],
            |_| 0,
        );

        graph.replace(id(1, 0), vec![(key(9), Some(7))], vec![], |_| 0);

        assert_eq!(graph.stale_readers(&key(9), |seen| seen == 7).count(), 0);
        assert_eq!(
            graph
                .stale_readers(&key(9), |seen| seen == 5)
                .collect::<Vec<_>>(),
            vec![id(1, 0)]
        );
        assert_eq!(graph.stale_readers(&key(8), |_| false).count(), 0);
        assert_eq!(
            graph.reads_of(id(1, 0)).collect::<Vec<_>>(),
            vec![key(9).key()]
        );
    }

    #[test]
    fn a_kept_derivation_takes_the_id_another_leaves() {
        let mut graph = ReaderGraph::default();
        for (at, output) in [(0, 1), (10, 2), (20, 3)] {
            graph.replace(id(1, at), vec![(key(9), Some(5))], vec![key(output)], |_| 0);
        }
        let keep = [(id(1, 0), id(1, 10)), (id(1, 10), id(1, 20))];

        let removed =
            graph.replace_file_derivations(&[FileId::new(1)], &keep.into_iter().collect());

        assert_eq!(removed, vec![(id(1, 20), Box::from([key(3)]))]);
        assert!(!graph.contains(id(1, 0)));
        assert_eq!(graph.producers(&key(1)).collect::<Vec<_>>(), [id(1, 10)]);
        assert_eq!(graph.producers(&key(2)).collect::<Vec<_>>(), [id(1, 20)]);
        assert_eq!(graph.stale_readers(&key(9), |_| false).count(), 2);

        graph.detach_derivations(&[id(1, 10)]);

        assert_eq!(
            graph
                .derivations_of_file(FileId::new(1))
                .collect::<Vec<_>>(),
            [id(1, 20)]
        );
        assert_eq!(graph.stale_readers(&key(9), |_| false).count(), 1);
    }

    #[test]
    fn a_key_nothing_refers_to_is_forgotten_and_its_slot_reused() {
        let mut graph = ReaderGraph::default();
        graph.replace(id(1, 0), vec![(key(9), Some(5))], vec![key(1)], |_| 0);
        graph.replace(id(1, 0), vec![], vec![], |_| 0);

        assert_eq!(graph.read_keys().count(), 0);
        assert_eq!(graph.producers(&key(1)).count(), 0);

        graph.replace(id(1, 0), vec![(key(7), Some(1))], vec![key(6)], |_| 0);

        assert_eq!(graph.table.keys.len(), 2);
    }

    #[test]
    fn remove_file_returns_outputs_and_forgets_its_readers() {
        let mut graph = ReaderGraph::default();
        graph.replace(id(1, 0), vec![(key(9), Some(5))], vec![key(1)], |_| 0);
        graph.replace(id(2, 0), vec![(key(1), Some(5))], vec![key(2)], |_| 0);

        let removed = graph.remove_files(&[FileId::new(1)]);

        assert_eq!(removed.len(), 1);
        assert_eq!(&*removed[0].1, &[key(1)]);
        assert_eq!(graph.stale_readers(&key(9), |seen| seen == 0).count(), 0);
        assert_eq!(
            graph
                .stale_readers(&key(1), |seen| seen == 0)
                .collect::<Vec<_>>(),
            vec![id(2, 0)]
        );
        assert_eq!(graph.derivations_of_file(FileId::new(1)).count(), 0);
    }

    #[test]
    fn a_derivation_writing_another_files_key_is_its_foreign_producer() {
        let mut graph = ReaderGraph::default();
        graph.replace(id(2, 0), vec![], vec![key(1), key(2)], |_| 0);

        assert_eq!(graph.foreign_producers(FileId::new(1)), vec![id(2, 0)]);
        assert!(graph.foreign_producers(FileId::new(2)).is_empty());

        graph.replace(id(2, 0), vec![], vec![key(2)], |_| 0);

        assert!(graph.foreign_producers(FileId::new(1)).is_empty());
    }

    #[test]
    fn a_derivation_still_writing_another_files_key_stays_its_foreign_producer() {
        let other_key = HashedKey::new(FactKey::LoadSites(FileId::new(1)));
        let mut kept = ReaderGraph::default();
        kept.replace(id(2, 0), vec![], vec![key(1), other_key.clone()], |_| 0);
        kept.replace(id(2, 0), vec![], vec![other_key.clone()], |_| 0);
        let mut swapped = ReaderGraph::default();
        swapped.replace(id(2, 0), vec![], vec![key(1)], |_| 0);
        swapped.replace(id(2, 0), vec![], vec![other_key], |_| 0);

        assert_eq!(kept.foreign_producers(FileId::new(1)), vec![id(2, 0)]);
        assert_eq!(swapped.foreign_producers(FileId::new(1)), vec![id(2, 0)]);
    }

    #[test]
    fn a_slot_one_member_drops_stays_live_for_another_member_of_its_group() {
        let mut graph = ReaderGraph::default();
        let mut table = graph.lend_keys();
        let slot = table.intern_read(key(9), 0);
        assert!(table.log(slot, 1, 1).0.is_some());
        assert_eq!(table.intern_read(key(9), 0), slot);
        assert!(table.log(slot, 2, 2).0.is_some());
        graph.restore_keys(table);
        let producer = DerivationId::new(
            DerivationKind::LocalStat,
            FileId::new(9),
            LuaSyntaxId::new(
                LuaSyntaxKind::LocalStat.into(),
                TextRange::at(TextSize::new(0), TextSize::new(1)),
            ),
        );

        let mut released = Vec::new();
        graph.replace_slots(
            producer,
            vec![(slot, None)],
            vec![key(9)],
            Vec::new(),
            |_| 0,
            &mut released,
            super::super::new_stamp(),
        );
        graph.replace_slots(
            id(2, 0),
            vec![(slot, None)],
            vec![],
            Vec::new(),
            |_| 5,
            &mut released,
            super::super::new_stamp(),
        );
        graph.release_keys(released);

        assert_eq!(
            graph.reads_of(id(2, 0)).collect::<Vec<_>>(),
            vec![key(9).key()]
        );
        assert_eq!(graph.reads_of(producer).count(), 0);
    }

    #[test]
    fn a_slot_one_member_stops_producing_stays_live_for_another_member_of_its_group() {
        let mut graph = ReaderGraph::default();
        graph.replace(id(1, 0), vec![], vec![key(9)], |_| 0);
        let mut table = graph.lend_keys();
        let slot = table.intern_read(key(9), 1);
        graph.restore_keys(table);

        let mut released = Vec::new();
        graph.replace_slots(
            id(1, 0),
            vec![],
            vec![],
            Vec::new(),
            |_| 0,
            &mut released,
            super::super::new_stamp(),
        );
        graph.replace_slots(
            id(2, 0),
            vec![(slot, None)],
            vec![],
            Vec::new(),
            |_| 5,
            &mut released,
            super::super::new_stamp(),
        );
        graph.release_keys(released);

        assert_eq!(
            graph.reads_of(id(2, 0)).collect::<Vec<_>>(),
            vec![key(9).key()]
        );
        assert_eq!(graph.producers(&key(9)).count(), 0);
    }

    #[test]
    fn an_evaluation_begun_inside_another_suspends_it_until_it_ends() {
        use super::super::{begin, end};

        let _recording = begin(id(1, 0));
        let _recording = begin(id(2, 0));

        assert_eq!(end().id, id(2, 0));
        assert_eq!(end().id, id(1, 0));
    }

    fn groups(readers: &Readers) -> Vec<(Fingerprint, Vec<DerivIdx>)> {
        readers
            .groups()
            .map(|(seen, derivs)| (seen, derivs.to_vec()))
            .collect()
    }

    /// Ops applied together leave the readers exactly as applying them one at
    /// a time does: the same groups, in the same order and form, over random
    /// sequences that move readers between several values, insert, see and
    /// remove the same reader more than once, and empty and refill groups.
    #[test]
    fn reader_ops_applied_together_match_them_applied_one_at_a_time() {
        let mut state = 0x9e37_79b9_7f4a_7c15_u64;
        let mut next = |bound: u64| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state % bound
        };
        for case in 0..2000 {
            let mut start = Readers::default();
            for _ in 0..next(40) {
                start.insert(next(30) as DerivIdx, next(4));
            }
            let mut one_by_one = start.clone();
            let mut ops = Vec::new();
            for _ in 0..1 + next(30) {
                let deriv = next(30) as DerivIdx;
                let op = match next(3) {
                    // Seen names a current reader, as a record's diff does.
                    0 if one_by_one.group_of(deriv).is_some() => ReaderOp::Seen(deriv, next(4)),
                    0 | 1 => ReaderOp::Insert(deriv, next(4)),
                    _ => ReaderOp::Remove(deriv),
                };
                op.apply(&mut one_by_one);
                ops.push((0, op));
            }
            let mut together = start;
            together.apply_all(&ops);

            assert_eq!(
                format!("{together:?}"),
                format!("{one_by_one:?}"),
                "case {case}: {ops:?}"
            );
        }
    }

    #[test]
    fn a_reader_that_sees_the_value_the_others_saw_rejoins_their_group() {
        let mut readers = Readers::default();
        readers.insert(1, 5);
        readers.insert(2, 5);
        readers.insert(3, 6);

        readers.insert(3, 5);

        assert_eq!(groups(&readers), vec![(5, vec![1, 2, 3])]);
    }

    #[test]
    fn relabelling_one_group_as_another_merges_them() {
        let mut readers = Readers::default();
        readers.insert(1, 5);
        readers.insert(2, 6);
        readers.insert(3, 6);

        readers.relabel(6, 5);

        assert_eq!(groups(&readers), vec![(5, vec![1, 2, 3])]);
    }

    #[test]
    fn removing_the_only_reader_of_a_value_leaves_the_others_group() {
        let mut readers = Readers::default();
        readers.insert(1, 5);
        readers.insert(2, 5);
        readers.insert(3, 6);

        readers.remove(3);

        assert_eq!(
            (groups(&readers), readers.seen_by(2)),
            (vec![(5, vec![1, 2])], 5)
        );
    }

    /// Deleting text moves a key after the deletion onto the place of one
    /// inside it: a derivation that read both reads one key, at one value.
    #[test]
    fn a_reader_of_two_keys_an_edit_merges_leaves_no_reader_behind() {
        use crate::{LuaDeclId, PositionMap};
        let decl = |position: u32| {
            HashedKey::new(FactKey::Decl(LuaDeclId::new(
                FileId::new(1),
                TextSize::new(position),
            )))
        };
        let mut graph = ReaderGraph::default();
        graph.replace(
            id(2, 0),
            vec![(decl(20), Some(5)), (decl(30), Some(6))],
            vec![],
            |_| 0,
        );
        let old_text = format!("{}{}{}", "a".repeat(20), "b".repeat(10), "c".repeat(10));
        let new_text = format!("{}{}", "a".repeat(20), "c".repeat(10));
        graph.apply_edits(&EditMaps::new([(
            FileId::new(1),
            PositionMap::new(&old_text, &new_text),
        )]));

        graph.remove_files(&[FileId::new(2)]);

        assert_eq!(graph.stale_readers(&decl(20), |_| false).count(), 0);
    }

    /// A key a derivation writes follows an edit that moves it, as its reads
    /// do, even through a chain where one key moves onto another's place.
    #[test]
    fn a_written_key_moves_with_its_producer_when_an_edit_shifts_it() {
        use crate::{LuaDeclId, PositionMap};
        let decl = |position: u32| {
            HashedKey::new(FactKey::Decl(LuaDeclId::new(
                FileId::new(1),
                TextSize::new(position),
            )))
        };
        let mut graph = ReaderGraph::default();
        graph.replace(id(2, 0), vec![], vec![decl(20), decl(30)], |_| 0);
        let old_text = "a".repeat(40);
        let new_text = format!("{}{}", "b".repeat(10), "a".repeat(40));

        graph.apply_edits(&EditMaps::new([(
            FileId::new(1),
            PositionMap::new(&old_text, &new_text),
        )]));

        let mut outputs = graph
            .outputs_of(id(2, 0))
            .map(|key| HashedKey::new(key.clone()))
            .collect::<Vec<_>>();
        outputs.sort_by_key(|key| format!("{:?}", key.key()));
        let producers = [20, 30, 40].map(|at| graph.producers(&decl(at)).collect::<Vec<_>>());
        assert_eq!(
            (outputs, producers),
            (
                vec![decl(30), decl(40)],
                [vec![], vec![id(2, 0)], vec![id(2, 0)]]
            )
        );
    }

    /// What a derivation contributed is filed under its id, which an edit of
    /// its file moves, but stays its writer's: the file does not own the key.
    #[test]
    fn a_contribution_moves_with_the_derivation_it_is_filed_under() {
        use crate::PositionMap;
        let contributions = |start: u32| {
            [
                FactKey::type_contrib,
                FactKey::path_class_contrib,
                FactKey::decl_contrib,
                FactKey::reference_contrib,
                FactKey::operator_contrib,
            ]
            .map(|key_of| HashedKey::new(key_of(id(1, start))))
        };
        let edited = FileId::new(1);
        let mut graph = ReaderGraph::default();
        let reads = contributions(20).map(|key| (key, Some(5)));
        graph.replace(id(2, 0), reads.to_vec(), vec![], |_| 0);
        graph.replace(id(3, 0), vec![], contributions(20).to_vec(), |_| 0);
        let old_text = "a".repeat(40);
        let new_text = format!("{}{old_text}", "b".repeat(10));

        assert_eq!(
            graph.file_owned_read_keys(&FxHashSet::from_iter([edited])),
            []
        );
        graph.apply_edits(&EditMaps::new([(
            edited,
            PositionMap::new(&old_text, &new_text),
        )]));

        for (old, new) in contributions(20).iter().zip(&contributions(30)) {
            assert!(!graph.is_read(old) && graph.is_read(new), "{new:?}");
            assert_eq!(graph.producers(old).count(), 0, "{old:?}");
            assert_eq!(graph.producers(new).collect::<Vec<_>>(), [id(3, 0)]);
        }
    }

    #[test]
    fn apply_edits_preserves_moved_reads_and_outputs_across_many_derivations() {
        use crate::{LuaDeclId, PositionMap};
        let decl = |file: u32, position: u32| {
            HashedKey::new(FactKey::Decl(LuaDeclId::new(
                FileId::new(file),
                TextSize::new(position),
            )))
        };
        let mut graph = ReaderGraph::default();
        let deriv_count = 64u32;
        for i in 0..deriv_count {
            let d = id(2, i * 4);
            let read_moved_a = decl(1, 20 + i);
            let read_moved_b = decl(1, 30 + i);
            let read_fixed = decl(3, 5 + i);
            let out_moved_a = decl(1, 25 + i);
            let out_moved_b = decl(1, 35 + i);
            graph.replace(
                d,
                vec![
                    (read_moved_a, Some(1)),
                    (read_moved_b, Some(2)),
                    (read_fixed, Some(3)),
                ],
                vec![out_moved_a, out_moved_b],
                |_| 0,
            );
        }
        let old_text = "a".repeat(160);
        let new_text = format!("{}{}", "b".repeat(10), "a".repeat(160));
        graph.apply_edits(&EditMaps::new([(
            FileId::new(1),
            PositionMap::new(&old_text, &new_text),
        )]));

        for i in 0..deriv_count {
            let d = id(2, i * 4);
            let mut outputs = graph
                .outputs_of(d)
                .map(|key| HashedKey::new(key.clone()))
                .collect::<Vec<_>>();
            outputs.sort_by_key(|key| format!("{:?}", key.key()));
            let mut expected_outputs = vec![decl(1, 35 + i), decl(1, 45 + i)];
            expected_outputs.sort_by_key(|key| format!("{:?}", key.key()));
            assert_eq!(outputs, expected_outputs, "outputs mismatch for deriv {i}");

            let deriv_idx = graph.derivations.iter().position(|e| e.id == d).unwrap();
            let record = graph.derivations[deriv_idx].record.as_ref().unwrap();
            let mut reads = record
                .reads()
                .map(|slot| HashedKey::new(graph.table.key(slot).clone()))
                .collect::<Vec<_>>();
            reads.sort_by_key(|key| format!("{:?}", key.key()));
            let mut expected_reads = vec![decl(1, 30 + i), decl(1, 40 + i), decl(3, 5 + i)];
            expected_reads.sort_by_key(|key| format!("{:?}", key.key()));
            assert_eq!(reads, expected_reads, "reads mismatch for deriv {i}");
        }

        graph.remove_files(&[FileId::new(2)]);
        for i in 0..deriv_count {
            assert_eq!(graph.stale_readers(&decl(1, 30 + i), |_| false).count(), 0);
            assert_eq!(graph.producers(&decl(1, 35 + i)).count(), 0);
        }
    }

    /// A key read after an edit built the positional index is renamed by the
    /// next edit like every key read before it.
    #[test]
    fn a_key_read_after_an_edit_is_renamed_by_the_next() {
        use crate::{LuaDeclId, PositionMap};
        let decl = |position: u32| {
            HashedKey::new(FactKey::Decl(LuaDeclId::new(
                FileId::new(1),
                TextSize::new(position),
            )))
        };
        let insert = |at: usize| {
            let old_text = "a".repeat(40);
            let new_text = format!("{}b{}", "a".repeat(at), "a".repeat(40 - at));
            EditMaps::new([(FileId::new(1), PositionMap::new(&old_text, &new_text))])
        };
        let mut graph = ReaderGraph::default();
        graph.replace(id(2, 0), vec![(decl(20), Some(5))], vec![], |_| 0);
        graph.apply_edits(&insert(0));
        graph.replace(id(3, 0), vec![(decl(30), Some(6))], vec![], |_| 0);

        let applied = graph.apply_edits(&insert(0));

        assert!(applied.moved.contains(&decl(31)), "{:?}", applied.moved);
        assert_eq!(graph.stale_readers(&decl(31), |_| false).count(), 1);
    }

    /// Whether a source layer's outputs in its own file are filed from their
    /// keys or from the hashes taken once a stage ended, the same facts have it
    /// as producer and the same ones are live.
    #[test]
    fn source_outputs_filed_by_hash_are_those_filed_by_key() {
        use super::super::{begin, end};

        let source = DerivationId {
            kind: DerivationKind::Source,
            ..id(1, 0)
        };
        let decl = |position| {
            FactKey::Decl(crate::LuaDeclId::new(
                source.file_id,
                TextSize::new(position),
            ))
        };
        let name = || FactKey::ReferencesByName("shared".into());
        let reader = id(2, 0);
        let file = |by_hash: bool| {
            let _recording = begin(source);
            for key in [decl(1), decl(2), name(), FactKey::DeclTree(source.file_id)] {
                super::super::note_write(|| key);
            }
            let mut evaluation = end();
            evaluation.fingerprint_stage(|_| 0);
            let own = if by_hash {
                evaluation.take_own_source_outputs()
            } else {
                Vec::new()
            };
            assert_eq!(own.len(), if by_hash { 2 } else { 0 });
            let (id, reads, outputs) = evaluation.into_parts(|_| 0);
            let mut graph = ReaderGraph::default();
            graph.replace_batch([SourceRecord {
                id,
                reads,
                outputs: &outputs,
                own,
            }]);
            let read = [decl(1), decl(3), name()].map(|key| (HashedKey::new(key), Some(0)));
            graph.replace(reader, read.to_vec(), vec![], |_| 0);
            let mut live = graph.live_source_outputs(&FxHashSet::from_iter([source.file_id]));
            live.sort_unstable_by_key(HashedKey::hash);
            let produced = [decl(1), decl(2), decl(3), name()]
                .map(|key| graph.producers_of_fact(&key).collect::<Vec<_>>());
            (live, produced)
        };

        let (live, produced) = file(false);
        assert_eq!(live.len(), 2);
        assert_eq!(produced, [vec![source], vec![source], vec![], vec![source]]);
        assert_eq!(file(true), (live, produced));
    }

    #[test]
    fn a_key_keeps_its_other_producers_when_its_first_stops() {
        let mut graph = ReaderGraph::default();
        graph.replace(id(1, 0), vec![], vec![key(9)], |_| 0);
        graph.replace(id(2, 0), vec![], vec![key(9)], |_| 0);
        graph.replace(id(3, 0), vec![], vec![key(9)], |_| 0);

        graph.replace(id(1, 0), vec![], vec![], |_| 0);

        let mut producers = graph.producers(&key(9)).collect::<Vec<_>>();
        producers.sort();
        assert_eq!(producers, vec![id(2, 0), id(3, 0)]);
    }

    #[test]
    fn a_key_read_before_and_produced_now_stays_live() {
        let mut graph = ReaderGraph::default();
        graph.replace(id(1, 0), vec![(key(9), Some(5))], vec![], |_| 0);

        graph.replace(id(1, 0), vec![], vec![key(9)], |_| 0);

        assert_eq!(graph.producers(&key(9)).collect::<Vec<_>>(), vec![id(1, 0)]);
        assert_eq!(
            graph.outputs_of(id(1, 0)).collect::<Vec<_>>(),
            vec![key(9).key()]
        );
    }

    /// The records of `id` and the readers and producers of `keys`, as the
    /// graph holds them.
    fn filed_state(graph: &ReaderGraph, id: DerivationId, keys: &[HashedKey]) -> String {
        let keyed = keys
            .iter()
            .map(|key| {
                let slot = graph.table.find(key).expect("a filed key is interned");
                (
                    format!("{:?}", graph.table.keys[slot as usize].readers),
                    graph.producers(key).collect::<Vec<_>>(),
                )
            })
            .collect::<Vec<_>>();
        format!(
            "{:?} {:?} {} {keyed:?}",
            graph.reads_of(id).collect::<Vec<_>>(),
            graph.outputs_of(id).collect::<Vec<_>>(),
            graph.derivations_of_file(id.file_id).count()
        )
    }

    #[test]
    fn filing_an_unchanged_record_again_leaves_the_graph_as_filing_it_once_does() {
        // Enough reads to spill the record past its inline bytes onto the heap.
        let keys: Vec<_> = (0..21).map(|file| key(100 + file)).collect();
        let fresh = || {
            let mut graph = ReaderGraph::default();
            let slots = keys
                .iter()
                .map(|key| graph.intern_read(key.clone()))
                .collect::<Vec<_>>();
            (graph, slots)
        };
        let file = |graph: &mut ReaderGraph, slots: &[KeyIdx], seen: Fingerprint| {
            let record = KeptRecord {
                id: id(1, 0),
                reads: slots[..20].iter().map(|&slot| (slot, seen)).collect(),
                dropped_reads: Vec::new(),
                outputs: vec![slots[20]],
                new_outputs: Vec::new(),
                guesses: Vec::new(),
            };
            let mut released = Vec::new();
            graph.replace_all_kept(vec![record], &mut released, super::super::new_stamp);
            released
        };
        let (mut once, slots) = fresh();
        file(&mut once, &slots, 5);
        let (mut twice, slots) = fresh();
        file(&mut twice, &slots, 5);
        let reads_filed = |graph: &ReaderGraph| {
            let record = graph.derivations[0]
                .record
                .as_ref()
                .expect("the record is filed");
            assert!(
                matches!(record, Record::Heap { .. }),
                "the filed record spills to the heap"
            );
            record.bytes_ptr()
        };
        let filed = reads_filed(&twice);

        let released = file(&mut twice, &slots, 5);

        assert!(released.is_empty());
        assert_eq!(reads_filed(&twice), filed, "the heap record was reused");
        assert_eq!(
            filed_state(&twice, id(1, 0), &keys),
            filed_state(&once, id(1, 0), &keys)
        );

        file(&mut twice, &slots, 6);
        let (mut other, slots) = fresh();
        file(&mut other, &slots, 6);

        assert_eq!(
            filed_state(&twice, id(1, 0), &keys),
            filed_state(&other, id(1, 0), &keys)
        );
        assert_eq!(twice.stale_readers(&keys[0], |seen| seen == 6).count(), 0);
        assert_eq!(twice.stale_readers(&keys[0], |seen| seen == 5).count(), 1);
    }

    #[test]
    fn a_rebuilt_file_can_refile_its_derivation_slots_in_reverse_order() {
        let mut graph = ReaderGraph::default();
        let file_id = FileId::new(1);
        let records = || {
            (0..128)
                .map(|at| KeptRecord {
                    id: id(file_id.id, at),
                    reads: vec![],
                    dropped_reads: vec![],
                    outputs: vec![],
                    new_outputs: vec![],
                    guesses: vec![],
                })
                .collect()
        };
        graph.replace_all_kept(records(), &mut Vec::new(), super::super::new_stamp);
        assert_eq!(graph.remove_files(&[file_id]).len(), 128);

        graph.replace_all_kept(records(), &mut Vec::new(), super::super::new_stamp);

        assert_eq!(graph.deriv_slot(&id(file_id.id, 0)), Some(127));
        assert!(graph.by_file[&file_id].iter().copied().eq(0..128));
        assert_eq!(graph.remove_files(&[file_id]).len(), 128);
    }

    #[test]
    fn a_large_batch_of_reader_ops_in_one_page_preserves_the_last_fingerprint() {
        let mut graph = ReaderGraph::default();
        let id = id(1, 0);
        let keys = (0..READER_CHUNK as u32 + 64).map(key).collect::<Vec<_>>();
        let slots = keys
            .iter()
            .map(|key| graph.intern_read(key.clone()))
            .collect::<Vec<_>>();
        let record = |seen| KeptRecord {
            id,
            reads: slots.iter().map(|&slot| (slot, seen)).collect(),
            dropped_reads: vec![],
            outputs: vec![],
            new_outputs: vec![],
            guesses: vec![],
        };
        assert_eq!(graph.table.keys.pages().len(), 1);
        graph.replace_all_kept(
            vec![record(1), record(2)],
            &mut Vec::new(),
            super::super::new_stamp,
        );
        assert!(keys.iter().all(|key| {
            graph.stale_readers(key, |seen| seen == 2).count() == 0
                && graph.stale_readers(key, |seen| seen == 1).count() == 1
        }));
        graph.remove_files(&[id.file_id]);
        assert_eq!(graph.read_keys().count(), 0);
    }

    /// Keys whose bases are looked up before any is interned take the slots
    /// they take one by one, whoever interns a base they share.
    #[test]
    fn keys_looked_up_ahead_intern_as_they_do_one_by_one() {
        let hashed = HashedKey::new;
        let file = FileId::new;
        let filed_base = FactKey::GmodInferFile(file(2));
        let keys = (0..4)
            .flat_map(|id| {
                [
                    FactKey::GmodRealmInputs(file(id)),
                    FactKey::GmodHookEmits(file(id)),
                    FactKey::GmodRealmInputs(file(id)),
                ]
            })
            .collect::<Vec<_>>();
        let mut one_by_one = KeyTable::default();
        one_by_one.intern(hashed(filed_base.clone()), 1);
        let mut ahead = one_by_one.clone();

        let expected = keys
            .iter()
            .map(|key| one_by_one.intern(hashed(key.clone()), 1))
            .collect::<Vec<_>>();
        let looked_up = keys
            .iter()
            .map(|key| ahead.new_key(hashed(key.clone())))
            .collect::<Vec<_>>();
        let slots = looked_up
            .into_iter()
            .map(|key| ahead.intern_new(key, 1).0)
            .collect::<Vec<_>>();

        assert_eq!(slots, expected);
        for id in 0..4 {
            let base = hashed(FactKey::GmodInferFile(file(id)));
            let derived_of = |table: &KeyTable| {
                let slot = table.find(&base).expect("a base is interned with its key");
                (slot, table.derived_slots(slot).to_vec())
            };
            assert_eq!(derived_of(&ahead), derived_of(&one_by_one));
        }
    }

    /// A batch large enough for worker threads gives every key one slot, found
    /// again by its key and read out of its base, reusing freed slots.
    #[test]
    fn a_large_batch_gives_each_key_one_slot() {
        let file = FileId::new;
        let files = PARALLEL_INTERN as u32;
        let hashed = |key: &FactKey| HashedKey::new(key.clone());
        let mut table = KeyTable::default();
        let filed = (0..files / 2)
            .map(|id| (id, table.intern(key(id), 1)))
            .collect::<Vec<_>>();
        let freed = table.intern(HashedKey::new(FactKey::GmodRealmInputs(file(files))), 1);
        table.unfile(
            &FactKey::GmodRealmInputs(file(files)),
            freed,
            &mut FxHashSet::default(),
        );
        table.keys[freed as usize].key = None;
        table.free_keys.push(freed);
        let batch = (0..files)
            .flat_map(|id| {
                [
                    key(id).into_key(),
                    FactKey::GmodRealmInputs(file(id)),
                    FactKey::GmodHookEmits(file(id)),
                    FactKey::GmodRealmInputs(file(id)),
                ]
            })
            .collect::<Vec<_>>();
        let new_keys = batch.iter().map(|key| table.new_key(hashed(key))).collect();

        let slots = rayon::ThreadPoolBuilder::new()
            .num_threads(4)
            .build()
            .expect("a pool")
            .install(|| table.intern_all_new(new_keys, 2));

        assert!(table.live_key(freed).is_some(), "a freed slot is reused");
        for (key, slot) in batch.iter().zip(&slots) {
            assert_eq!(table.key(*slot), key);
            assert_eq!(table.find(&hashed(key)), Some(*slot));
        }
        for (id, slot) in filed {
            assert_eq!(table.find(&key(id)), Some(slot));
        }
        for id in 0..files {
            let base = table
                .find(&HashedKey::new(FactKey::GmodInferFile(file(id))))
                .expect("a base is interned with its key");
            let at = id as usize * 4;
            assert_eq!(table.derived_slots(base), &slots[at + 1..at + 3]);
        }
    }

    /// Filing records on worker threads leaves the graph as filing them one by
    /// one does: whoever shares, hands over or stops writing a key.
    #[test]
    fn filing_records_in_parts_leaves_the_graph_as_filing_them_one_by_one_does() {
        let mut seed = 0x1234_5678_u64;
        let mut next = |bound: u32| {
            seed = seed.wrapping_mul(0x5851_F42D_4C95_7F2D).wrapping_add(1);
            (seed >> 33) as u32 % bound
        };
        let mut one_by_one = ReaderGraph::default();
        let keys = (0..60).map(key).collect::<Vec<_>>();
        let slots = keys
            .iter()
            .map(|key| one_by_one.intern_read(key.clone()))
            .collect::<Vec<_>>();
        let mut in_parts = one_by_one.clone();
        for _ in 0..40 {
            let batch = (0..300)
                .filter_map(|at| {
                    if next(3) == 0 {
                        return None;
                    }
                    let mut pick = |count: u32| {
                        let mut picked = (0..count)
                            .map(|_| slots[next(60) as usize])
                            .collect::<Vec<_>>();
                        picked.sort_unstable();
                        picked.dedup();
                        picked
                    };
                    let outputs = pick(2);
                    let mut reads = pick(3);
                    reads.retain(|slot| !outputs.contains(slot));
                    Some((id(at % 7, at), reads, outputs))
                })
                .collect::<Vec<_>>();
            let record =
                |(id, reads, outputs): &(DerivationId, Vec<KeyIdx>, Vec<KeyIdx>)| KeptRecord {
                    id: *id,
                    reads: reads.iter().map(|slot| (*slot, 1)).collect(),
                    dropped_reads: Vec::new(),
                    outputs: outputs.clone(),
                    new_outputs: Vec::new(),
                    guesses: Vec::new(),
                };
            let mut released_one_by_one = Vec::new();
            for filed in &batch {
                one_by_one.replace_kept(
                    record(filed),
                    &mut released_one_by_one,
                    super::super::new_stamp(),
                );
            }
            let prepared = batch
                .iter()
                .map(|filed| {
                    let deriv = in_parts.intern_derivation(filed.0);
                    in_parts.prepare_kept(record(filed), deriv, super::super::new_stamp())
                })
                .collect::<Vec<_>>();
            let mut released_in_parts = Vec::new();
            in_parts.file_prepared(prepared, &mut released_in_parts, None);

            assert_eq!(released_in_parts, released_one_by_one);
            assert_eq!(in_parts.by_file, one_by_one.by_file);
            assert_eq!(in_parts.foreign_producers, one_by_one.foreign_producers);
            for (id, ..) in &batch {
                assert_eq!(
                    filed_state(&in_parts, *id, &keys),
                    filed_state(&one_by_one, *id, &keys)
                );
            }
        }
    }

    /// A large batch frees the slots one at a time would, in the same order,
    /// whichever of its slots repeat, are read, or are already free.
    #[test]
    fn a_large_batch_of_released_slots_frees_the_slots_one_at_a_time_frees() {
        let mut graph = ReaderGraph::default();
        let slots = (0..2 * PARALLEL_RELEASE as u32)
            .map(|file| graph.intern_read(key(1000 + file)))
            .collect::<Vec<_>>();
        let mut released = Vec::new();
        let mut file = |graph: &mut ReaderGraph, id, slots: Vec<KeyIdx>| {
            graph.replace_slots(
                id,
                slots.into_iter().map(|slot| (slot, Some(1))).collect(),
                vec![],
                Vec::new(),
                |_| 0,
                &mut released,
                super::super::new_stamp(),
            );
        };
        file(&mut graph, id(1, 0), slots.clone());
        file(
            &mut graph,
            id(2, 0),
            slots.iter().step_by(3).copied().collect(),
        );
        file(&mut graph, id(1, 0), Vec::new());
        assert!(released.len() >= PARALLEL_RELEASE);
        released.extend(released.clone());
        let mut one_at_a_time = graph.clone();
        for slot in released.iter().copied() {
            one_at_a_time.release_key(slot);
        }

        graph.release_keys(released);

        assert_eq!(graph.table.free_keys, one_at_a_time.table.free_keys);
        assert_eq!(graph.read_keys().count(), one_at_a_time.read_keys().count());
        assert_eq!(graph.read_keys().count(), slots.len().div_ceil(3));
    }

    /// Slots across several chunks are marked written at one stamp, and the
    /// others keep theirs.
    #[test]
    fn marking_keys_written_stamps_exactly_their_slots() {
        let mut graph = ReaderGraph::default();
        let keys = (0..3 * READER_CHUNK as u32)
            .map(|file| key(1000 + file))
            .collect::<Vec<_>>();
        let slots = keys
            .iter()
            .map(|key| graph.intern_read(key.clone()))
            .collect::<Vec<_>>();
        let marked = keys.iter().step_by(2).cloned().collect::<Vec<_>>();

        graph.mark_written(&marked);

        let now = graph.table.last_written();
        for (position, slot) in slots.iter().enumerate() {
            let written = graph.table.written_of(*slot);
            assert_eq!(written == now, position % 2 == 0, "slot {slot}");
        }
    }

    /// Records `id` reading the keys of `reads` and writing those of `writes`.
    fn record(graph: &mut ReaderGraph, id: DerivationId, reads: &[u32], writes: &[u32]) {
        graph.replace(
            id,
            reads.iter().map(|read| (key(*read), Some(0))).collect(),
            writes.iter().map(|write| key(*write)).collect(),
            |_| 0,
        );
    }

    /// Two loops, the second reading the first through a pass between them.
    fn two_loops(graph: &mut ReaderGraph, first_reads: &[u32]) -> [Vec<DerivationId>; 2] {
        record(graph, id(1, 0), first_reads, &[11]);
        record(graph, id(1, 1), &[11], &[12]);
        record(graph, id(2, 0), &[11], &[20]);
        record(graph, id(3, 0), &[20, 32], &[31]);
        record(graph, id(3, 1), &[31], &[32]);
        [vec![id(1, 0), id(1, 1)], vec![id(3, 0), id(3, 1)]]
    }

    #[test]
    fn a_loop_takes_the_latest_stamp_of_those_reaching_it_through_moved_keys_alone() {
        let mut graph = ReaderGraph::default();
        let [first, second] = two_loops(&mut graph, &[12]);
        let loops = [(first.as_slice(), 2), (second.as_slice(), 1)];
        let all = [11, 12, 20, 31, 32]
            .map(key)
            .into_iter()
            .collect::<FxHashSet<_>>();
        let pass_held = all
            .iter()
            .filter(|moved| **moved != key(20))
            .cloned()
            .collect::<FxHashSet<_>>();
        let all = graph.key_slots(&all);
        let pass_held = graph.key_slots(&pass_held);

        assert_eq!(
            graph.latest_upstream_loops(&loops, loops.len(), &all, |_| true, &Stop::never()),
            [None, Some(2)]
        );
        assert_eq!(
            graph.latest_upstream_loops(&loops, loops.len(), &pass_held, |_| true, &Stop::never()),
            [None, None]
        );
        assert_eq!(
            graph.latest_upstream_loops(
                &loops,
                loops.len(),
                &all,
                |kind| kind != DerivationKind::LocalStat,
                &Stop::never()
            ),
            [None, None]
        );
    }

    #[test]
    fn a_loop_asked_for_alone_takes_the_stamp_it_takes_among_all() {
        let mut graph = ReaderGraph::default();
        let [first, second] = two_loops(&mut graph, &[12]);
        let moved = graph.key_slots(&[11, 12, 20, 31, 32].map(key));

        for (asked, others, stamp) in [(&second, &first, Some(2)), (&first, &second, None)] {
            let loops = [(asked.as_slice(), 1), (others.as_slice(), 2)];
            assert_eq!(
                graph.latest_upstream_loops(&loops, 1, &moved, |_| true, &Stop::never()),
                [stamp]
            );
        }
    }

    #[test]
    fn loops_that_reach_each_other_through_moved_keys_take_no_stamp_of_each_other() {
        let mut graph = ReaderGraph::default();
        let [first, second] = two_loops(&mut graph, &[12, 40]);
        record(&mut graph, id(4, 0), &[31], &[40]);
        let loops = [(first.as_slice(), 1), (second.as_slice(), 2)];
        let all = graph.key_slots(&[11, 12, 20, 31, 32, 40].map(key));

        assert_eq!(
            graph.latest_upstream_loops(&loops, loops.len(), &all, |_| true, &Stop::never()),
            [None, None]
        );
    }

    /// The slots, derived keys, free slots and records of `graph`, as filed.
    fn filed_graph(graph: &ReaderGraph) -> String {
        let keys = (0..graph.table.keys.len())
            .map(|slot| {
                let entry = &graph.table.keys[slot];
                format!("{slot} {:?} {:?}", entry.key.as_ref(), entry.readers)
            })
            .collect::<Vec<_>>();
        let records = graph
            .derivations
            .iter()
            .map(|slot| {
                format!(
                    "{:?} {:?}",
                    slot.id,
                    slot.record
                        .as_ref()
                        .map(|record| record.reads().collect::<Vec<_>>())
                )
            })
            .collect::<Vec<_>>();
        let mut derived = graph
            .table
            .derived
            .iter()
            .map(|(base, derived)| (*base, derived.slots.as_slice().to_vec()))
            .collect::<Vec<_>>();
        derived.sort();
        format!(
            "{keys:#?}\n{records:#?}\n{derived:?}\n{:?}",
            graph.table.free_keys
        )
    }

    fn decl_key(file: u32, position: u32) -> HashedKey {
        HashedKey::new(FactKey::Decl(crate::LuaDeclId::new(
            FileId::new(file),
            TextSize::new(position),
        )))
    }

    /// Derivations reading several declarations of file 1, at positions that
    /// neighbour each other, each at a value that varies with the reader.
    fn crowded_decl_graph() -> ReaderGraph {
        let mut graph = ReaderGraph::default();
        for reader in 0..600u32 {
            let mut positions = (1..=5u32)
                .map(|step| (reader * (2 * step + 5)) % 400)
                .collect::<Vec<_>>();
            positions.sort_unstable();
            positions.dedup();
            let mut reads = positions
                .into_iter()
                .map(|position| {
                    let seen = u64::from((reader + position) % 3) + 1;
                    (decl_key(1, position), Some(seen))
                })
                .collect::<Vec<_>>();
            reads.push((decl_key(2, reader % 50), Some(7)));
            graph.replace(id(2, reader), reads, vec![], |_| 0);
        }
        graph
    }

    /// Renames the reads of the keys `edits` moved one key at a time.
    fn renamed_one_at_a_time(graph: &mut ReaderGraph, edits: &EditMaps) -> AppliedEdits {
        let files: FxHashSet<FileId> = edits.files().collect();
        let mut lost = Vec::new();
        let mut renames = Vec::new();
        for slot in graph.table.positional_slots(&files) {
            let entry = &graph.table.keys[slot as usize];
            let Some(key) = entry.key.as_ref().filter(|_| !entry.readers.is_empty()) else {
                continue;
            };
            match edits.map_key(key) {
                Some(new) if new == *key => {}
                Some(new) => renames.push((slot, HashedKey::new(new))),
                None => lost.extend(
                    entry
                        .readers
                        .iter()
                        .map(|(_, deriv)| graph.derivations[deriv as usize].id),
                ),
            }
        }
        let taken = renames
            .iter()
            .map(|(slot, _)| std::mem::take(&mut graph.table.keys[*slot as usize].readers))
            .collect::<Vec<_>>();
        let now = super::super::new_stamp();
        let mut moved = Vec::new();
        let mut rewrites: FxHashMap<DerivIdx, FxHashMap<KeyIdx, KeyIdx>> = FxHashMap::default();
        for ((slot, new_key), readers) in renames.iter().zip(&taken) {
            moved.push(new_key.clone());
            let target = graph.intern_key(new_key.clone(), now);
            for (seen, deriv) in readers.iter() {
                graph.table.keys[target as usize]
                    .readers
                    .insert(deriv, seen);
                rewrites.entry(deriv).or_default().insert(*slot, target);
            }
        }
        for (deriv, rewrite) in rewrites {
            if let Some(record) = graph.derivations[deriv as usize].record.as_mut() {
                let mut reads = record
                    .reads()
                    .map(|key| rewrite.get(&key).copied().unwrap_or(key))
                    .collect::<Vec<_>>();
                reads.sort_unstable();
                reads.dedup();
                *record = record.with_reads(&reads);
            }
        }
        for (slot, _) in &renames {
            graph.release_key(*slot);
        }
        lost.sort();
        lost.dedup();
        AppliedEdits {
            lost,
            moved,
            lost_owners: Vec::new(),
        }
    }

    /// An insertion shifts the declarations after it in chains onto each
    /// other's places, a deletion merges the ones after it onto the places of
    /// the ones it removed.
    #[test]
    fn applying_edits_files_the_graph_as_renaming_one_key_at_a_time_does() {
        use crate::PositionMap;
        let plain = "a".repeat(400);
        let inserted = format!("{}x{}", "a".repeat(150), "a".repeat(250));
        let with_gap = format!("{}{}{}", "a".repeat(100), "b".repeat(10), "c".repeat(290));
        let deleted = format!("{}{}", "a".repeat(100), "c".repeat(290));
        for (old, new) in [(plain, inserted), (with_gap, deleted)] {
            let edits = EditMaps::new([(FileId::new(1), PositionMap::new(&old, &new))]);
            let mut graph = crowded_decl_graph();
            let mut reference = graph.clone();

            let applied = graph.apply_edits(&edits);
            let expected = renamed_one_at_a_time(&mut reference, &edits);

            assert!(!applied.moved.is_empty());
            assert_eq!(applied.lost, expected.lost);
            assert_eq!(applied.moved, expected.moved);
            assert_eq!(filed_graph(&graph), filed_graph(&reference));
        }
    }

    /// Typing and undoing in a file leaves the key table the size it was.
    #[test]
    fn edits_that_cancel_leave_the_key_table_the_size_it_was() {
        use crate::PositionMap;
        let text = "a".repeat(40);
        let grown = format!("b{text}");
        let grow = EditMaps::new([(FileId::new(1), PositionMap::new(&text, &grown))]);
        let shrink = EditMaps::new([(FileId::new(1), PositionMap::new(&grown, &text))]);
        let mut graph = ReaderGraph::default();
        for reader in 0..30 {
            graph.replace(
                id(2, reader),
                vec![(decl_key(1, 5 + reader), Some(5))],
                vec![],
                |_| 0,
            );
        }
        graph.apply_edits(&grow);
        graph.apply_edits(&shrink);
        let settled = (graph.table.keys.len(), graph.table.free_keys.len());

        for _ in 0..10 {
            graph.apply_edits(&grow);
            graph.apply_edits(&shrink);
        }

        assert_eq!(
            (graph.table.keys.len(), graph.table.free_keys.len()),
            settled
        );
        assert_eq!(graph.read_keys().count(), 30);
        assert!((5..35).all(|position| graph.table.find(&decl_key(1, position)).is_some()));
    }

    /// Freeing keys read out of one base together drops them from its list
    /// once, and frees the base after the last, as freeing them singly does.
    #[test]
    fn releasing_derived_keys_in_a_batch_frees_what_releasing_them_singly_frees() {
        let references = |position: u32| {
            HashedKey::new(FactKey::DeclReferences(crate::LuaDeclId::new(
                FileId::new(1),
                TextSize::new(position),
            )))
        };
        let base = HashedKey::new(FactKey::References(FileId::new(1)));
        let mut graph = ReaderGraph::default();
        let slots = (0..40)
            .map(|position| graph.intern_read(references(position)))
            .collect::<Vec<_>>();
        let evens = slots.iter().copied().step_by(2).collect::<Vec<_>>();
        let odds = slots.iter().copied().skip(1).step_by(2).collect::<Vec<_>>();
        let mut batched = graph.clone();
        let mut singly = graph.clone();

        batched.release_keys(evens.clone());
        for slot in &evens {
            singly.release_key(*slot);
        }

        assert_eq!(filed_graph(&batched), filed_graph(&singly));
        assert_eq!(
            batched.derived_keys(&base),
            (0..40)
                .skip(1)
                .step_by(2)
                .map(references)
                .collect::<Vec<_>>()
        );

        batched.release_keys(odds.clone());
        for slot in &odds {
            singly.release_key(*slot);
        }

        assert_eq!(filed_graph(&batched), filed_graph(&singly));
        assert!(batched.find_slot(&base).is_none());
    }

    #[test]
    fn readers_apply_all_single_fingerprint_fast_path_matches_sequential() {
        let scenarios: &[(&[ReaderOp], &[ReaderOp])] = &[
            (
                &[],
                &[
                    ReaderOp::Insert(5, 77),
                    ReaderOp::Insert(2, 77),
                    ReaderOp::Insert(5, 77),
                ],
            ),
            (
                &[ReaderOp::Insert(3, 77)],
                &[ReaderOp::Insert(1, 77), ReaderOp::Insert(9, 77)],
            ),
            (
                &[ReaderOp::Insert(3, 77)],
                &[ReaderOp::Insert(3, 77), ReaderOp::Insert(3, 77)],
            ),
            (
                &[
                    ReaderOp::Insert(1, 77),
                    ReaderOp::Insert(4, 77),
                    ReaderOp::Insert(9, 77),
                ],
                &[
                    ReaderOp::Insert(2, 77),
                    ReaderOp::Insert(4, 77),
                    ReaderOp::Insert(12, 77),
                ],
            ),
            (
                &[ReaderOp::Insert(1, 77), ReaderOp::Insert(4, 77)],
                &[
                    ReaderOp::Insert(2, 88),
                    ReaderOp::Remove(1),
                    ReaderOp::Seen(4, 88),
                ],
            ),
        ];

        for (initial, batch) in scenarios {
            let mut batched = Readers::default();
            let mut sequential = Readers::default();
            for &op in *initial {
                op.apply(&mut batched);
                op.apply(&mut sequential);
            }
            let keyed: Vec<(KeyIdx, ReaderOp)> = batch.iter().map(|&op| (0, op)).collect();
            batched.apply_all(&keyed);
            for &op in *batch {
                op.apply(&mut sequential);
            }
            let batched_vec: Vec<_> = batched.iter().collect();
            let sequential_vec: Vec<_> = sequential.iter().collect();
            assert_eq!(batched_vec, sequential_vec);
        }
    }

    #[test]
    fn compact_group_in_place_insert_and_remove_across_varint_boundaries() {
        use std::collections::BTreeSet;

        // Exercise 1-, 2-, 3-, and 4-byte LEB128 boundaries (127/128, 16383/16384, 2^21)
        // plus front (0), middle, duplicate, and back mutations.
        let mut group = CompactGroup::from_sorted(42, &[10, 200]);
        let mut expected: BTreeSet<DerivIdx> = [10, 200].into_iter().collect();

        let assert_matches = |g: &CompactGroup, exp: &BTreeSet<DerivIdx>| {
            let actual = g.to_vec();
            let want: Vec<DerivIdx> = exp.iter().copied().collect();
            assert_eq!(actual, want);
            assert_eq!(g.len(), want.len());
            assert_eq!(g.last(), want.last().copied().unwrap_or(0));
            for &v in &want {
                assert!(g.contains(v));
            }
        };

        let inserts = [
            0, 10, 200, 5, 137, 138, 64, 128, 16_383, 16_384, 32_768, 1, 2, 2_100_000, 2_097_152,
            16_383, 199, 201,
        ];
        for v in inserts {
            group.insert(v);
            expected.insert(v);
            assert_matches(&group, &expected);
        }

        // Remove front, varint-boundary middle, missing, back, and drain to empty.
        let removals = [
            999_999, 0, 64, 137, 16_384, 2_100_000, 2_097_152, 10, 200, 32_768,
        ];
        for v in removals {
            let removed = group.remove(v);
            assert_eq!(removed, expected.remove(&v));
            assert_matches(&group, &expected);
        }

        while let Some(v) = expected.pop_first() {
            assert!(group.remove(v));
            assert_matches(&group, &expected);
        }
        assert!(!group.remove(0));

        // Re-populate from empty in reverse order to stress front-insert growth.
        for v in (0..500u32).rev().map(|i| i * 131) {
            group.insert(v);
            expected.insert(v);
        }
        assert_matches(&group, &expected);
        // Deterministic pseudo-random interleaved insert/remove stress.
        let mut seed = 0x1234_5678_9abc_def0u64;
        for _ in 0..1_000 {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            let v = ((seed >> 32) as u32) % 40_000;
            if (seed & 1) == 0 {
                group.insert(v);
                expected.insert(v);
            } else {
                assert_eq!(group.remove(v), expected.remove(&v));
            }
        }
        assert_matches(&group, &expected);
        assert!(
            !group.is_small(),
            "large group should have promoted out of SmallGroupHeader"
        );
        let cloned = group.clone();
        assert_matches(&cloned, &expected);

        // Drain back down to a few entries and verify shrink_to_fit demotes to SmallGroupHeader.
        while expected.len() > 3 {
            let v = expected.pop_last().unwrap();
            assert!(group.remove(v));
        }
        group.shrink_to_fit();
        assert!(
            group.is_small(),
            "shrunk small group should demote to SmallGroupHeader"
        );
        assert_matches(&group, &expected);
    }

    /// Groups growing past, shrinking below and split between fingerprints
    /// around [`LONG_GROUP`] hold what a map from reader to fingerprint does,
    /// whether their ops are applied one by one or together.
    #[test]
    fn long_reader_groups_hold_what_a_map_does() {
        use std::collections::BTreeMap;

        let mut seed = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = |bound: usize| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            (seed >> 33) as usize % bound
        };
        let mut readers = Readers::default();
        let mut expected = BTreeMap::<DerivIdx, Fingerprint>::new();
        let mut was_long = 0;
        // Per phase: how many batches, how large, how likely each op inserts,
        // out of ten, and whether an insert may see another fingerprint.
        for (batches, size, inserts, regroups) in [
            (60, 60, 10, false),
            (400, 1, 6, false),
            (40, 90, 5, false),
            (40, 90, 5, true),
            (40, 90, 1, false),
            (900, 3, 3, true),
            (3, 2_500, 10, false),
            (6, 1_500, 0, false),
        ] {
            for _ in 0..batches {
                let ops = (0..size)
                    .map(|_| {
                        let deriv = next(6_000) as DerivIdx;
                        let op = if next(10) < inserts {
                            let seen = if regroups && next(400) == 0 { 6 } else { 5 };
                            expected.insert(deriv, seen);
                            ReaderOp::Insert(deriv, seen)
                        } else {
                            expected.remove(&deriv);
                            ReaderOp::Remove(deriv)
                        };
                        (0, op)
                    })
                    .collect::<Vec<(KeyIdx, ReaderOp)>>();
                readers.apply_all(&ops);
                let mut held = readers
                    .iter()
                    .map(|(seen, deriv)| (deriv, seen))
                    .collect::<Vec<_>>();
                held.sort_unstable();
                assert!(held.iter().copied().eq(expected.clone()));
                if let Readers::Long(group) = &readers {
                    was_long += 1;
                    assert_eq!(group.len, expected.len());
                    assert!(
                        group
                            .chunks
                            .iter()
                            .all(|chunk| (1..=MAX_CHUNK_READERS).contains(&chunk.len()))
                    );
                }
                for (deriv, seen) in expected.iter().step_by(97) {
                    assert_eq!(readers.group_of(*deriv), Some(*seen));
                    assert_eq!(readers.group_of(deriv + 6_000), None);
                }
            }
            let to = readers.groups().next().map(|(seen, _)| seen);
            if let Some(from) = to {
                readers.relabel(from, 5);
                for seen in expected.values_mut().filter(|seen| **seen == from) {
                    *seen = 5;
                }
            }
        }
        assert!(was_long > 100, "only {was_long} batches left a long group");
    }

    #[test]
    fn sparse_paged_stamps_only_materializes_touched_pages() {
        let mut stamps = SparsePaged::<u32>::default();
        assert!(stamps.is_empty());
        assert!(stamps.get(5_000_000).is_none());

        *stamps.slot_mut(5_000_000) = 99;
        assert_eq!(stamps.get(5_000_000), Some(&99));
        assert!(stamps.get(0).is_none());
        // One 1024-slot page (~4 KiB) + outer page pointers (~80 KiB), nowhere near 80 MiB.
        assert!(stamps.heap_bytes() < 256 * 1024);

        let mut slots = vec![10, 5_000_001, 2_048, 12];
        slots.sort_unstable();
        stamps.par_update_sorted(&slots, |s| *s as usize, |stamp| *stamp = 123);
        for slot in slots {
            assert_eq!(stamps.get(slot as usize), Some(&123));
        }
        assert!(stamps.get(1_024).is_none());

        stamps.clear_and_free();
        assert!(stamps.is_empty());
        assert_eq!(stamps.heap_bytes(), 0);
    }

    #[test]
    fn stamps_further_apart_than_a_slot_holds_keep_their_order() {
        let late = 3 * u64::from(u32::MAX);
        let mut stamps = StampPages::default();
        stamps.set_written(0, 10);
        stamps.set_written(1, u64::MAX);
        stamps.set_logged(2, 20);

        stamps.set_written(3, late);
        assert_eq!(stamps.written(3), late);
        assert!((10..late).contains(&stamps.written(0)));
        assert_eq!(stamps.written(1), u64::MAX);
        assert_eq!(stamps.written(2), 0);

        assert!(stamps.log(2, late + 1).is_some_and(|before| before < late));
        assert_eq!(stamps.log(2, late + 1), None);
        assert_eq!(stamps.logged(2), late + 1);
    }

    /// The loops a search reports are the ones their definition names, over
    /// shared keys, keys read out of others and derivations it does not follow.
    #[test]
    fn loops_along_writes_are_the_first_selected_ones_that_hold_a_root() {
        const NODES: usize = 14;
        let mut seed = 0x5DEE_CE66_u64;
        let mut next = |bound: usize| {
            seed = seed.wrapping_mul(0x5851_F42D_4C95_7F2D).wrapping_add(1);
            (seed >> 33) as usize % bound
        };
        let follows = |kind: DerivationKind| kind == DerivationKind::LocalStat;
        let selects = |lp: &[DerivationId]| lp.len() != 3;
        let (mut found, mut ordered) = (0, 0);
        for _ in 0..6_000 {
            let mut graph = ReaderGraph::default();
            let ids = (0..NODES)
                .map(|at| {
                    let mut id = id(50 + at as u32, 0);
                    if next(6) == 0 {
                        id.kind = DerivationKind::Closure;
                    }
                    id
                })
                .collect::<Vec<_>>();
            for id in &ids {
                let mut pick = |count: usize| {
                    (0..count)
                        .map(|_| {
                            let file = next(11) as u32;
                            if next(3) == 0 {
                                HashedKey::new(FactKey::GmodRealmAt(
                                    FileId::new(file),
                                    TextSize::new(next(2) as u32),
                                ))
                            } else {
                                HashedKey::new(FactKey::GmodRealm(FileId::new(file)))
                            }
                        })
                        .collect::<Vec<_>>()
                };
                let reads = pick(2).into_iter().map(|key| (key, Some(1))).collect();
                let outputs = pick(1);
                graph.replace(*id, reads, outputs, |_| 1);
            }
            let roots = (0..1 + next(3)).map(|_| next(NODES)).collect::<Vec<_>>();

            let edges = ids
                .iter()
                .map(|writer| {
                    let outputs = graph.outputs_of(*writer).collect::<Vec<_>>();
                    (0..NODES)
                        .filter(|reader| {
                            ids[*reader] != *writer
                                && graph.reads_of(ids[*reader]).any(|read| {
                                    outputs.contains(&read)
                                        || read.base().is_some_and(|base| outputs.contains(&&base))
                                })
                        })
                        .collect::<Vec<_>>()
                })
                .collect::<Vec<_>>();
            let reach = |from: &[usize]| {
                let mut reached = FxHashSet::default();
                let mut pending = from.to_vec();
                while let Some(at) = pending.pop() {
                    for to in &edges[at] {
                        if (follows(ids[*to].kind) || roots.contains(to)) && reached.insert(*to) {
                            pending.push(*to);
                        }
                    }
                }
                reached
            };
            let mut searched = reach(&roots);
            searched.extend(roots.iter().copied());
            let reached = (0..NODES).map(|at| reach(&[at])).collect::<Vec<_>>();
            let mut loops = searched
                .iter()
                .map(|at| {
                    let mut members = (0..NODES)
                        .filter(|other| {
                            other == at
                                || reached[*at].contains(other) && reached[*other].contains(at)
                        })
                        .collect::<Vec<_>>();
                    members.sort_by_key(|member| ids[*member]);
                    members
                })
                .filter(|lp| lp.len() > 1 && lp.iter().any(|member| roots.contains(member)))
                .filter(|lp| selects(&lp.iter().map(|at| ids[*at]).collect::<Vec<_>>()))
                .collect::<Vec<_>>();
            loops.sort_unstable();
            loops.dedup();
            let mut expected = loops
                .iter()
                .filter(|lp| {
                    !loops
                        .iter()
                        .any(|other| other != *lp && reached[other[0]].contains(&lp[0]))
                })
                .map(|lp| lp.iter().map(|at| ids[*at]).collect::<Vec<_>>())
                .collect::<Vec<_>>();
            expected.sort_unstable();
            found += expected.len();
            ordered += loops.len() - expected.len();

            for per_job in [1, NODES] {
                assert_eq!(
                    graph.read_loops_along_writes(
                        roots.iter().map(|root| ids[*root]),
                        follows,
                        selects,
                        per_job,
                        &Stop::never(),
                    ),
                    expected
                );
            }
        }
        assert!(
            found > 500 && ordered > 20,
            "{found} loops, {ordered} ordered"
        );
    }
}
