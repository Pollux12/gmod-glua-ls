//! Sampled heap profile for `--features alloc-sample`.
//!
//! Default (live) mode: one allocation per [`DEFAULT_INTERVAL`] bytes is kept
//! with its call stack while it lives, and `BENCH_SAMPLE_AT_MB` writes the
//! stacks of what is live once the live heap first passes that size, and again
//! after indexing, as folded stacks (`frame;frame;... bytes`) to
//! `BENCH_SAMPLE_OUT` (default `heap`).
//!
//! Cumulative churn mode (`BENCH_SAMPLE_CUMULATIVE=1`): samples every
//! `BENCH_SAMPLE_INTERVAL_KB` KiB allocated (default 128 KiB, odd stride to
//! avoid power-of-two phase-locking) without subtracting frees, attributing
//! total allocation churn by call stack across indexing, diagnostics, and
//! incremental edits.

use std::cell::Cell;
use std::collections::HashMap;
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering::Relaxed};

/// Default bytes allocated between two samples on a thread.
const DEFAULT_INTERVAL: usize = 128 << 10;
/// Odd stride near 128 KiB (2^17 - 1, prime) to avoid power-of-two phase-locking.
const DEFAULT_CUMULATIVE_STRIDE: usize = (128 << 10) - 1;
const FRAMES: usize = 64;
const FILTER_BITS: usize = 1 << 26;

thread_local! {
    static UNTIL_SAMPLE: Cell<isize> = const { Cell::new(DEFAULT_INTERVAL as isize) };
    static CUMULATIVE_ACCUM: Cell<usize> = const { Cell::new(0) };
    static BUSY: Cell<bool> = const { Cell::new(false) };
}

struct Sample {
    bytes: usize,
    class: usize,
    frames: [usize; FRAMES],
}

static SAMPLES: Mutex<Option<HashMap<usize, Sample>>> = Mutex::new(None);
static CUMULATIVE: Mutex<Option<HashMap<[usize; FRAMES], u64>>> = Mutex::new(None);
static FILTER: [AtomicU64; FILTER_BITS / 64] = [const { AtomicU64::new(0) }; FILTER_BITS / 64];
static THRESHOLD: AtomicUsize = AtomicUsize::new(usize::MAX);
static DUMPING: AtomicBool = AtomicBool::new(false);
static CUMULATIVE_MODE: AtomicBool = AtomicBool::new(false);
static CUMULATIVE_STRIDE: AtomicUsize = AtomicUsize::new(DEFAULT_CUMULATIVE_STRIDE);
static BASE_ALLOCS: AtomicU64 = AtomicU64::new(0);
static BASE_BYTES: AtomicU64 = AtomicU64::new(0);

fn filter_bit(ptr: usize) -> (usize, u64) {
    let hash = (ptr >> 3).wrapping_mul(0x9E37_79B9_7F4A_7C15) >> (64 - 26);
    (hash / 64, 1 << (hash % 64))
}

fn env_enabled(name: &str) -> bool {
    std::env::var(name)
        .ok()
        .is_some_and(|raw| !raw.is_empty() && raw != "0")
}

pub fn is_cumulative() -> bool {
    CUMULATIVE_MODE.load(Relaxed)
}

pub fn init() {
    if let Some(megabytes) = std::env::var("BENCH_SAMPLE_AT_MB")
        .ok()
        .and_then(|raw| raw.parse::<usize>().ok())
    {
        THRESHOLD.store(megabytes << 20, Relaxed);
    }
    if env_enabled("BENCH_SAMPLE_CUMULATIVE") {
        if let Some(kb) = std::env::var("BENCH_SAMPLE_INTERVAL_KB")
            .ok()
            .and_then(|raw| raw.parse::<usize>().ok())
            .filter(|kb| *kb > 0)
        {
            CUMULATIVE_STRIDE.store((kb << 10).saturating_sub(1).max(1), Relaxed);
        }
        CUMULATIVE_MODE.store(true, Relaxed);
        let was_busy = BUSY.with(|busy| busy.replace(true));
        SAMPLES
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
            .take();
        BUSY.with(|busy| busy.set(was_busy));
        reset();
    }
}

pub fn reset() {
    let was_busy = BUSY.with(|busy| busy.replace(true));
    if let Some(map) = CUMULATIVE
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
        .as_mut()
    {
        map.clear();
    }
    BASE_ALLOCS.store(crate::alloc_stats::ALLOCS.load(Relaxed), Relaxed);
    BASE_BYTES.store(crate::alloc_stats::BYTES.load(Relaxed), Relaxed);
    BUSY.with(|busy| busy.set(was_busy));
}

/// Notes an allocation of `size` bytes at `ptr`, with `live` bytes now live.
pub fn allocated(ptr: *mut u8, size: usize, live: usize) {
    if CUMULATIVE_MODE.load(Relaxed) {
        let stride = CUMULATIVE_STRIDE.load(Relaxed);
        let weight = CUMULATIVE_ACCUM.with(|accum| {
            let total = accum.get().saturating_add(size);
            if total < stride {
                accum.set(total);
                0
            } else {
                let rem = total % stride;
                accum.set(rem);
                total - rem
            }
        });
        if weight == 0 || ptr.is_null() || BUSY.with(|busy| busy.replace(true)) {
            return;
        }
        let mut frames = [0usize; FRAMES];
        let mut depth = 0;
        backtrace::trace(|frame| {
            frames[depth] = frame.ip() as usize;
            depth += 1;
            depth < FRAMES
        });
        *CUMULATIVE
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
            .get_or_insert_with(HashMap::new)
            .entry(frames)
            .or_default() += weight as u64;
        BUSY.with(|busy| busy.set(false));
        return;
    }

    let due = UNTIL_SAMPLE.with(|until| {
        let left = until.get() - size as isize;
        if left > 0 {
            until.set(left);
            false
        } else {
            until.set(DEFAULT_INTERVAL as isize);
            true
        }
    });
    if !due || ptr.is_null() || BUSY.with(|busy| busy.replace(true)) {
        return;
    }
    let mut frames = [0usize; FRAMES];
    let mut depth = 0;
    backtrace::trace(|frame| {
        frames[depth] = frame.ip() as usize;
        depth += 1;
        depth < FRAMES
    });
    let (word, bit) = filter_bit(ptr as usize);
    FILTER[word].fetch_or(bit, Relaxed);
    SAMPLES
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
        .get_or_insert_with(HashMap::new)
        .insert(
            ptr as usize,
            Sample {
                bytes: size.max(DEFAULT_INTERVAL),
                class: size.next_power_of_two(),
                frames,
            },
        );
    if live > THRESHOLD.load(Relaxed) && !DUMPING.swap(true, Relaxed) {
        THRESHOLD.store(usize::MAX, Relaxed);
        dump("peak");
        DUMPING.store(false, Relaxed);
    }
    BUSY.with(|busy| busy.set(false));
}

/// Notes that the allocation at `ptr` is gone.
pub fn freed(ptr: *mut u8) {
    if CUMULATIVE_MODE.load(Relaxed) {
        return;
    }
    let (word, bit) = filter_bit(ptr as usize);
    if FILTER[word].load(Relaxed) & bit == 0 || BUSY.with(|busy| busy.replace(true)) {
        return;
    }
    if let Some(samples) = SAMPLES
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
        .as_mut()
    {
        samples.remove(&(ptr as usize));
    }
    BUSY.with(|busy| busy.set(false));
}

/// Writes the stacks of the sampled allocations to `<BENCH_SAMPLE_OUT>.<label>.folded`.
pub fn dump(label: &str) {
    let was_busy = BUSY.with(|busy| busy.replace(true));
    let cumulative = CUMULATIVE_MODE.load(Relaxed);
    let total_allocs = crate::alloc_stats::ALLOCS.load(Relaxed);
    let total_bytes = crate::alloc_stats::BYTES.load(Relaxed);
    let mut by_stack = HashMap::<([usize; FRAMES], usize), u64>::new();
    if cumulative {
        if let Some(samples) = CUMULATIVE
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
            .as_ref()
        {
            for (&frames, &bytes) in samples {
                *by_stack.entry((frames, 0)).or_default() += bytes;
            }
        }
    } else if let Some(samples) = SAMPLES
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
        .as_ref()
    {
        for sample in samples.values() {
            *by_stack.entry((sample.frames, sample.class)).or_default() += sample.bytes as u64;
        }
    }
    let mut names = HashMap::<usize, String>::new();
    for &ip in by_stack
        .keys()
        .flat_map(|(frames, _)| frames)
        .filter(|ip| **ip != 0)
    {
        names.entry(ip).or_insert_with(|| {
            // Outermost first, so inlined callees follow their callers.
            let mut found = Vec::new();
            backtrace::resolve(ip as *mut std::ffi::c_void, |symbol| {
                if let Some(name) = symbol.name() {
                    found.push(format!("{name:#}"));
                }
            });
            found.reverse();
            if found.is_empty() {
                String::from("?")
            } else {
                found.join(";")
            }
        });
    }
    let mut out = String::new();
    let total: u64 = by_stack.values().sum();
    for ((frames, class), bytes) in &by_stack {
        let line = frames
            .iter()
            .rev()
            .filter_map(|ip| names.get(ip))
            .flat_map(|names| names.split(';'))
            .filter(|name| !name.starts_with("backtrace::") && !name.contains("alloc_sample"))
            .collect::<Vec<_>>();
        out.push_str(&format!("size{class};"));
        out.push_str(&line.join(";"));
        out.push_str(&format!(" {bytes}\n"));
    }
    let path = format!(
        "{}.{label}.folded",
        std::env::var("BENCH_SAMPLE_OUT").unwrap_or_else(|_| "heap".to_string())
    );
    let _ = std::fs::write(&path, out);
    if cumulative {
        let exact_bytes = total_bytes.saturating_sub(BASE_BYTES.load(Relaxed));
        let exact_allocs = total_allocs.saturating_sub(BASE_ALLOCS.load(Relaxed));
        eprintln!(
            "[sample] {label} (cumulative): exact={:.1} MiB ({exact_allocs} allocs) sampled={:.1} MiB ({} stacks) -> {path}",
            exact_bytes as f64 / 1_048_576.0,
            total as f64 / 1_048_576.0,
            by_stack.len()
        );
    } else {
        eprintln!(
            "[sample] {label}: {} MB live in {} stacks -> {path}",
            total >> 20,
            by_stack.len()
        );
    }
    BUSY.with(|busy| busy.set(was_busy));
}
