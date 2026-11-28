//! Sampled heap profiler for `glua_ls --features alloc-sample`.
//!
//! Wraps `MiMalloc` with live/peak byte counters and 1-in-128 KiB stack
//! sampling. When `GLUALS_SAMPLE_TRIGGER_FILE` is set, a lightweight watcher
//! thread checks for that file every 100 ms, reads its contents as `<label>`,
//! removes it, and writes `<GLUALS_SAMPLE_OUT>.<label>.folded` plus live/peak
//! stats to stderr.
//!
//! Set `GLUALS_SAMPLE_CUMULATIVE=1` to attribute cumulative allocation churn
//! (ignoring frees) instead of live heap. Optional `GLUALS_SAMPLE_INTERVAL_KB`
//! adjusts the sampling stride (default 128 KiB, odd stride), and
//! `GLUALS_SAMPLE_RESET_ON_DUMP=1` (or trigger label `"reset"`) resets
//! cumulative counters between phases.

use std::alloc::{GlobalAlloc, Layout};
use std::cell::Cell;
use std::collections::HashMap;
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering::Relaxed};

use mimalloc::MiMalloc;

const DEFAULT_INTERVAL: usize = 128 << 10;
const DEFAULT_CUMULATIVE_STRIDE: usize = (128 << 10) - 1;
const FRAMES: usize = 64;
const FILTER_BITS: usize = 1 << 26;

pub static ALLOCS: AtomicU64 = AtomicU64::new(0);
pub static BYTES: AtomicU64 = AtomicU64::new(0);
pub static LIVE: AtomicUsize = AtomicUsize::new(0);
pub static PEAK: AtomicUsize = AtomicUsize::new(0);
pub static PEAK_SINCE: AtomicUsize = AtomicUsize::new(0);

thread_local! {
    static UNTIL_SAMPLE: Cell<isize> = const { Cell::new(DEFAULT_INTERVAL as isize) };
    static CUMULATIVE_ACCUM: Cell<usize> = const { Cell::new(0) };
    static BUSY: Cell<bool> = const { Cell::new(false) };
}

struct Sample {
    bytes: usize,
    frames: [usize; FRAMES],
}

static SAMPLES: Mutex<Option<HashMap<usize, Sample>>> = Mutex::new(None);
static CUMULATIVE: Mutex<Option<HashMap<[usize; FRAMES], u64>>> = Mutex::new(None);
static FILTER: [AtomicU64; FILTER_BITS / 64] = [const { AtomicU64::new(0) }; FILTER_BITS / 64];
static CUMULATIVE_MODE: AtomicBool = AtomicBool::new(false);
static RESET_ON_DUMP: AtomicBool = AtomicBool::new(false);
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

pub struct SamplingAlloc(pub MiMalloc);

unsafe impl GlobalAlloc for SamplingAlloc {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        ALLOCS.fetch_add(1, Relaxed);
        BYTES.fetch_add(layout.size() as u64, Relaxed);
        let live = LIVE.fetch_add(layout.size(), Relaxed) + layout.size();
        PEAK.fetch_max(live, Relaxed);
        PEAK_SINCE.fetch_max(live, Relaxed);
        let ptr = unsafe { self.0.alloc(layout) };
        allocated(ptr, layout.size());
        ptr
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        LIVE.fetch_sub(layout.size(), Relaxed);
        freed(ptr);
        unsafe { self.0.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        ALLOCS.fetch_add(1, Relaxed);
        BYTES.fetch_add(new_size as u64, Relaxed);
        LIVE.fetch_sub(layout.size(), Relaxed);
        let live = LIVE.fetch_add(new_size, Relaxed) + new_size;
        PEAK.fetch_max(live, Relaxed);
        PEAK_SINCE.fetch_max(live, Relaxed);
        freed(ptr);
        let ptr = unsafe { self.0.realloc(ptr, layout, new_size) };
        allocated(ptr, new_size);
        ptr
    }
}

fn allocated(ptr: *mut u8, size: usize) {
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
                frames,
            },
        );
    BUSY.with(|busy| busy.set(false));
}

fn freed(ptr: *mut u8) {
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

pub fn reset() {
    let was_busy = BUSY.with(|busy| busy.replace(true));
    if let Some(map) = CUMULATIVE
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
        .as_mut()
    {
        map.clear();
    }
    BASE_ALLOCS.store(ALLOCS.load(Relaxed), Relaxed);
    BASE_BYTES.store(BYTES.load(Relaxed), Relaxed);
    BUSY.with(|busy| busy.set(was_busy));
}

pub fn init() {
    glua_code_analysis::profile::memory::set_alloc_counters(
        glua_code_analysis::profile::memory::AllocCounters {
            live: || LIVE.load(Relaxed),
            take_peak: || PEAK_SINCE.swap(LIVE.load(Relaxed), Relaxed),
            allocated: || (ALLOCS.load(Relaxed), BYTES.load(Relaxed)),
        },
    );
    if env_enabled("GLUALS_SAMPLE_CUMULATIVE") {
        if let Some(kb) = std::env::var("GLUALS_SAMPLE_INTERVAL_KB")
            .ok()
            .and_then(|raw| raw.parse::<usize>().ok())
            .filter(|kb| *kb > 0)
        {
            CUMULATIVE_STRIDE.store((kb << 10).saturating_sub(1).max(1), Relaxed);
        }
        RESET_ON_DUMP.store(env_enabled("GLUALS_SAMPLE_RESET_ON_DUMP"), Relaxed);
        CUMULATIVE_MODE.store(true, Relaxed);
        let was_busy = BUSY.with(|busy| busy.replace(true));
        SAMPLES
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
            .take();
        BUSY.with(|busy| busy.set(was_busy));
        reset();
    }
    let Ok(trigger_path) = std::env::var("GLUALS_SAMPLE_TRIGGER_FILE") else {
        return;
    };
    let _ = std::thread::Builder::new()
        .name("alloc-sample-watcher".into())
        .spawn(move || {
            loop {
                std::thread::sleep(std::time::Duration::from_millis(100));
                let Ok(raw) = std::fs::read_to_string(&trigger_path) else {
                    continue;
                };
                let label = raw.trim().to_string();
                let _ = std::fs::remove_file(&trigger_path);
                if label == "reset" {
                    reset();
                    eprintln!("[ls-sample] reset cumulative counters");
                } else if !label.is_empty() {
                    dump(&label);
                }
            }
        });
}

pub fn dump(label: &str) {
    let was_busy = BUSY.with(|busy| busy.replace(true));
    let cumulative = CUMULATIVE_MODE.load(Relaxed);
    let reset_after = cumulative && RESET_ON_DUMP.load(Relaxed);
    let live_mb = LIVE.load(Relaxed) as f64 / 1_048_576.0;
    let peak_mb = PEAK.load(Relaxed) as f64 / 1_048_576.0;
    let total_allocs = ALLOCS.load(Relaxed);
    let total_bytes = BYTES.load(Relaxed);
    let exact_bytes = total_bytes.saturating_sub(BASE_BYTES.load(Relaxed));
    let exact_allocs = total_allocs.saturating_sub(BASE_ALLOCS.load(Relaxed));
    let mut by_stack = HashMap::<[usize; FRAMES], u64>::new();
    if cumulative {
        let mut guard = CUMULATIVE
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        if let Some(samples) = guard.as_mut() {
            for (&frames, &bytes) in samples.iter() {
                *by_stack.entry(frames).or_default() += bytes;
            }
            if reset_after {
                samples.clear();
            }
        }
    } else if let Some(samples) = SAMPLES
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
        .as_ref()
    {
        for sample in samples.values() {
            *by_stack.entry(sample.frames).or_default() += sample.bytes as u64;
        }
    }
    let mut names = HashMap::<usize, String>::new();
    for &ip in by_stack.keys().flatten().filter(|ip| **ip != 0) {
        names.entry(ip).or_insert_with(|| {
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
    for (frames, bytes) in &by_stack {
        let line = frames
            .iter()
            .rev()
            .filter_map(|ip| names.get(ip))
            .flat_map(|names| names.split(';'))
            .filter(|name| !name.starts_with("backtrace::") && !name.contains("alloc_sample"))
            .collect::<Vec<_>>();
        out.push_str(&line.join(";"));
        out.push_str(&format!(" {bytes}\n"));
    }
    let prefix = std::env::var("GLUALS_SAMPLE_OUT").unwrap_or_else(|_| "glua_ls_heap".to_string());
    let path = format!("{prefix}.{label}.folded");
    match std::fs::write(&path, &out) {
        Ok(()) => {
            if reset_after {
                BASE_ALLOCS.store(total_allocs, Relaxed);
                BASE_BYTES.store(total_bytes, Relaxed);
            }
        }
        Err(err) => {
            eprintln!("[ls-sample] failed to write {path}: {err}");
            if reset_after {
                let mut guard = CUMULATIVE
                    .lock()
                    .unwrap_or_else(|poisoned| poisoned.into_inner());
                let samples = guard.get_or_insert_with(HashMap::new);
                for (frames, &bytes) in &by_stack {
                    *samples.entry(*frames).or_default() += bytes;
                }
            }
            BUSY.with(|busy| busy.set(was_busy));
            return;
        }
    }
    if cumulative {
        eprintln!(
            "[ls-sample] {label} (cumulative): exact_alloc={:.1} MiB ({exact_allocs} allocs) sampled={:.1} MiB ({} stacks) live={live_mb:.1} MiB peak={peak_mb:.1} MiB -> {path}",
            exact_bytes as f64 / 1_048_576.0,
            total as f64 / 1_048_576.0,
            by_stack.len()
        );
    } else {
        eprintln!(
            "[ls-sample] {label}: exact_live={live_mb:.1} MiB peak_live={peak_mb:.1} MiB sampled={} MiB ({} stacks) -> {path}",
            total >> 20,
            by_stack.len()
        );
    }
    BUSY.with(|busy| busy.set(was_busy));
}
