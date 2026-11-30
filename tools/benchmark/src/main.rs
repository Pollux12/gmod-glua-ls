#[cfg(feature = "dhat-heap")]
#[global_allocator]
static GLOBAL: dhat::Alloc = dhat::Alloc;

#[cfg(not(feature = "dhat-heap"))]
use mimalloc::MiMalloc;

#[cfg(not(feature = "dhat-heap"))]
unsafe extern "C" {
    fn mi_collect(force: bool);
}

fn collect_thread_heap(force: bool) {
    #[cfg(not(feature = "dhat-heap"))]
    unsafe {
        mi_collect(force);
    }
    #[cfg(feature = "dhat-heap")]
    let _ = force;
}

/// Report allocator counters for the phase just finished (no-op without
/// `--features alloc-stats`).
macro_rules! alloc_report {
    ($label:expr, $prev:expr) => {
        #[cfg(all(feature = "alloc-stats", not(feature = "dhat-heap")))]
        {
            $prev = alloc_stats::report($label, $prev);
            let _ = &$prev;
        }
    };
}

#[cfg(all(not(feature = "dhat-heap"), not(feature = "alloc-stats")))]
#[global_allocator]
static GLOBAL: MiMalloc = MiMalloc;

/// Counting wrapper over mimalloc. dhat is unusable here — its per-allocation
/// backtrace capture costs ~150x on Windows — so `--features alloc-stats`
/// buys allocation counts, bytes and live-peak for a couple of atomics.
#[cfg(all(feature = "alloc-stats", not(feature = "dhat-heap")))]
mod alloc_stats {
    use std::alloc::{GlobalAlloc, Layout};
    use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering::Relaxed};

    pub static ALLOCS: AtomicU64 = AtomicU64::new(0);
    pub static BYTES: AtomicU64 = AtomicU64::new(0);
    pub static LIVE: AtomicUsize = AtomicUsize::new(0);
    pub static PEAK: AtomicUsize = AtomicUsize::new(0);
    /// The highest live bytes since the profile last took it.
    pub static PEAK_SINCE: AtomicUsize = AtomicUsize::new(0);

    /// Lends the profile these counters for its memory checkpoints.
    pub fn lend_to_profile() {
        glua_code_analysis::profile::memory::set_alloc_counters(
            glua_code_analysis::profile::memory::AllocCounters {
                live: || LIVE.load(Relaxed),
                take_peak: || PEAK_SINCE.swap(LIVE.load(Relaxed), Relaxed),
                allocated: || (ALLOCS.load(Relaxed), BYTES.load(Relaxed)),
            },
        );
    }

    pub struct Counting(pub super::MiMalloc);

    unsafe impl GlobalAlloc for Counting {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            ALLOCS.fetch_add(1, Relaxed);
            BYTES.fetch_add(layout.size() as u64, Relaxed);
            let live = LIVE.fetch_add(layout.size(), Relaxed) + layout.size();
            PEAK.fetch_max(live, Relaxed);
            PEAK_SINCE.fetch_max(live, Relaxed);
            let ptr = unsafe { self.0.alloc(layout) };
            #[cfg(feature = "alloc-sample")]
            crate::alloc_sample::allocated(ptr, layout.size(), live);
            ptr
        }
        unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
            LIVE.fetch_sub(layout.size(), Relaxed);
            #[cfg(feature = "alloc-sample")]
            crate::alloc_sample::freed(ptr);
            unsafe { self.0.dealloc(ptr, layout) }
        }
        unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
            ALLOCS.fetch_add(1, Relaxed);
            BYTES.fetch_add(new_size as u64, Relaxed);
            LIVE.fetch_sub(layout.size(), Relaxed);
            let live = LIVE.fetch_add(new_size, Relaxed) + new_size;
            PEAK.fetch_max(live, Relaxed);
            PEAK_SINCE.fetch_max(live, Relaxed);
            #[cfg(feature = "alloc-sample")]
            crate::alloc_sample::freed(ptr);
            let ptr = unsafe { self.0.realloc(ptr, layout, new_size) };
            #[cfg(feature = "alloc-sample")]
            crate::alloc_sample::allocated(ptr, new_size, live);
            ptr
        }
    }

    /// Snapshot counters, returning (allocs, bytes, live, peak) deltas since `prev`.
    pub fn report(label: &str, prev: (u64, u64)) -> (u64, u64) {
        let (a, b) = (ALLOCS.load(Relaxed), BYTES.load(Relaxed));
        eprintln!(
            "  [alloc] {label:<24} {:>12} allocations  {:>9.2} GiB allocated  live {:>7.1} MiB  peak {:>7.1} MiB",
            a - prev.0,
            (b - prev.1) as f64 / (1 << 30) as f64,
            LIVE.load(Relaxed) as f64 / (1 << 20) as f64,
            PEAK.load(Relaxed) as f64 / (1 << 20) as f64,
        );
        (a, b)
    }
}

#[cfg(all(feature = "alloc-stats", not(feature = "dhat-heap")))]
#[global_allocator]
static GLOBAL: alloc_stats::Counting = alloc_stats::Counting(MiMalloc);

#[cfg(all(feature = "alloc-sample", not(feature = "dhat-heap")))]
mod alloc_sample;

use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::Instant;

use glua_code_analysis::{
    EmmyLuaAnalysis, Emmyrc, FileId, UnpickedGamemodes, WorkspaceFolder, collect_workspace_files,
    load_configs, scope_workspace_folder, update_code_style,
};
use tokio_util::sync::CancellationToken;

fn setup_logger() {
    let log_file =
        std::env::var("BENCH_LOG").unwrap_or_else(|_| "benchmark_profile.log".to_string());
    let file = std::fs::OpenOptions::new()
        .create(true)
        .write(true)
        .truncate(true)
        .open(&log_file)
        .expect("Failed to open log file");

    let log_level = std::env::var("RUST_LOG")
        .ok()
        .and_then(|s| s.parse::<log::LevelFilter>().ok())
        .unwrap_or(log::LevelFilter::Warn);

    let logger = fern::Dispatch::new()
        .format(move |out, message, record| {
            out.finish(format_args!(
                "[{}] [{}] {}",
                chrono::Local::now().format("%Y-%m-%d %H:%M:%S"),
                record.level(),
                message
            ))
        })
        .level(log_level)
        .chain(file);

    if let Err(e) = logger.apply() {
        eprintln!("Failed to apply logger: {:?}", e);
    }
    eprintln!("Profiling logs → {}", log_file);
}

struct BenchmarkResult {
    phase: String,
    duration: std::time::Duration,
}

/// Process start, so incremental edits can be located on a sampling profiler's
/// timeline. Set `BENCH_EDIT_LANDMARKS=1` to print a `t+Ns` landmark per edit
/// and window the samples to just the edit.
static PROCESS_START: std::sync::OnceLock<Instant> = std::sync::OnceLock::new();

/// Edit each sampled file (append a comment, so the token-identity no-op gate
/// does not skip the work), timing the full production keystroke cost: the
/// re-analysis of the file and of everything that read a fact it moved, then
/// re-diagnosis of every file whose diagnostics went stale. Restores the
/// original text after each edit. Returns the worst edit.
fn run_incremental_edits(
    analysis: &mut EmmyLuaAnalysis,
    sample: Vec<(FileId, usize)>,
    parallelism: usize,
) -> Option<std::time::Duration> {
    let mut total = std::time::Duration::ZERO;
    let mut worst = std::time::Duration::ZERO;
    let mut edited = 0usize;
    // `BENCH_EDIT_REPEAT=N` edits each file N times, which both fills a
    // sampling profiler's edit window and separates first-edit cache warming
    // from the steady-state cost of typing.
    let repeats: usize = std::env::var("BENCH_EDIT_REPEAT")
        .ok()
        .and_then(|value| value.parse().ok())
        .unwrap_or(1)
        .max(1);
    // `BENCH_EDIT_SLICE_MS=N` settles each edit in slices of N ms, the way
    // the language server does, instead of in one call.
    let slice_ms: Option<u64> = std::env::var("BENCH_EDIT_SLICE_MS")
        .ok()
        .and_then(|value| value.parse().ok());
    if slice_ms.is_some() {
        analysis.compilation.set_detached_tasks(true);
    }
    let sample: Vec<(FileId, usize)> = sample
        .into_iter()
        .flat_map(|entry| std::iter::repeat_n(entry, repeats))
        .collect();
    if std::env::var_os("BENCH_IDEMPOTENCY").is_some() {
        if let Some((file_id, _)) = sample.first().copied() {
            report_reindex_idempotency(analysis, file_id);
        }
        return None;
    }

    for (file_id, expansion) in sample {
        let Some(uri) = analysis.compilation.get_db().get_vfs().get_uri(&file_id) else {
            continue;
        };
        let Some(text) = analysis
            .compilation
            .get_db()
            .get_vfs()
            .get_file_content(&file_id)
            .cloned()
        else {
            continue;
        };
        let name = analysis
            .compilation
            .get_db()
            .get_vfs()
            .get_file_path(&file_id)
            .and_then(|p| p.file_name().map(|n| n.to_string_lossy().into_owned()))
            .unwrap_or_else(|| format!("{file_id:?}"));
        for (label, edited_text) in incremental_edit_variants(&text) {
            let name = format!("{name} [{label}]");
            let text = text.clone();
            if std::env::var_os("BENCH_EDIT_LANDMARKS").is_some() {
                eprintln!(
                    "  [incremental] BEGIN {name} at t+{:.3}s",
                    PROCESS_START
                        .get()
                        .map_or(0.0, |s| s.elapsed().as_secs_f64())
                );
            }
            analysis.update_file_text_only(&uri, edited_text);
            let t = Instant::now();
            let affected = match slice_ms {
                Some(ms) => reindex_in_slices(analysis, file_id, ms),
                None => analysis.reindex_files(vec![file_id]),
            };
            let reindex = t.elapsed();
            glua_code_analysis::profile::work::report(&format!("edit {name}"));
            eprintln!(
                "  [incremental] {name} affects the diagnostics of {} file(s)",
                affected.len()
            );

            let t = Instant::now();
            diagnose_files(analysis, &affected, parallelism);
            let diagnostics = t.elapsed();
            let elapsed = reindex + diagnostics;
            total += elapsed;
            worst = worst.max(elapsed);
            edited += 1;
            eprintln!(
                "  [incremental] {name} (read by {expansion} files): {:.3}s ({:.3}s reindex + {:.3}s diagnostics)",
                elapsed.as_secs_f64(),
                reindex.as_secs_f64(),
                diagnostics.as_secs_f64()
            );
            analysis.update_file_by_uri(&uri, Some(text));
        }
    }
    if edited == 0 {
        return None;
    }
    eprintln!(
        "  [incremental] {} edits, avg {:.3}s, worst {:.3}s",
        edited,
        total.as_secs_f64() / edited as f64,
        worst.as_secs_f64()
    );
    Some(worst)
}

/// Diagnoses `file_ids` on `parallelism` threads, as the language server
/// re-diagnoses the files an edit left stale.
fn diagnose_files(analysis: &EmmyLuaAnalysis, file_ids: &[FileId], parallelism: usize) {
    let shared = analysis.precompute_diagnostic_shared_data();
    let next = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|s| {
        for _ in 0..parallelism {
            let shared = shared.clone();
            let next = &next;
            s.spawn(move || {
                loop {
                    let idx = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    let Some(file_id) = file_ids.get(idx) else {
                        break;
                    };
                    analysis.diagnose_file_with_shared(
                        *file_id,
                        CancellationToken::new(),
                        shared.clone(),
                    );
                }
            });
        }
    });
}

/// Re-analyses `file_id` in slices of `ms`, running what each slice leaves to
/// run outside it as the language server does between slices. Returns every
/// live file whose diagnostics may have changed.
fn reindex_in_slices(analysis: &mut EmmyLuaAnalysis, file_id: FileId, ms: u64) -> Vec<FileId> {
    analysis.begin_reindex(vec![file_id]);
    let mut slices = 0usize;
    loop {
        slices += 1;
        let deadline = Instant::now() + std::time::Duration::from_millis(ms);
        match analysis.advance_reindex(glua_code_analysis::Slice::Until(deadline)) {
            glua_code_analysis::UpdateProgress::Settled(mut affected) => {
                eprintln!("  [incremental] settled in {slices} slice(s)");
                affected.push(file_id);
                affected.sort_unstable();
                affected.dedup();
                return affected;
            }
            _ => {
                if analysis.compilation.has_detached_tasks() {
                    analysis.compilation.run_detached_tasks();
                }
            }
        }
    }
}

/// The edits this harness applies to one sampled file, each labelled with the
/// class of change it makes.
///
/// `no-op` is a comment appended at EOF: nothing above it moves and nothing it
/// exports changes, so a correct edit path does no cross-file work at all.
/// The other two do change what the file exports, which is what makes the
/// ripple numbers a workload measurement rather than a floor. `prepend` types a
/// function at the top, as an editor does, so every position in the file moves.
///
/// `BENCH_EDIT_FIND` and `BENCH_EDIT_REPLACE` add a `find-replace` edit that
/// replaces the first occurrence, for files that contain the text.
fn incremental_edit_variants(text: &str) -> Vec<(&'static str, String)> {
    let mut variants = vec![
        ("no-op", format!("{text}\n-- bench incremental edit\n")),
        (
            "new-export",
            format!("{text}\nfunction BenchIncrementalExport() end\n"),
        ),
        (
            "prepend",
            format!("function BenchPrepended(a, b)\nlocal r = a + b\nreturn r\nend\n{text}"),
        ),
    ];
    if let Some(edited) = add_param_to_first_function(text) {
        variants.push(("param-add", edited));
    }
    variants.push(("rewrite", agent_rewrite(text)));
    if let (Ok(find), Ok(replace)) = (
        std::env::var("BENCH_EDIT_FIND"),
        std::env::var("BENCH_EDIT_REPLACE"),
    ) && text.contains(&find)
    {
        variants.push(("find-replace", text.replacen(&find, &replace, 1)));
    }
    variants
}

/// What an agent's light rewrite of a file does in the language-server
/// scenarios: three globals defined at the top, and a parameter added to each
/// of the first three `function name(...)` lines that take a fixed list.
fn agent_rewrite(text: &str) -> String {
    let mut added = 0;
    let mut body = String::with_capacity(text.len() + 64);
    for line in text.split_inclusive('\n') {
        let indent = line.len() - line.trim_start_matches([' ', '\t']).len();
        let rest = &line[indent..];
        let signature = rest
            .strip_prefix("function")
            .filter(|after| after.starts_with([' ', '\t']))
            .and_then(|after| {
                let name = after.trim_start_matches([' ', '\t']);
                let open = name.find('(')?;
                let valid = name[..open].trim_end().split(['.', ':']).all(|part| {
                    part.chars()
                        .next()
                        .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
                        && part.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                });
                let close = name[open..].find(')')? + open;
                let at = line.len() - name.len();
                valid.then_some((at + open, at + close))
            });
        match signature {
            Some((open, close))
                if added < 3 && !line[open + 1..close].trim_end().ends_with("...") =>
            {
                added += 1;
                let params = line[open + 1..close].trim();
                let params = if params.is_empty() {
                    "_scn".to_string()
                } else {
                    format!("{}, _scn", &line[open + 1..close])
                };
                body.push_str(&line[..open + 1]);
                body.push_str(&params);
                body.push_str(&line[close..]);
            }
            _ => body.push_str(line),
        }
    }
    format!(
        "function ScnA_bench(a, b) return a + b end\nfunction ScnB_bench(self, n) local r = {{}} for i = 1, n do r[i] = i end return r end\nScnV_bench = {{ name = \"scn\", count = 3 }}\n{body}"
    )
}

/// Adds a parameter to the file's first top-level `function name(...)`, which
/// changes a signature its existing callers are already evidence for.
///
/// Returns `None` when the file declares no top-level function, in which case
/// the harness simply skips this class for that file.
fn add_param_to_first_function(text: &str) -> Option<String> {
    let at = text.find("\nfunction ")? + 1;
    let open = text[at..].find('(')? + at;
    let close = text[open..].find(')')? + open;
    let existing = text[open + 1..close].trim();
    let params = if existing.is_empty() {
        "benchAddedParam".to_string()
    } else {
        format!("{existing}, benchAddedParam")
    };
    Some(format!("{}{params}{}", &text[..open + 1], &text[close..]))
}

/// Everything a *consumer* of a file could observe from it: the members it
/// attaches and the types it has inferred.
fn contribution_entries(analysis: &EmmyLuaAnalysis, file_id: FileId) -> Vec<String> {
    let db = analysis.compilation.get_db();
    let member_index = db.get_member_index();
    let mut entries = Vec::new();
    for (owner, cache) in db.get_type_index().iter_type_caches() {
        if owner.get_file_id() == file_id {
            entries.push(format!("type {owner:?} = {:?}", cache.as_type()));
        }
    }
    for member in member_index.get_file_members(file_id) {
        entries.push(format!(
            "member {:?} owner={:?}",
            member.get_key(),
            member_index.get_member_owner(&member.get_id())
        ));
    }
    entries.sort();
    entries
}

/// `BENCH_IDEMPOTENCY=1` re-indexes the target with its text untouched and
/// reports what the workspace disagrees with itself about afterwards.
///
/// Re-analysing a file whose text and inputs are unchanged ought to reproduce
/// exactly what was already there. Where it does not, every "has this actually
/// changed?" optimisation downstream is dead on arrival, because every file
/// reports itself as changed.
fn report_reindex_idempotency(analysis: &mut EmmyLuaAnalysis, file_id: FileId) {
    let expansion = std::iter::once(file_id)
        .chain(
            analysis
                .dependent_files()
                .remove(&file_id)
                .unwrap_or_default(),
        )
        .collect::<Vec<_>>();
    let before = expansion
        .iter()
        .map(|id| (*id, contribution_entries(analysis, *id)))
        .collect::<Vec<_>>();

    analysis.reindex_files(vec![file_id]);

    let mut changed = 0usize;
    let mut shown = 0usize;
    for (id, was) in &before {
        let now = contribution_entries(analysis, *id);
        if &now == was {
            continue;
        }
        changed += 1;
        let show_limit: usize = std::env::var("BENCH_IDEMPOTENCY_SHOW")
            .ok()
            .and_then(|value| value.parse().ok())
            .unwrap_or(2);
        if shown >= show_limit {
            continue;
        }
        shown += 1;
        let name = analysis
            .compilation
            .get_db()
            .get_vfs()
            .get_file_path(id)
            .map(|path| path.display().to_string())
            .unwrap_or_else(|| format!("{id:?}"));
        eprintln!("  [idempotency] {name}");
        let count = |lines: &[String]| {
            let mut counts = std::collections::BTreeMap::<String, usize>::new();
            for line in lines {
                *counts.entry(line.clone()).or_default() += 1;
            }
            counts
        };
        let (was_counts, now_counts) = (count(was), count(&now));
        let mut shown_lines = 0;
        for (line, was_n) in &was_counts {
            let now_n = now_counts.get(line).copied().unwrap_or(0);
            if *was_n != now_n && shown_lines < 6 {
                shown_lines += 1;
                eprintln!("      {was_n} -> {now_n}: {line}");
            }
        }
        for (line, now_n) in &now_counts {
            if !was_counts.contains_key(line) && shown_lines < 6 {
                shown_lines += 1;
                eprintln!("      0 -> {now_n}: {line}");
            }
        }
    }
    eprintln!(
        "  [idempotency] no-op reindex of {} files changed {} of them",
        expansion.len(),
        changed
    );
}

fn discover_config_files(root: &Path) -> Vec<PathBuf> {
    let gluarc = root.join(".gluarc.json");
    if gluarc.exists() {
        return vec![gluarc];
    }
    [
        root.join(".luarc.json"),
        root.join(".emmyrc.json"),
        root.join(".emmyrc.lua"),
    ]
    .into_iter()
    .filter(|path| path.exists())
    .collect()
}

/// Sets each `KEY=VALUE` line of a `bench.env` file next to the executable
/// that the environment does not already set, so a launcher that cannot pass
/// environment variables (the elevated samply bridge) can still configure a run.
fn load_env_file_beside_exe() {
    let Some(text) = std::env::current_exe()
        .ok()
        .and_then(|exe| std::fs::read_to_string(exe.with_file_name("bench.env")).ok())
    else {
        return;
    };
    for (key, value) in text.lines().filter_map(|line| line.trim().split_once('=')) {
        let key = key.trim();
        if !key.is_empty() && std::env::var_os(key).is_none() {
            // SAFETY: runs first thing in `main`, before any other thread exists.
            unsafe { std::env::set_var(key, value.trim()) };
        }
    }
}

/// Analysis recurses over deeply nested syntax and runs on every runtime
/// thread, so each one, like the thread driving the runtime, gets
/// [`glua_code_analysis::ANALYSIS_STACK_SIZE`], as in the server.
fn main() {
    #[cfg(not(feature = "dhat-heap"))]
    glua_code_analysis::set_analysis_heap_collector(|| collect_thread_heap(true));
    load_env_file_beside_exe();
    std::thread::Builder::new()
        .stack_size(glua_code_analysis::ANALYSIS_STACK_SIZE)
        .spawn(|| {
            tokio::runtime::Builder::new_multi_thread()
                .enable_all()
                .thread_stack_size(glua_code_analysis::ANALYSIS_STACK_SIZE)
                .build()
                .expect("tokio runtime should build")
                .block_on(run());
        })
        .expect("benchmark worker thread should spawn")
        .join()
        .expect("benchmark worker thread should not panic");
}

async fn run() {
    let _ = PROCESS_START.set(Instant::now());
    #[allow(unused_mut, unused_assignments, unused_variables)]
    let mut alloc_mark = (0u64, 0u64);
    #[cfg(all(feature = "alloc-stats", not(feature = "dhat-heap")))]
    alloc_stats::lend_to_profile();
    #[cfg(all(feature = "alloc-sample", not(feature = "dhat-heap")))]
    alloc_sample::init();
    setup_logger();

    let large_codebase = std::env::var("BENCH_CODEBASE").unwrap_or_else(|_| {
        eprintln!("ERROR: BENCH_CODEBASE env var is required");
        std::process::exit(1);
    });
    let annotations = std::env::var("BENCH_ANNOTATIONS").unwrap_or_else(|_| {
        eprintln!("ERROR: BENCH_ANNOTATIONS env var is required");
        std::process::exit(1);
    });

    let large_path = PathBuf::from(&large_codebase);
    let annotations_path = PathBuf::from(&annotations);

    if !large_path.exists() {
        eprintln!(
            "ERROR: Large codebase path does not exist: {}",
            large_codebase
        );
        std::process::exit(1);
    }
    if !annotations_path.exists() {
        eprintln!("ERROR: Annotations path does not exist: {}", annotations);
        std::process::exit(1);
    }

    eprintln!("=== GLuaLS Benchmark ===");
    eprintln!("Codebase: {}", large_codebase);
    eprintln!("Annotations: {}", annotations);
    eprintln!();

    let mut results = Vec::new();

    // `BENCH_THREADS` sizes both the analyzer's pool and the diagnostics
    // threads, so `BENCH_THREADS=1` measures the whole run on one core.
    let parallelism = match std::env::var("BENCH_THREADS") {
        Ok(val) => match val.parse::<usize>() {
            Ok(n) if n > 0 => n,
            Ok(_) => {
                eprintln!(
                    "ERROR: BENCH_THREADS must be a positive integer, got: {}",
                    val
                );
                std::process::exit(1);
            }
            Err(_) => {
                eprintln!("ERROR: BENCH_THREADS is not a valid integer: {}", val);
                std::process::exit(1);
            }
        },
        Err(_) => std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1)
            .min(16),
    };
    glua_code_analysis::set_analysis_threads(parallelism);
    eprintln!("Threads: {parallelism}");

    // Phase 1: Config loading
    let t = Instant::now();
    let config_files = discover_config_files(&large_path);
    let mut emmyrc = if config_files.is_empty() {
        Emmyrc::default()
    } else {
        load_configs(config_files, None)
    };

    // Ensure GMod is enabled and annotations are loaded
    emmyrc.gmod.enabled = true;
    emmyrc.pre_process_emmyrc(&large_path);
    results.push(BenchmarkResult {
        phase: "config loading".into(),
        duration: t.elapsed(),
    });

    // Phase 2: Create analysis + add workspaces
    let t = Instant::now();
    let mut analysis = EmmyLuaAnalysis::new();
    // `BENCH_SCHEDULE=reversed`, `=deferred` or `=<seed>` changes the order
    // files run in.
    match std::env::var("BENCH_SCHEDULE").as_deref() {
        Ok("reversed") => analysis
            .compilation
            .set_schedule(glua_code_analysis::Schedule::Reversed),
        Ok("deferred") => analysis
            .compilation
            .set_schedule(glua_code_analysis::Schedule::Deferred),
        Ok(seed) => match seed.parse::<u64>() {
            Ok(seed) => analysis
                .compilation
                .set_schedule(glua_code_analysis::Schedule::Shuffled(seed)),
            Err(_) => {
                eprintln!(
                    "ERROR: BENCH_SCHEDULE must be `reversed`, `deferred` or a seed, got: {seed}"
                );
                std::process::exit(1);
            }
        },
        Err(_) => {}
    }
    analysis.update_config(Arc::new(emmyrc.clone()));
    analysis.init_std_lib();

    // Add annotations as library workspace
    analysis.add_library_workspace(annotations_path.clone());

    // The server resolves the gamemode base and loads it as a library, so a
    // benchmark without those roots re-indexes a much smaller dependency
    // expansion than a keystroke really pays for. `BENCH_LIBS` lists the extra
    // library roots (e.g. the `sandbox` and `base` gamemodes) so the harness
    // measures the workspace the editor actually has open.
    let extra_libraries = std::env::var("BENCH_LIBS")
        .ok()
        .into_iter()
        .flat_map(|libs| {
            libs.split(',')
                .map(str::trim)
                .filter(|lib| !lib.is_empty())
                .map(PathBuf::from)
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    for library in &extra_libraries {
        if !library.exists() {
            eprintln!(
                "ERROR: BENCH_LIBS path does not exist: {}",
                library.display()
            );
            std::process::exit(1);
        }
        eprintln!("Library: {}", library.display());
        analysis.add_library_workspace(library.clone());
    }

    // Add main workspace
    let main_folders = scope_workspace_folder(
        &WorkspaceFolder::new(large_path.clone(), false),
        &emmyrc.gmod,
        UnpickedGamemodes::AllCustom,
        &[],
        &[],
    );
    for folder in &main_folders {
        analysis.add_main_workspace(folder.root.clone());
    }
    results.push(BenchmarkResult {
        phase: "workspace setup".into(),
        duration: t.elapsed(),
    });

    // Phase 3: Collect files
    let t = Instant::now();
    let mut workspace_folders = vec![WorkspaceFolder::new(annotations_path.clone(), true)];
    workspace_folders.extend(
        extra_libraries
            .iter()
            .map(|library| WorkspaceFolder::new(library.clone(), true)),
    );
    workspace_folders.extend(main_folders);

    // Add library paths from config
    for lib in &emmyrc.workspace.library {
        let path = PathBuf::from(lib.get_path().clone());
        if path != annotations_path {
            analysis.add_library_workspace(path.clone());
            workspace_folders.push(WorkspaceFolder::new(path, true));
        }
    }

    let file_infos = collect_workspace_files(&workspace_folders, &analysis.emmyrc, None, None);
    let file_count = file_infos.len();
    let files: Vec<_> = file_infos
        .into_iter()
        .filter_map(|file| {
            if file.path.ends_with(".editorconfig") {
                let file_path = PathBuf::from(&file.path);
                let parent_dir = file_path
                    .parent()
                    .unwrap()
                    .to_path_buf()
                    .to_string_lossy()
                    .to_string()
                    .replace("\\", "/");
                let file_normalized = file_path.to_string_lossy().to_string().replace("\\", "/");
                update_code_style(&parent_dir, &file_normalized);
                None
            } else {
                Some(file.into_tuple())
            }
        })
        .collect();
    results.push(BenchmarkResult {
        phase: format!("file collection ({} files)", file_count),
        duration: t.elapsed(),
    });

    // Phase 4: Indexing (update_files_by_path runs parsing + full analysis pipeline)
    let t = Instant::now();
    #[cfg(feature = "dhat-heap")]
    let dhat_profiler = dhat::Profiler::builder()
        .file_name("dhat-index.json")
        .trim_backtraces(Some(24))
        .build();
    analysis.update_files_by_path(files);
    #[cfg(feature = "dhat-heap")]
    drop(dhat_profiler);
    let indexing_duration = t.elapsed();
    glua_code_analysis::profile::work::report("index");
    glua_code_analysis::profile::memory::checkpoint("after indexing");
    glua_code_analysis::release_analysis_caches_with(|| collect_thread_heap(true));
    glua_code_analysis::profile::memory::checkpoint("after collecting");
    #[cfg(all(feature = "alloc-sample", not(feature = "dhat-heap")))]
    {
        alloc_sample::dump("indexed");
        if alloc_sample::is_cumulative() {
            alloc_sample::reset();
        }
    }
    alloc_report!("indexing", alloc_mark);
    // `BENCH_MEM_PARTS=1` (with `--features alloc-stats`) drops the indexed analysis
    // part by part and prints the live bytes each part held, then exits.
    #[cfg(all(feature = "alloc-stats", not(feature = "dhat-heap")))]
    if std::env::var_os("BENCH_MEM_PARTS").is_some() {
        use std::sync::atomic::Ordering::Relaxed;
        let mib = |bytes: isize| bytes as f64 / (1 << 20) as f64;
        let mut live = alloc_stats::LIVE.load(Relaxed) as isize;
        eprintln!("[mem part] live before {:.1} MiB", mib(live));
        analysis.compilation.drop_by_part(|part| {
            let now = alloc_stats::LIVE.load(Relaxed) as isize;
            eprintln!("[mem part] {part:<32} {:>9.1} MiB", mib(live - now));
            live = now;
        });
        drop(analysis);
        eprintln!(
            "[mem part] live after everything {:.1} MiB",
            mib(alloc_stats::LIVE.load(Relaxed) as isize)
        );
        #[cfg(all(feature = "alloc-sample", not(feature = "dhat-heap")))]
        alloc_sample::dump("after_drop");
        std::process::exit(0);
    }
    results.push(BenchmarkResult {
        phase: "indexing (total)".into(),
        duration: indexing_duration,
    });

    // Phase 5: Diagnostics (parallel, matching real LS behavior)
    let t = Instant::now();
    let main_file_ids = analysis.get_main_workspace_file_ids_for_diagnostics();
    let diag_file_count = main_file_ids.len();

    // Precompute shared diagnostic data once (avoids per-file workspace-wide scans)
    let precompute_t = Instant::now();
    let shared_data = analysis.precompute_diagnostic_shared_data();
    eprintln!(
        "  [diag] precompute_shared_data: {:.3}s",
        precompute_t.elapsed().as_secs_f64()
    );

    eprintln!(
        "Diagnostics: {} files, {} threads",
        diag_file_count, parallelism
    );

    let total_diagnostics = std::sync::atomic::AtomicUsize::new(0);
    let error_count = std::sync::atomic::AtomicUsize::new(0);
    let warning_count = std::sync::atomic::AtomicUsize::new(0);
    let info_count = std::sync::atomic::AtomicUsize::new(0);
    let hint_count = std::sync::atomic::AtomicUsize::new(0);
    let next_file = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|s| {
        for _ in 0..parallelism {
            let analysis = &analysis;
            let counter = &total_diagnostics;
            let errors = &error_count;
            let warnings = &warning_count;
            let infos = &info_count;
            let hints = &hint_count;
            let next = &next_file;
            let file_ids = &main_file_ids;
            let shared = shared_data.clone();
            s.spawn(move || {
                loop {
                    let idx = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if idx >= file_ids.len() {
                        break;
                    }
                    let cancel_token = CancellationToken::new();
                    if let Some(diagnostics) = analysis.diagnose_file_with_shared(
                        file_ids[idx],
                        cancel_token,
                        shared.clone(),
                    ) {
                        counter.fetch_add(diagnostics.len(), std::sync::atomic::Ordering::Relaxed);
                        for d in &diagnostics {
                            match d.severity {
                                Some(lsp_types::DiagnosticSeverity::ERROR) => {
                                    errors.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                                }
                                Some(lsp_types::DiagnosticSeverity::WARNING) => {
                                    warnings.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                                }
                                Some(lsp_types::DiagnosticSeverity::INFORMATION) => {
                                    infos.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                                }
                                Some(lsp_types::DiagnosticSeverity::HINT) => {
                                    hints.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                                }
                                _ => {}
                            }
                        }
                    }
                }
                glua_code_analysis::release_thread_caches();
                collect_thread_heap(true);
            });
        }
    });
    let total_diagnostics = total_diagnostics.load(std::sync::atomic::Ordering::Relaxed);
    let errors = error_count.load(std::sync::atomic::Ordering::Relaxed);
    let warnings = warning_count.load(std::sync::atomic::Ordering::Relaxed);
    let infos = info_count.load(std::sync::atomic::Ordering::Relaxed);
    let hints = hint_count.load(std::sync::atomic::Ordering::Relaxed);
    let diagnostics_duration = t.elapsed();
    glua_code_analysis::profile::work::report("diagnostics");
    glua_code_analysis::release_analysis_caches_with(|| collect_thread_heap(true));
    glua_code_analysis::profile::memory::checkpoint("after diagnostics");
    if glua_code_analysis::profile::profiling() {
        eprintln!("[mem] {}", analysis.compilation.memory_census());
    }
    alloc_report!("diagnostics", alloc_mark);
    #[cfg(all(feature = "alloc-sample", not(feature = "dhat-heap")))]
    if alloc_sample::is_cumulative() {
        alloc_sample::dump("diagnostics");
        alloc_sample::reset();
    }
    {
        let db = analysis.compilation.get_db_mut();
        let evicted = db.get_vfs_mut().evict_cold_trees(|_| false);
        db.release_fingerprint_cache();
        if !evicted.is_empty() {
            drop(evicted);
            glua_code_analysis::release_analysis_caches_with(|| collect_thread_heap(true));
        }
        glua_code_analysis::profile::memory::checkpoint("after evicting cold vfs");
    }
    results.push(BenchmarkResult {
        phase: format!(
            "diagnostics ({} files, {} issues)",
            diag_file_count, total_diagnostics
        ),
        duration: diagnostics_duration,
    });

    eprintln!();
    eprintln!(
        "Diagnostic breakdown: {} errors, {} warnings, {} info, {} hints",
        errors, warnings, infos, hints
    );

    // Phase 6: Incremental edit latency on the diagnosed workspace, as the
    // language server holds it — the full cost a keystroke pays once it
    // lands: re-analysis of the edited file and everything that read a fact
    // it moved, then re-diagnosis of every file whose diagnostics went stale.
    // Worst-case biased: files are ranked by how many other files read their
    // facts and the top hubs are edited.
    let mut incremental_worst: Option<std::time::Duration> = None;
    if std::env::var("BENCH_INCREMENTAL").is_ok() {
        let main_ids = analysis
            .compilation
            .get_db()
            .get_module_index()
            .get_main_workspace_file_ids();
        // `BENCH_EDIT_TARGETS=a.lua,b.lua` edits exactly those files and skips
        // the ranking pass, which costs ~27s and swamps a CPU profile.
        let explicit_targets = std::env::var("BENCH_EDIT_TARGETS").ok();
        let dependents = analysis.dependent_files();
        if let Some(targets) = &explicit_targets {
            // A target is either a bare file name or a path suffix, so that a
            // common name like `shared.lua` can be pinned to one entity.
            let wanted: Vec<String> = targets
                .split(',')
                .map(|target| target.trim().replace('\\', "/").to_lowercase())
                .collect();
            let sample: Vec<(FileId, usize)> = main_ids
                .iter()
                .filter(|id| {
                    analysis
                        .compilation
                        .get_db()
                        .get_vfs()
                        .get_file_path(id)
                        .map(|path| path.to_string_lossy().replace('\\', "/").to_lowercase())
                        .is_some_and(|path| {
                            wanted.iter().any(|wanted| path.ends_with(wanted.as_str()))
                        })
                })
                .map(|id| (*id, dependents.get(id).map_or(0, Vec::len)))
                .collect();
            #[cfg(feature = "dhat-heap")]
            let dhat_edit = dhat::Profiler::builder()
                .file_name("dhat-edit.json")
                .trim_backtraces(Some(24))
                .build();
            #[cfg(all(feature = "alloc-sample", not(feature = "dhat-heap")))]
            if alloc_sample::is_cumulative() {
                alloc_sample::reset();
            }
            incremental_worst = run_incremental_edits(&mut analysis, sample, parallelism);
            #[cfg(all(feature = "alloc-sample", not(feature = "dhat-heap")))]
            if alloc_sample::is_cumulative() {
                alloc_sample::dump("incremental");
            }
            alloc_report!("incremental edits", alloc_mark);
            #[cfg(feature = "dhat-heap")]
            drop(dhat_edit);
        } else {
            let t_rank = Instant::now();
            let mut ranked: Vec<(FileId, usize)> = main_ids
                .iter()
                .map(|id| (*id, dependents.get(id).map_or(0, Vec::len)))
                .collect();
            ranked.sort_by_key(|(_, n)| std::cmp::Reverse(*n));
            {
                // What an edit costs depends almost entirely on how many files
                // it drags in, so the shape of that distribution matters more
                // than the worst case the sample below reports.
                let sizes: Vec<usize> = ranked.iter().map(|(_, n)| *n).collect();
                let total = sizes.len();
                let pct = |p: usize| sizes[(total.saturating_sub(1)) * (100 - p) / 100];
                let buckets = [1usize, 5, 20, 100, 500, usize::MAX];
                let mut counts = vec![0usize; buckets.len()];
                for n in &sizes {
                    for (idx, limit) in buckets.iter().enumerate() {
                        if n <= limit {
                            counts[idx] += 1;
                            break;
                        }
                    }
                }
                eprintln!(
                    "  [incremental] dependent-file distribution over {total} files: median {} p75 {} p90 {} p99 {} max {}",
                    pct(50),
                    pct(75),
                    pct(90),
                    pct(99),
                    sizes.first().copied().unwrap_or(0)
                );
                eprintln!(
                    "  [incremental] <=1: {} | <=5: {} | <=20: {} | <=100: {} | <=500: {} | >500: {}",
                    counts[0], counts[1], counts[2], counts[3], counts[4], counts[5]
                );
            }
            eprintln!(
                "  [incremental] ranked {} files by reindex expansion in {:.3}s",
                ranked.len(),
                t_rank.elapsed().as_secs_f64()
            );

            // Top-3 hubs (worst ripple), the median file, and the largest file
            // by bytes (worst parse).
            let mut sample: Vec<(FileId, usize)> = ranked.iter().take(3).copied().collect();
            for extra in [
                ranked.get(ranked.len() / 2).copied(),
                main_ids
                    .iter()
                    .max_by_key(|id| {
                        analysis
                            .compilation
                            .get_db()
                            .get_vfs()
                            .get_file_content(id)
                            .map_or(0, |text| text.len())
                    })
                    .and_then(|id| ranked.iter().find(|(f, _)| f == id).copied()),
            ]
            .into_iter()
            .flatten()
            {
                if !sample.iter().any(|(id, _)| *id == extra.0) {
                    sample.push(extra);
                }
            }

            #[cfg(all(feature = "alloc-sample", not(feature = "dhat-heap")))]
            if alloc_sample::is_cumulative() {
                alloc_sample::reset();
            }
            incremental_worst = run_incremental_edits(&mut analysis, sample, parallelism);
            #[cfg(all(feature = "alloc-sample", not(feature = "dhat-heap")))]
            if alloc_sample::is_cumulative() {
                alloc_sample::dump("incremental");
            }
        }
    }

    // Output results
    eprintln!();
    eprintln!("========================================");
    eprintln!("BENCHMARK RESULTS");
    eprintln!("========================================");
    eprintln!("{:<45} {:>12}", "Phase", "Duration");
    eprintln!("{}", "-".repeat(60));

    let warning_threshold = std::time::Duration::from_secs(2);
    let error_threshold = std::time::Duration::from_secs(10);
    let mut total = std::time::Duration::ZERO;
    for result in &results {
        total += result.duration;
        let status = if result.duration >= error_threshold {
            "❌"
        } else if result.duration >= warning_threshold {
            "⚠️"
        } else {
            "✅"
        };
        eprintln!(
            "{:<45} {:>10.3}s  {}",
            result.phase,
            result.duration.as_secs_f64(),
            status
        );
    }
    eprintln!("{}", "-".repeat(60));

    let index_diag_total = indexing_duration + diagnostics_duration;
    let target_status = if index_diag_total <= error_threshold {
        "✅ TARGET MET"
    } else {
        "❌ TARGET NOT MET"
    };
    eprintln!(
        "{:<45} {:>10.3}s",
        "TOTAL (all phases)",
        total.as_secs_f64(),
    );
    eprintln!(
        "{:<45} {:>10.3}s  {}",
        "INDEX + DIAGNOSTICS",
        index_diag_total.as_secs_f64(),
        target_status
    );
    eprintln!("Target: ≤10s");

    // A single-file edit is the interactive hot path: the user is typing, and
    // every keystroke that lands pays reindex + diagnostics. Budget it
    // separately from the cold index — a workspace that indexes in 10s is
    // useless if each edit costs a second.
    if let Some(worst) = incremental_worst {
        let incremental_target = std::time::Duration::from_secs(1);
        let status = if worst <= incremental_target {
            "✅ TARGET MET"
        } else {
            "❌ TARGET NOT MET"
        };
        eprintln!(
            "{:<45} {:>10.3}s  {}",
            "INCREMENTAL EDIT (worst)",
            worst.as_secs_f64(),
            status
        );
        eprintln!("Target: ≤1s per edit (reindex ripple + edited-file diagnostics)");
    }
    glua_code_analysis::profile::memory::report_peak();
    eprintln!("========================================");
}
