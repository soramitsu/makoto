//! Paired native selection after ordinary compiler admission and interpreted
//! validation. This experiment neither produces release evidence nor changes
//! proof rules. Only the caller's checked Core reaches the release emitter.
mod abi;
pub(super) use abi::StateBench;
mod fixture;
pub(super) mod paired;
mod state;
pub(super) use state::observe;
#[cfg(test)]
mod tests;

use crate::native::WorkDir;
use makoto_core::{FnId, Program};
use makoto_interp::Value;
use serde_json::{json, Value as Json};
use std::process::{Command, Stdio};

const PAIRS: usize = 16;
const WARMUP_PAIRS: usize = 4;
const MAX_ROWS: usize = 256;
const CALL_LIMIT: u64 = 262_144;
const FLAGS: &[&str] = &[
    "-std=c11",
    "-D_POSIX_C_SOURCE=200809L",
    "-O3",
    "-fno-caret-diagnostics",
];

pub(super) struct Case {
    pub args: Vec<Value>,
    pub expected_teacher: Value,
    pub expected_target: Value,
}

// Both interpreted transitions must agree before generating this fixture.
pub(super) struct StateCase {
    pub(super) args: Vec<Value>,
    pub(super) expected: Value,
    pub(super) referents: Vec<Option<Value>>,
}

pub(super) const STATE_FLAGS: &[&str] = &["-fPIC", "-fwrapv", "-fno-strict-aliasing"];

/// Select native code generation settings for an already semantically
/// proved mutable pair. No experiment can change either function's Core.
pub(super) fn tune_state(
    p: &Program,
    teacher: FnId,
    target: FnId,
    modules: &std::collections::BTreeSet<String>,
    inputs: &std::path::Path,
    tie_inputs: Option<&std::path::Path>,
) -> Result<Json, String> {
    let cases = state::cases(p, teacher, target, inputs)?;
    let tie = tie_inputs
        .map(|path| state::cases(p, teacher, target, path))
        .transpose()?;
    let mut workloads = vec![cases.as_slice()];
    if let Some(extra) = &tie {
        workloads.push(extra.as_slice());
    }
    // Zero denotes the compiler default. Always measure the default first.
    // The pool is entirely tool-owned. Neither source text nor fixture data
    // can supply command-line arguments.
    let pool: Vec<_> = [0, 800, 1600, 2000]
        .into_iter()
        .flat_map(|unroll| [0, 2000, 6000, 10000].map(|inline| vec![unroll, inline]))
        .collect();
    let mut attempts = Vec::new();
    let mut candidates: Vec<paired::Candidate<()>> = Vec::new();
    // The minimizer proposes points using the screen cost. The fresh paired
    // confirmation, not the minimizer's provisional best, selects the flags.
    makoto_learn::minimize::minimize_pool(&pool, 6, None, |index| {
        let settings = [pool[index][0], pool[index][1]];
        let bench = if let Some(reference) = candidates.first() {
            reference.bench.retune(settings)?
        } else {
            debug_assert_eq!(settings, [0, 0]);
            let mut first = StateBench::compile(p, teacher, target, modules, &workloads, false)?;
            first.setup(None)?;
            first
        };
        let (representative, native) = paired::screen(&mut candidates, &attempts, bench, ())?;
        let cost = native["p05_ns"].as_f64().ok_or("invalid native screen")?;
        // Keep the v1 per-process fields together from a single screen run.
        let mut trial = native["runs"][native["median_run"].as_u64().unwrap() as usize].clone();
        trial["settings"] = json!(settings);
        trial["representative"] = json!(representative);
        trial["native"] = native;
        attempts.push(trial);
        Ok(((cost * 1_000_000.).round() as u128).max(1))
    })?;
    let finalists = paired::finalists(&candidates, &attempts);
    let (selected, rule) = paired::select(
        &candidates,
        &finalists,
        &mut attempts,
        tie.as_ref().map_or(0, Vec::len),
        |_| {},
    )?;
    Ok(json!({
        "schema":"makoto.learn.latency.v1", "selection":"native", "optimize":"latency",
        "item":p.func(teacher).name.to_string(), "as":p.func(target).name.to_string(),
        "search":"minimize_pool", "axes":["unroll-threshold","inline-threshold"],
        "pool_size":pool.len(), "rows":cases.len(), "objective":paired::OBJECTIVE,
        "selection_rule":rule, "selected_attempt":selected, "attempts":attempts,
    }))
}

/// Only call this on a program that has passed complete proof replay.
pub(super) fn measure(
    p: &Program,
    teacher: FnId,
    target: FnId,
    cases: &[Case],
    per_input: bool,
) -> Result<Json, String> {
    if !cfg!(any(target_os = "macos", target_os = "linux")) {
        return Err("native selection requires macOS or Linux with Clang".into());
    }
    if !(1..=MAX_ROWS).contains(&cases.len()) {
        return Err(format!("expected 1..={MAX_ROWS} native benchmark cases"));
    }
    if ![teacher, target]
        .iter()
        .all(|&id| super::fit::learnable_closure(p, id))
    {
        return Err("native selection requires total functions with supported effects".into());
    }
    // An empty export list emits the validated implementation with its
    // internal mk_fn identifiers and no main, even for a binary package.
    let mut source =
        makoto_cgen::emit_library(p, makoto_cgen::Mode::Release, &Default::default(), false)
            .map_err(|d| d.render(&makoto_base::SourceMap::new()))?;
    source.push_str(&fixture::generate(p, teacher, target, cases)?);
    if per_input {
        source.push_str("\n#define LEARN_PER_INPUT\n");
    }
    source.push_str(include_str!("benchmark/runner.c"));
    if per_input {
        search_report(&run_source(&source, &[])?, cases.len())
    } else {
        run_benchmark(source, cases.len())
    }
}

// One calibrated series per request. The mean of the row medians gives
// every request equal weight, irrespective of its repetition count.
fn search_report(bytes: &[u8], rows: usize) -> Result<Json, String> {
    const INVALID: &str = "invalid per-input native benchmark result";
    let text = std::str::from_utf8(bytes).map_err(|_| INVALID)?;
    let mut times = Vec::new();
    let mut teacher = 0.0;
    let mut candidate = 0.0;
    let mut clang = Json::Null;
    for batch in text.strip_suffix("\n\n").ok_or(INVALID)?.split("\n\n") {
        let timing = report(batch.as_bytes(), 1)?;
        if !clang.is_null() && clang != timing["clang"] {
            return Err(INVALID.into());
        }
        clang = timing["clang"].clone();
        teacher += timing["teacher_ns"].as_f64().ok_or(INVALID)?;
        candidate += timing["candidate_ns"].as_f64().ok_or(INVALID)?;
        times.push(json!({
            "teacher_ns": timing["teacher_ns"], "candidate_ns": timing["candidate_ns"],
            "repeats": timing["repeats"], "speedup": timing["speedup"]
        }));
    }
    if times.len() != rows || !(1..=MAX_ROWS).contains(&rows) {
        return Err(INVALID.into());
    }
    Ok(json!({
        "teacher_ns": teacher / rows as f64, "candidate_ns": candidate / rows as f64,
        "speedup": teacher / candidate, "rows": rows, "per_input": times,
        "measurement": "mean-of-input-medians", "pairs": PAIRS, "warmup_pairs": WARMUP_PAIRS,
        "order": "alternating-teacher-first", "clock": "monotonic", "clang": clang,
        "flags": FLAGS, "arch": std::env::consts::ARCH, "os": std::env::consts::OS
    }))
}

fn run_benchmark(source: String, rows: usize) -> Result<Json, String> {
    run_with_flags(&source, rows, &[])
}

/// Both answers and every mutable referent are checked against the
/// corresponding interpreter transition. Only a proved pair reaches this path.
pub(super) fn refinement_source(
    p: &Program,
    teacher: FnId,
    target: FnId,
    modules: &std::collections::BTreeSet<String>,
    inputs: &[u8],
) -> Result<(String, usize), String> {
    if !cfg!(any(target_os = "macos", target_os = "linux")) {
        return Err("native selection requires macOS or Linux with Clang".into());
    }
    super::shape::Shape::matching_signature(p, teacher, target)?;
    let left = state::observe_inputs(p, teacher, inputs)?;
    let right = state::observe_inputs(p, target, inputs)?;
    let mut source = makoto_cgen::emit_library(p, makoto_cgen::Mode::Release, modules, false)
        .map_err(|d| d.render(&makoto_base::SourceMap::new()))?;
    source.push_str(&fixture::generate_pair(p, teacher, target, &left, &right)?);
    source.push_str(include_str!("benchmark/runner.c"));
    Ok((source, left.len()))
}

pub(super) fn run_with_flags(source: &str, rows: usize, extra: &[String]) -> Result<Json, String> {
    let bytes = run_source(source, extra)?;
    let mut timing = report(&bytes, rows)?;
    if !extra.is_empty() {
        timing["flags"] = json!(FLAGS
            .iter()
            .copied()
            .chain(extra.iter().map(String::as_str))
            .collect::<Vec<_>>());
    }
    Ok(timing)
}

pub(super) fn run_source(source: &str, extra: &[String]) -> Result<Vec<u8>, String> {
    let dir = benchmark_dir()?;
    let work = dir.path();
    std::fs::write(work.join("bench.c"), source)
        .map_err(|e| format!("cannot write native benchmark: {e}"))?;
    run_command(
        work,
        Command::new("clang")
            .args(FLAGS)
            .args(extra)
            .args(["bench.c", "-o", "bench"]),
        "clang",
    )?;
    run_command(
        work,
        &mut Command::new(work.join("bench")),
        "native benchmark",
    )
}

fn benchmark_dir() -> Result<WorkDir, String> {
    let dir = std::path::absolute(std::env::temp_dir())
        .and_then(|tmp| WorkDir::create(&tmp))
        .map_err(|e| format!("cannot stage native benchmark: {e}"))?;
    let work = dir.path();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(work, std::fs::Permissions::from_mode(0o700))
            .map_err(|e| e.to_string())?;
    }
    Ok(dir)
}

fn run_command(work: &std::path::Path, cmd: &mut Command, what: &str) -> Result<Vec<u8>, String> {
    let output = cmd
        .current_dir(work)
        .stdin(Stdio::null())
        .output()
        .map_err(|e| format!("cannot run {what}: {e}"))?;
    if !output.status.success() {
        return Err(format!(
            "{what} failed ({}): {}",
            output.status,
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    Ok(output.stdout)
}

fn median(mut times: [f64; PAIRS]) -> f64 {
    times.sort_by(f64::total_cmp);
    (times[PAIRS / 2 - 1] + times[PAIRS / 2]) / 2.
}

fn report(bytes: &[u8], rows: usize) -> Result<Json, String> {
    const INVALID: &str = "invalid native benchmark result";
    let mut parts = std::str::from_utf8(bytes)
        .map_err(|_| INVALID)?
        .split_ascii_whitespace();
    let mut number = || {
        parts
            .next()
            .and_then(|s| s.parse::<u64>().ok())
            .ok_or(INVALID)
    };
    let repeats = number()?;
    if !(1..=MAX_ROWS).contains(&rows)
        || !repeats.is_power_of_two()
        || repeats > CALL_LIMIT / rows as u64
    {
        return Err(INVALID.into());
    }
    let calls = rows as u64 * repeats;
    let clang = format!("{}.{}.{}", number()?, number()?, number()?);
    let mut pairs = [[0u64; 2]; PAIRS];
    for pair in &mut pairs {
        *pair = [number()?, number()?];
        if pair.contains(&0) {
            return Err("native timer did not advance".into());
        }
    }
    if parts.next().is_some() {
        return Err(INVALID.into());
    }
    Ok(json!({
        "teacher_ns": median(pairs.map(|[a, _]| a as f64)) / calls as f64,
        "candidate_ns": median(pairs.map(|[_, b]| b as f64)) / calls as f64,
        "speedup": median(pairs.map(|[a, b]| a as f64 / b as f64)),
        "pairs": PAIRS, "warmup_pairs": WARMUP_PAIRS, "paired_batch_ns": pairs,
        "rows": rows, "repeats": repeats, "calls_per_batch": calls,
        "measurement": "batch-throughput", "order": "alternating-teacher-first",
        "clock": "monotonic", "clang": clang, "flags": FLAGS,
        "arch": std::env::consts::ARCH, "os": std::env::consts::OS,
    }))
}
