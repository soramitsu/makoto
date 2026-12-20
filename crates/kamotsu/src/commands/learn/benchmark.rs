//! Paired native selection after ordinary compiler admission and interpreted
//! validation. This experiment neither produces release evidence nor changes
//! proof rules. Only the caller's checked Core reaches the release emitter.
mod fixture;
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

/// Only call this on a program that has passed complete proof replay.
pub(super) fn measure(
    p: &Program,
    teacher: FnId,
    target: FnId,
    cases: &[Case],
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
    source.push_str(include_str!("benchmark/runner.c"));
    run_benchmark(source, cases.len())
}

fn run_benchmark(source: String, rows: usize) -> Result<Json, String> {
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
    std::fs::write(work.join("bench.c"), source)
        .map_err(|e| format!("cannot write native benchmark: {e}"))?;
    let run = |cmd: &mut Command, what: &str| {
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
    };
    run(
        Command::new("clang")
            .args(FLAGS)
            .args(["bench.c", "-o", "bench"]),
        "clang",
    )?;
    let bytes = run(&mut Command::new(work.join("bench")), "native benchmark")?;
    report(&bytes, rows)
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
