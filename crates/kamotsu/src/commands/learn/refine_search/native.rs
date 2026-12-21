//! Independent, replay-external measurements for an already proved pair.
use super::{benchmark, Ceilings, FnId, Json, Program};
use serde_json::json;
use std::collections::BTreeSet;

const PASSES: usize = 4;

fn numbers(bytes: &[u8], count: usize) -> Result<Vec<u64>, String> {
    let error = "invalid native measurement";
    let values: Vec<_> = std::str::from_utf8(bytes)
        .map_err(|_| error)?
        .split_ascii_whitespace()
        .map(|s| s.parse::<u64>().map_err(|_| error))
        .collect::<Result<_, _>>()?;
    if values.len() != count || count == 0 {
        return Err(error.into());
    }
    Ok(values)
}

fn ceiling(observed: u64, maximum: Option<u64>, flag: &str) -> Result<(), String> {
    if let Some(limit) = maximum {
        if observed > limit {
            return Err(format!(
                "observed candidate call exceeded {flag} {limit} (measured {observed})"
            ));
        }
    }
    Ok(())
}

fn individual_calls(bytes: &[u8], rows: usize, limit: u64) -> Result<Json, String> {
    let measurements = numbers(bytes, 1 + 2 * rows * PASSES)?;
    let resolution = measurements[0];
    if resolution == 0 || limit < resolution || rows == 0 {
        return Err(format!(
            "--max-call-ns {limit} cannot be checked at {resolution} ns clock resolution"
        ));
    }
    let mut samples = [Vec::new(), Vec::new()];
    let mut maxima = [0; 2];
    for (index, pass) in measurements[1..].chunks_exact(rows).enumerate() {
        let side = (index / 2 + index % 2) % 2;
        for &ns in pass {
            maxima[side] = maxima[side].max(ns);
        }
        samples[side].push(pass);
    }
    ceiling(maxima[1], Some(limit), "--max-call-ns")?;
    Ok(json!({
        "scope":"individual observed calls only, including dispatch and timer overhead. Zero means below timer resolution.",
        "clock":if cfg!(target_os="macos") {"mach_absolute_time"} else {"monotonic"},
        "resolution_ns":resolution, "passes":PASSES, "order":"alternating-teacher-first",
        "teacher_ns":samples[0], "candidate_ns":samples[1],
        "teacher_max_ns":maxima[0], "candidate_max_ns":maxima[1], "max_call_ns":limit
    }))
}

// Check each worst candidate call independently of row count.
fn resources(bytes: &[u8], rows: usize, limits: &Ceilings) -> Result<Json, String> {
    let counts = numbers(bytes, 8 * rows)?;
    let side = |data: &[u64], candidate: bool| -> Result<Json, String> {
        let mut total = [0u64; 4];
        let mut peak = [0u64; 4];
        for row in data.chunks_exact(4) {
            for i in 0..4 {
                total[i] = total[i]
                    .checked_add(row[i])
                    .ok_or("resource counter overflow")?;
                peak[i] = peak[i].max(row[i]);
            }
        }
        if candidate {
            ceiling(peak[0], limits.allocations, "--max-allocations")?;
            ceiling(peak[1], limits.memory_bytes, "--max-memory-bytes")?;
            ceiling(peak[3], limits.io_bytes, "--max-io-bytes")?;
        }
        let fields = |n: [u64; 4]| {
            json!({
                "allocation_calls":n[0], "requested_bytes":n[1],
                "fwrite_calls":n[2], "fwrite_bytes":n[3]
            })
        };
        let mut summary = fields(total);
        summary["max_per_call"] = fields(peak);
        Ok(summary)
    };
    let (teacher, candidate) = counts.split_at(4 * rows);
    Ok(json!({
        "scope":"one separate instrumented pass over the supplied rows, totals and per-call maxima",
        "allocator":"malloc, calloc and full realloc requests",
        "io":"fwrite only", "teacher":side(teacher,false)?, "candidate":side(candidate,true)?
    }))
}

// Enforce the ceiling on every batch average. A marginal median can hide
// outliers. Keep the comparison exact even for limits above 2^53.
fn enforce(timing: &mut Json, max_ns: Option<u64>) -> Result<(), String> {
    let error = "invalid refinement latency measurement";
    let calls = timing["calls_per_batch"]
        .as_u64()
        .filter(|&v| v > 0)
        .ok_or(error)?;
    let mut worst = 0;
    for pair in timing["paired_batch_ns"].as_array().ok_or(error)? {
        worst = worst.max(pair[1].as_u64().filter(|&v| v > 0).ok_or(error)?);
    }
    if worst == 0 {
        return Err(error.into());
    }
    let observed = worst as f64 / calls as f64;
    if let Some(limit) = max_ns {
        if u128::from(worst) > u128::from(limit) * u128::from(calls) {
            return Err(format!(
                "observed candidate batch average {observed:.3} ns/call exceeded --max-ns {limit}"
            ));
        }
    }
    timing["max_candidate_ns"] = json!(observed);
    timing["max_ns"] = json!(max_ns);
    timing["scope"] = json!("candidate_ns is the median and max_candidate_ns the maximum of observed batch averages in ns/call. No per-call or universal deadline is established.");
    Ok(())
}

pub(super) fn measure(
    p: &Program,
    teacher: FnId,
    target: FnId,
    modules: &BTreeSet<String>,
    inputs: &[u8],
    ceilings: &Ceilings,
) -> Result<Json, String> {
    let (source, rows) = benchmark::refinement_source(p, teacher, target, modules, inputs)?;
    let flags = benchmark::STATE_FLAGS
        .iter()
        .map(|s| s.to_string())
        .collect::<Vec<_>>();
    let mut timing = benchmark::run_with_flags(&source, rows, &flags)?;
    enforce(&mut timing, ceilings.batch_ns)?;
    if let Some(limit) = ceilings.call_ns {
        let executable = format!(
            "#define main learn_latency_main\n#define LEARN_CALL_PASSES {PASSES}\n{source}\n{}",
            include_str!("calls.c"),
        );
        let bytes = benchmark::run_source(&executable, &flags)?;
        timing["individual_calls"] = individual_calls(&bytes, rows, limit)?;
    }
    let instrumented = format!(
        "{}\n{source}\n{}",
        include_str!("resources.h"),
        include_str!("resources.c"),
    );
    let counts = benchmark::run_source(&instrumented, &flags)?;
    timing["resources"] = resources(&counts, rows, ceilings)?;
    Ok(timing)
}

#[test]
fn limit_applies_to_the_worst_observed_batch_average() {
    let mut timing = json!({"calls_per_batch":4,"paired_batch_ns":[[6,1],[6,1],[6,9]]});
    assert!(enforce(&mut timing, Some(2)).is_err());
    enforce(&mut timing, Some(3)).unwrap();
    assert_eq!(timing["max_candidate_ns"], 2.25);
    timing["paired_batch_ns"] = json!([[6, 8]]);
    enforce(&mut timing, Some(2)).unwrap();
    timing["paired_batch_ns"] = json!([[6, u64::MAX]]);
    assert!(enforce(&mut timing, Some(u64::MAX / 4)).is_err());
}

#[test]
fn resource_limits_are_per_call_and_apply_only_to_the_candidate() {
    let counts = b"99 99 99 99 99 99 99 99 1 16 1 10 2 20 0 0";
    let mut limits = Ceilings {
        allocations: Some(2),
        memory_bytes: Some(20),
        io_bytes: Some(10),
        ..Default::default()
    };
    let report = resources(counts, 2, &limits).unwrap();
    assert_eq!(report["candidate"]["allocation_calls"], 3);
    assert_eq!(report["candidate"]["max_per_call"]["requested_bytes"], 20);
    limits.allocations = Some(1);
    assert!(resources(counts, 2, &limits)
        .unwrap_err()
        .contains("--max-allocations"));
    limits.allocations = None;
    limits.memory_bytes = Some(19);
    assert!(resources(counts, 2, &limits)
        .unwrap_err()
        .contains("--max-memory-bytes"));
    limits.memory_bytes = None;
    limits.io_bytes = Some(9);
    assert!(resources(counts, 2, &limits)
        .unwrap_err()
        .contains("--max-io-bytes"));
    assert!(resources(counts, 3, &limits).is_err());
}

#[test]
fn individual_call_limit_includes_both_alternating_orders() {
    let data = b"1 100 3 5 102 104 4 9 101";
    let report = individual_calls(data, 1, 9).unwrap();
    assert_eq!(report["candidate_ns"], json!([[3], [5], [4], [9]]));
    assert_eq!(report["candidate_max_ns"], 9);
    assert!(individual_calls(data, 1, 8)
        .unwrap_err()
        .contains("--max-call-ns"));
    assert!(individual_calls(b"42 0 0 0 0 0 0 0 0", 1, 1).is_err());
    assert!(individual_calls(data, 2, 9).is_err());
}
