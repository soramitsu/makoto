//! A finite-domain proof compares the *checked programs* with contract
//! checking enabled, independently of the learner and its training data.
//! The conclusion concerns returned rows under ordinary interpreter
//! allocation by default. An explicit all-outcomes domain also explores
//! every reachable allocation failure prefix, including failure retries.
mod domain;
mod failures;
#[cfg(test)]
mod tests;

use super::{fit, rows::Rows, shape::Shape};
use domain::Domain;
use makoto_core::{FnId, Program};
use makoto_interp::{Interpreter, Limits, Outcome, Run, Value};
use serde_json::{json, Value as Json};

const BATCH: usize = 16;
const STEP_LIMIT: u64 = 100_000_000;

/// Parse directly from bytes so duplicate keys cannot disappear into a JSON map.
pub(super) fn parse(bytes: &[u8]) -> Result<Json, String> {
    let domain: Domain =
        serde_json::from_slice(bytes).map_err(|e| format!("invalid equivalence domain: {e}"))?;
    domain.validate()?;
    serde_json::to_value(domain).map_err(|e| e.to_string())
}

pub(super) fn returned(run: &Run) -> Result<&Value, String> {
    if !fit::clean_run(run)
        || run.stats.unknown != 0
        || run.stats.unexplored_ghost_branches != 0
        || !run.output.is_empty()
        || !run.stderr.is_empty()
        || run.tasks_spawned != 0
    {
        return Err("failed, unknown or incomplete interpreter checks".into());
    }
    let Outcome::Returned(value) = &run.outcome else {
        return Err(format!("did not return normally ({:?})", run.outcome));
    };
    Ok(value)
}

fn result(run: &Run, layout: Rows) -> Result<&[Value], String> {
    layout.unpack(returned(run)?)
}

pub(super) fn prove(
    p: &Program,
    teacher: FnId,
    target: FnId,
    domain: &Json,
) -> Result<Json, String> {
    if teacher == target {
        return Err("equivalence needs two distinct functions".into());
    }
    Shape::check_signature(p, teacher, target)?;
    let rows = Rows::read(p, &p.func(teacher).ret)
        .ok_or("equivalence requires a byte vector or a vector of byte arrays")?;
    let digest = |id| fit::teacher_digest(p, id).ok_or("unsupported equivalence call graph");
    let (teacher_digest, candidate_digest) = (digest(teacher)?, digest(target)?);
    let spec: Domain = serde_json::from_value(domain.clone())
        .map_err(|e| format!("invalid equivalence domain: {e}"))?;
    let plan = spec.plan(p, teacher)?;
    let interpreter = Interpreter::new(p)
        .map_err(|e| e.to_string())?
        .with_limits(Limits {
            max_steps: 1_000_000,
            max_records: 8,
            ..Limits::default()
        });
    let constants = interpreter.check_constants().map_err(|e| e.to_string())?;
    if !constants.ok() || !constants.undecided.is_empty() {
        return Err("constant checking failed or was inconclusive".into());
    }
    if spec.failures() {
        let mut proof = failures::prove(&interpreter, &plan, rows, teacher, target)?;
        proof["domain"] = domain.clone();
        proof["teacher_digest"] = json!(teacher_digest);
        proof["candidate_digest"] = json!(candidate_digest);
        return Ok(proof);
    }
    let mut inputs = 0;
    let (mut teacher_steps, mut candidate_steps, mut output_rows) = (0u64, 0u64, 0usize);
    let mut cases = plan.cases();
    loop {
        let batch: Vec<_> = cases
            .by_ref()
            .take(BATCH)
            .map(|args| (args, vec![]))
            .collect();
        if batch.is_empty() {
            break;
        }
        let run = |id| {
            interpreter
                .run_function_batch(id, &batch)
                .map_err(|e| e.to_string())
        };
        let (expected, actual) = (run(teacher)?, run(target)?);
        if expected.len() != batch.len() || actual.len() != batch.len() {
            return Err("incomplete equivalence batch".into());
        }
        for (((args, _), a), b) in batch.iter().zip(expected).zip(actual) {
            teacher_steps += a.steps;
            candidate_steps += b.steps;
            if teacher_steps + candidate_steps > STEP_LIMIT {
                return Err(format!(
                    "equivalence exceeds {STEP_LIMIT} combined interpreter steps"
                ));
            }
            let input = || plan.describe(args);
            let left = result(&a, rows).map_err(|e| format!("teacher {e} on {}", input()))?;
            let right = result(&b, rows).map_err(|e| format!("candidate {e} on {}", input()))?;
            if left.len() != right.len() {
                return Err(format!(
                    "equivalence counterexample {}: teacher returned {} rows, candidate returned {}",
                    input(), left.len(), right.len()
                ));
            }
            if let Some(i) = left.iter().zip(right).position(|(x, y)| x != y) {
                return Err(format!(
                    "equivalence counterexample {} at row {i}: teacher {:?}, candidate {:?}",
                    input(),
                    left[i],
                    right[i]
                ));
            }
            inputs += 1;
            output_rows = output_rows
                .checked_add(left.len())
                .ok_or("equivalence row count overflow")?;
        }
    }
    if inputs != plan.count || inputs == 0 {
        return Err("incomplete equivalence enumeration".into());
    }
    let coordinates = output_rows
        .checked_mul(rows.width)
        .ok_or("equivalence coordinate count overflow")?;
    Ok(json!({
        "method": "exhaustive-interpreter-v1", "status": "proved", "domain": domain,
        "scope": "returned row count, order and contents on the declared finite domain",
        "allocation": "no injected failures, successful results only, capacity ignored",
        "teacher_digest": teacher_digest, "candidate_digest": candidate_digest,
        "teacher_steps": teacher_steps, "candidate_steps": candidate_steps,
        "inputs": inputs, "output_rows": output_rows, "coordinates": coordinates
    }))
}
