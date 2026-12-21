//! Enumerate all reachable allocation outcomes, with the same infinite
//! Boolean stream supplied to both executions of each input.
use super::{domain::Plan, returned, FnId, Interpreter, Json, Rows, Run, Value, STEP_LIMIT};
use serde_json::json;

const MAX_PATHS: u64 = 1_000_000;

// A run assumes success after the listed failures. Every distinct
// behavior has a *first* further failure before at least one run ends.
// Split there, recursively. Later answers after both returns are
// unobservable. Store ranges on an explicit stack, never 2^n masks.
fn explore(mut run: impl FnMut(&[u64]) -> Result<u64, String>) -> Result<(), String> {
    let mut failures = Vec::new();
    let mut pending = vec![];
    loop {
        let n = run(&failures)?;
        let start = failures.last().map_or(0, |last| last + 1);
        if n < start {
            return Err("inconsistent allocation prefix".into());
        }
        pending.push(start..n);
        loop {
            let Some(next) = pending.last_mut() else {
                return Ok(());
            };
            if let Some(index) = next.next() {
                failures.push(index);
                break;
            }
            pending.pop();
            failures.pop();
        }
    }
}

fn answer(run: &Run, layout: Rows) -> Result<Option<&[Value]>, String> {
    let value = returned(run)?;
    if layout.is_allocation_error(value) {
        Ok(None)
    } else {
        layout.unpack(value).map(Some)
    }
}

pub(super) fn prove(
    interp: &Interpreter,
    plan: &Plan<'_>,
    layout: Rows,
    teacher: FnId,
    target: FnId,
) -> Result<Json, String> {
    type Runner<'a> = dyn Fn(FnId, &[Value], &[u64]) -> Result<Run, makoto_interp::Error> + 'a;
    let check = |run: &Runner<'_>| {
        let mut inputs = 0;
        let (mut paths, mut multiple, mut max_queries, mut errors) = (0u64, 0u64, 0u64, 0u64);
        let (mut teacher_steps, mut candidate_steps, mut output_rows) = (0u64, 0u64, 0usize);
        for args in plan.cases() {
            explore(|failures| {
                paths += 1;
                if paths > MAX_PATHS {
                    return Err(format!(
                        "allocation equivalence exceeds {MAX_PATHS} path pairs"
                    ));
                }
                let a = run(teacher, &args, failures).map_err(|e| e.to_string())?;
                let b = run(target, &args, failures).map_err(|e| e.to_string())?;
                teacher_steps += a.steps;
                candidate_steps += b.steps;
                if teacher_steps + candidate_steps > STEP_LIMIT {
                    return Err(format!(
                        "equivalence exceeds {STEP_LIMIT} combined interpreter steps"
                    ));
                }
                let context = || {
                    format!(
                        "{} with zero-based allocation failures {failures:?}",
                        plan.describe(&args)
                    )
                };
                let left =
                    answer(&a, layout).map_err(|e| format!("teacher {e} on {}", context()))?;
                let right =
                    answer(&b, layout).map_err(|e| format!("candidate {e} on {}", context()))?;
                match (left, right) {
                    (None, None) => errors += 1,
                    (Some(x), Some(y)) if x == y => output_rows += x.len(),
                    (Some(x), Some(y)) => {
                        let first = x
                            .iter()
                            .zip(y)
                            .position(|(l, r)| l != r)
                            .unwrap_or(x.len().min(y.len()));
                        return Err(format!("equivalence counterexample {} at row {first}: teacher returned {} rows, candidate returned {}",context(),x.len(),y.len()));
                    }
                    _ => {
                        return Err(format!(
                            "equivalence counterexample {}: only {} returned AllocError",
                            context(),
                            if left.is_none() {
                                "teacher"
                            } else {
                                "candidate"
                            }
                        ))
                    }
                }
                let queries = a.allocations.max(b.allocations);
                multiple += u64::from(failures.len() > 1);
                max_queries = max_queries.max(queries);
                Ok(queries)
            })?;
            inputs += 1;
        }
        if inputs != plan.count || inputs == 0 {
            return Err("incomplete allocation equivalence enumeration".into());
        }
        Ok(json!({
            "method":"exhaustive-allocations-v1","status":"proved",
            "scope":"equal returned rows or allocation errors for every shared allocation outcome stream on the finite domain",
            "allocation":"all","observations":"returned-values-excluding-capacity",
            "inputs":inputs,"paths":paths,"multiple_failure_paths":multiple,"max_queries":max_queries,
            "allocation_errors":errors,"teacher_steps":teacher_steps,"candidate_steps":candidate_steps,
            "output_rows":output_rows,"coordinates":output_rows*layout.width,
        }))
    };
    interp
        .with_allocation_runner(check)
        .map_err(|e| e.to_string())?
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn failures_can_change_the_number_of_later_allocations() {
        let mut seen = vec![];
        explore(|fail| {
            seen.push(fail.to_vec());
            Ok(if fail.contains(&0) { 3 } else { 1 })
        })
        .unwrap();
        assert_eq!(
            seen,
            [vec![], vec![0], vec![0, 1], vec![0, 1, 2], vec![0, 2]]
        );
        let mut paths = 0;
        explore(|fail| {
            paths += 1;
            Ok(if fail.is_empty() { 90 } else { fail[0] + 1 })
        })
        .unwrap();
        assert_eq!(paths, 91);
    }
}
