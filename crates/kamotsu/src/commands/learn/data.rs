//! Build a finite observation set and query a proof-checked pure function.
use super::options::{BandPrior, Sampling};
use super::shape::Shape;
use makoto_base::{digest, DigestKind};
use makoto_core::{FnId, Program};
use makoto_interp::{Interpreter, Outcome, Run, Value};
use makoto_learn::geometry::{self, Geometry};
use makoto_learn::{oblique, Architecture, Bounds};
use serde_json::{json, Value as Json};
use std::collections::BTreeSet;
use std::io::Read;

pub(super) struct Observations {
    pub rows: Vec<Vec<i64>>,
    pub arguments: Option<Vec<Vec<Value>>>,
    pub mode: &'static str,
    pub exhaustive: bool,
}

pub(super) struct Measurements {
    pub labels: Vec<Vec<i64>>,
    // Preserve the cost of each execution alongside its label. A warm
    // start compares the complete searches on the same selection rows.
    pub steps: Vec<u64>,
    pub probes: Option<Json>,
}

impl Observations {
    // Only selected rows may reach the teacher during acquisition. Keep their
    // typed arguments in lockstep, even when two feature reductions coincide.
    pub fn acquire(
        &mut self,
        p: &Program,
        id: FnId,
        shape: &Shape,
        budget: Option<usize>,
        architecture: Architecture,
        band_prior: Option<BandPrior>,
    ) -> Result<Measurements, String> {
        let Some(budget) = budget else {
            return evaluate(p, id, shape, self);
        };
        let interp = Interpreter::new(p)
            .map_err(|e| e.to_string())?
            .with_contract_checking(false);
        let mut steps = vec![0; self.rows.len()];
        let measure = |i| {
            let run = interp
                .run_function(id, &self.arguments(shape, i), &[], &mut std::io::sink())
                .map_err(|e| e.to_string())?;
            steps[i] = run.steps;
            label(p, id, shape, run, i)
        };
        let (trace, mut report) = if let Some(prior) = band_prior {
            let (order, policy, shift) = match prior {
                BandPrior::Subunit(shift) => (
                    makoto_learn::radial::subunit_order(shift),
                    "radial-subunit-v1",
                    Some(shift),
                ),
                BandPrior::Clipped => (
                    makoto_learn::radial::clipped_order(),
                    "radial-clipped-v1",
                    None,
                ),
            };
            let active = makoto_learn::radial::probe_subunit_with_order(
                &self.rows,
                &shape.inputs(),
                budget,
                &order,
                measure,
            )?;
            let steps: Vec<_> = active
                .steps
                .iter()
                .map(|s| {
                    json!({
                        "kind":s.kind,"candidates":s.candidates,"votes":s.votes,"scale":s.scale
                    })
                })
                .collect();
            let first = active
                .samples
                .labels
                .iter()
                .position(|v| v != &active.samples.labels[0])
                .map(|i| i + 1);
            (
                active.samples,
                json!({
                    "policy":policy, "budget":budget, "shift":shift,
                    "first_difference":first, "stop":active.stop, "steps":steps
                }),
            )
        } else if architecture == Architecture::Radial {
            let active = makoto_learn::radial::probe(&self.rows, &shape.inputs(), budget, measure)?;
            let checks: Vec<_> = active
                .checks
                .iter()
                .map(|c| {
                    json!({
                        "query":c.query,"index":c.index,"kind":c.kind,
                        "predicted":c.predicted,"observed":active.samples.labels[c.query-1][0],
                        "alternatives":c.alternatives
                    })
                })
                .collect();
            (
                active.samples,
                json!({
                    "policy":"radial-v3", "budget":budget, "stop":active.stop, "checks":checks,
                    "minimum_cuts":active.cuts, "remaining":active.remaining
                }),
            )
        } else if architecture == Architecture::Conic {
            let active = makoto_learn::conic::probe(&self.rows, &shape.inputs(), budget, measure)?;
            (
                active.samples,
                json!({
                    "policy":"conic-v1", "budget":budget, "stop":active.stop,
                    "remaining":active.remaining
                }),
            )
        } else if architecture == Architecture::Geometry {
            let active = oblique::probe(&self.rows, budget, measure)?;
            (
                active.samples,
                json!({
                    "policy":"projected-cuts-v1", "budget":budget, "stop":active.stop,
                    "remaining":active.remaining, "refinements":active.refinements
                }),
            )
        } else {
            (
                geometry::probe(&self.rows, budget, measure)?,
                json!({"policy":"geometry-v1"}),
            )
        };
        let views: Vec<_> = trace
            .views
            .into_iter()
            .map(|(geometry, weight)| match geometry {
                Geometry::Joint => json!({"kind":"joint", "weight":weight}),
                Geometry::Axis(j) => json!({"kind":"axis", "column":j, "weight":weight}),
                Geometry::Projection(v) => {
                    json!({"kind":"projection", "direction":v, "weight":weight})
                }
            })
            .collect();
        let bytes = serde_json::to_vec(&self.rows).expect("integer matrix");
        report["pool_size"] = json!(self.rows.len());
        report["pool_sampling"] = json!(self.mode);
        report["pool_rows_digest"] = json!(digest(DigestKind::Source, &bytes));
        report["indices"] = json!(trace.indices);
        report["views"] = json!(views);
        self.exhaustive &= self.rows.len() == trace.indices.len();
        self.mode = "adaptive";
        self.rows = trace
            .indices
            .iter()
            .map(|&i| std::mem::take(&mut self.rows[i]))
            .collect();
        if let Some(raw) = &mut self.arguments {
            *raw = trace
                .indices
                .iter()
                .map(|&i| std::mem::take(&mut raw[i]))
                .collect();
        }
        Ok(Measurements {
            labels: trace.labels,
            steps: trace.indices.iter().map(|&i| steps[i]).collect(),
            probes: Some(report),
        })
    }

    pub fn arguments(&self, shape: &Shape, index: usize) -> Vec<Value> {
        if let Some(raw) = &self.arguments {
            raw[index].clone()
        } else {
            shape.arguments(&self.rows[index])
        }
    }
    pub fn new(bounds: &[Bounds], sampling: &Sampling) -> Result<Self, String> {
        // Only a product <= 65536 can be exhaustively enumerated. Saturation
        // keeps the distinction even for sixteen u32 coordinates.
        let domain = bounds
            .iter()
            .fold(1u64, |n, b| n.saturating_mul((b.max - b.min + 1) as u64));
        let (rows, mode) = match sampling {
            Sampling::Provided(path) => (read_rows(path, bounds)?, "provided"),
            Sampling::Generated(n) if (*n as u64) < domain => (sample(bounds, *n), "generated"),
            _ if domain <= 65536 => (
                (0..domain).map(|i| row_at(bounds, i)).collect(),
                "exhaustive",
            ),
            _ => {
                return Err(
                    "domain exceeds 65536 inputs. Choose --samples N or --inputs FILE \
                to check error on observations only"
                        .into(),
                )
            }
        };
        Ok(Self {
            arguments: None,
            exhaustive: rows.len() as u64 == domain,
            rows,
            mode,
        })
    }
}

fn read_rows(path: &std::path::Path, bounds: &[Bounds]) -> Result<Vec<Vec<i64>>, String> {
    let mut bytes = vec![];
    const LIMIT: u64 = 16 << 20;
    std::fs::File::open(path)
        .and_then(|f| f.take(LIMIT + 1).read_to_end(&mut bytes))
        .map_err(|e| format!("cannot read {}: {e}", path.display()))?;
    if bytes.len() as u64 > LIMIT {
        return Err("--inputs exceeds 16 MiB".into());
    }
    let rows: Vec<Vec<i64>> = serde_json::from_slice(&bytes)
        .map_err(|e| format!("--inputs expects a JSON array of integer rows: {e}"))?;
    if !(2..=65536).contains(&rows.len()) {
        return Err("--inputs needs 2..=65536 distinct rows".into());
    }
    let mut seen = BTreeSet::new();
    for (i, row) in rows.iter().enumerate() {
        if row.len() != bounds.len() || row.iter().zip(bounds).any(|(&x, b)| x < b.min || x > b.max)
        {
            return Err(format!("--inputs row {i} does not match {bounds:?}"));
        }
        if !seen.insert(row) {
            return Err(format!("duplicate --inputs row {i}"));
        }
    }
    Ok(rows)
}

fn row_at(bounds: &[Bounds], mut index: u64) -> Vec<i64> {
    bounds
        .iter()
        .map(|b| {
            let length = (b.max - b.min + 1) as u64;
            let x = b.min + (index % length) as i64;
            index /= length;
            x
        })
        .collect()
}

pub(super) fn splitmix(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e3779b97f4a7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
    z ^ (z >> 31)
}

// Keep both boundaries and draw a reproducible row within each bucket.
// A fixed stride of 257 would sample only x == y in the u8 × u8 domain.
pub(super) fn benchmark_indices(rows: usize, limit: usize) -> impl Iterator<Item = usize> {
    let n = rows.min(limit);
    let mut state = 93;
    (0..n).map(move |i| {
        if i == 0 {
            return 0;
        }
        if i + 1 == n {
            return rows - 1;
        }
        let start = i * rows / n;
        let width = (i + 1) * rows / n - start;
        start + (splitmix(&mut state) % width as u64) as usize
    })
}

#[test]
fn benchmark_cases_cover_both_sides_of_the_diagonal() {
    let rows: Vec<_> = benchmark_indices(65536, 256).collect();
    assert_eq!((rows.len(), rows[0], rows[255]), (256, 0, 65535));
    assert!(rows.windows(2).all(|w| w[0] < w[1]));
    assert!(rows.iter().filter(|&&i| i % 256 < i / 256).count() > 80);
    assert!(rows.iter().filter(|&&i| i % 256 > i / 256).count() > 80);
    assert!(benchmark_indices(12, 64).eq(0..12));
}

// Include boundaries and zero. SplitMix64 supplies a stable word per
// coordinate even when the product cannot fit a machine word.
fn sample(bounds: &[Bounds], n: usize) -> Vec<Vec<i64>> {
    let mut rows = BTreeSet::new();
    for f in [i64::MIN, i64::MAX, 0, -1, 1] {
        if rows.len() == n {
            break;
        }
        rows.insert(
            bounds
                .iter()
                .map(|b| f.clamp(b.min, b.max))
                .collect::<Vec<_>>(),
        );
    }
    let mut state = 42u64;
    for _ in 0..n * 4 {
        if rows.len() == n {
            break;
        }
        rows.insert(
            bounds
                .iter()
                .map(|b| b.min + (splitmix(&mut state) % ((b.max - b.min + 1) as u64)) as i64)
                .collect(),
        );
    }
    for i in 0..n {
        if rows.len() == n {
            break;
        }
        rows.insert(row_at(bounds, i as u64));
    }
    rows.into_iter().collect()
}

fn label(p: &Program, id: FnId, shape: &Shape, run: Run, i: usize) -> Result<Vec<i64>, String> {
    if super::fit::clean_run(&run) {
        if let Outcome::Returned(value) = run.outcome {
            return shape.flatten(&value);
        }
    }
    Err(format!("{} failed on observation {i}", p.func(id).name))
}

/// Both snapshots have already passed ordinary proof replay. Neither
/// function accepts preconditions. Skip redundant dynamic contract checks.
pub(super) fn evaluate(
    p: &Program,
    id: FnId,
    shape: &Shape,
    data: &Observations,
) -> Result<Measurements, String> {
    let interp = Interpreter::new(p)
        .map_err(|e| e.to_string())?
        .with_contract_checking(false);
    let mut result = Vec::with_capacity(data.rows.len());
    let mut steps = Vec::with_capacity(data.rows.len());
    for chunk in data.rows.chunks(512) {
        let batch: Vec<_> = chunk
            .iter()
            .enumerate()
            .map(|(i, _)| (data.arguments(shape, result.len() + i), vec![]))
            .collect();
        let runs = interp
            .run_function_batch(id, &batch)
            .map_err(|e| e.to_string())?;
        for run in runs {
            steps.push(run.steps);
            result.push(label(p, id, shape, run, result.len())?);
        }
    }
    Ok(Measurements {
        labels: result,
        steps,
        probes: None,
    })
}
