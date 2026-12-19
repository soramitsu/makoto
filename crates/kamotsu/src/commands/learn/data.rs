//! Build a finite observation set and query a proof-checked pure function.
use super::options::Sampling;
use super::shape::Shape;
use makoto_core::{FnId, Program};
use makoto_interp::{Interpreter, Outcome, Value};
use makoto_learn::Bounds;
use std::collections::BTreeSet;
use std::io::Read;

pub(super) struct Observations {
    pub rows: Vec<Vec<i64>>,
    pub arguments: Option<Vec<Vec<Value>>>,
    pub mode: &'static str,
    pub exhaustive: bool,
}

impl Observations {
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

fn splitmix(state: &mut u64) -> u64 {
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

/// Both snapshots have already passed ordinary proof replay. Neither
/// function accepts preconditions. Skip redundant dynamic contract checks.
pub(super) fn evaluate(
    p: &Program,
    id: FnId,
    shape: &Shape,
    data: &Observations,
) -> Result<(Vec<Vec<i64>>, u64), String> {
    let interp = Interpreter::new(p)
        .map_err(|e| e.to_string())?
        .with_contract_checking(false);
    let mut result = Vec::with_capacity(data.rows.len());
    let mut steps = 0u64;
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
            let bad = || format!("{} failed on observation {}", p.func(id).name, result.len());
            if !super::fit::clean_run(&run) {
                return Err(bad());
            }
            let Outcome::Returned(value) = run.outcome else {
                return Err(bad());
            };
            steps += run.steps;
            result.push(shape.flatten(&value)?);
        }
    }
    Ok((result, steps))
}
