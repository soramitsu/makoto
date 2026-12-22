//! Shared observer for native-value search comparisons.
use makoto_learn::extrema::Direction;
use std::time::Instant;

pub const SEEDS: usize = if cfg!(debug_assertions) { 3 } else { 101 };

pub struct Scores {
    pub gap: f64,
    pub gap_pct: f64,
    pub exact: f64,
    pub tail: f64,
    pub ns: u128,
}

pub struct Reference<'a> {
    values: &'a [f64],
    direction: Direction,
    optimum: f64,
    cutoff: f64,
    span: f64,
}

impl<'a> Reference<'a> {
    pub fn new(values: &'a [f64], direction: Direction) -> Self {
        let len = values.len();
        let mut sorted = values.to_vec();
        sorted.sort_unstable_by(f64::total_cmp);
        let span = sorted[len - 1] - sorted[0];
        let k = len.div_ceil(100);
        let (optimum, cutoff) = match direction {
            Direction::Min => (sorted[0], sorted[k - 1]),
            Direction::Max => (sorted[len - 1], sorted[len - k]),
        };
        Self {
            values,
            direction,
            optimum,
            cutoff,
            span,
        }
    }

    pub fn evaluate(
        &self,
        budget: usize,
        mut probe: impl FnMut(u64, &mut dyn FnMut(usize) -> f64),
    ) -> Scores {
        let Self {
            values,
            direction,
            optimum,
            cutoff,
            span,
        } = *self;
        let mut elapsed = Vec::with_capacity(SEEDS);
        let mut gaps = 0.0;
        let mut exact = 0;
        let mut tail = 0;
        // The observer is outside the learner. Only the length and individual
        // requested values cross into probe(). Check reads for every seed.
        let mut seen = vec![None; values.len()];
        for seed in 0..SEEDS {
            let mut best = None;
            let mut calls = 0;
            let start = Instant::now();
            probe(seed as u64, &mut |i| {
                assert_ne!(seen[i].replace(seed), Some(seed), "repeated probe");
                calls += 1;
                let v = values[i];
                let winner = best.get_or_insert(v);
                *winner = match direction {
                    Direction::Max => winner.max(v),
                    Direction::Min => winner.min(v),
                };
                v
            });
            elapsed.push(start.elapsed());
            assert_eq!(calls, budget);
            let value = best.unwrap();
            gaps += (optimum - value).abs();
            exact += usize::from(value == optimum);
            tail += usize::from(match direction {
                Direction::Max => value >= cutoff,
                Direction::Min => value <= cutoff,
            });
        }
        elapsed.sort_unstable();
        let gap = gaps / SEEDS as f64;
        let pct = |n: usize| 100.0 * n as f64 / SEEDS as f64;
        Scores {
            gap,
            gap_pct: if span > 0.0 { gap * 100.0 / span } else { 0.0 },
            exact: pct(exact),
            tail: pct(tail),
            ns: elapsed[SEEDS / 2].as_nanos(),
        }
    }
}
