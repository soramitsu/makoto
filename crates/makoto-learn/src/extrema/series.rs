//! Search arbitrary records by a scalar projection without quantizing the data.
//! Row order defines adjacency, even when timestamps are irregular. Every
//! measured row must have a valid value. Filter missing data before searching.
//!
//! ```
//! use makoto_learn::extrema::{Direction, series::{Goal, Plan, Strategy}};
//!
//! let rows = [("08:00", [1.5, -0.01]), ("08:13", [0.5, -0.015])];
//! let mut plan = Plan::new(Direction::Min, rows.len(), Goal::Best);
//! plan.strategy = Strategy::Sequential;
//! let report = plan.search_by(&rows, |(_, channels)| channels[1])?;
//! assert_eq!(report.best.record.0, "08:13");
//! assert_eq!(report.best.value, -0.015);
//! # Ok::<(), String>(())
//! ```

use super::{rank_budget, uniform, Claim, Direction, Report, StopReason};
use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashSet};
use std::hash::{BuildHasher, RandomState};

/// A measurement with a totally ordered key. Equal keys tie. Implement
/// this for custom scales, returning `None` for an invalid measurement.
/// All primitive integers and finite `f32` and `f64` are supported.
pub trait Value: Copy {
    type Key: Copy + Ord;
    fn key(self) -> Option<Self::Key>;
}

macro_rules! integers {
    ($($t:ty),+) => {$(
        impl Value for $t {
            type Key = Self;
            fn key(self) -> Option<Self> { Some(self) }
        }
    )+};
}

integers!(u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, i128, isize);

macro_rules! float {
    ($t:ty, $key:ty) => {
        impl Value for $t {
            type Key = $key;
            fn key(self) -> Option<Self::Key> {
                if !self.is_finite() {
                    return None;
                }
                // As in total_cmp, reverse the order of the magnitude bits
                // on the negative side. Treat both signed zeros as a tie.
                let bits = if self == 0.0 {
                    0
                } else {
                    self.to_bits() as $key
                };
                Some(if bits < 0 { bits ^ <$key>::MAX } else { bits })
            }
        }
    };
}

float!(f32, i32);
float!(f64, i64);

/// Fit the strictest inclusive threshold that attains `probability` within
/// `budget` uniform draws without replacement on a complete training series.
/// The guarantee is for the training values only. Uses linear scratch space
/// to select an observed value without rounding or binning.
pub fn fit_threshold<V: Value>(
    direction: Direction,
    training: &[V],
    budget: usize,
    probability: f64,
) -> Result<V, String> {
    super::validate_probability(probability)?;
    let n = training.len();
    if n == 0 || budget == 0 {
        return Err("threshold fitting needs training values and a positive budget".into());
    }
    // Find the fewest qualifying positions that suffice. Ties at the
    // selected order statistic may supply additional hits.
    let (mut lo, mut hi) = (1, n);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if super::calibration::hit_probability(n, mid, budget) >= probability {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    let mut values = training
        .iter()
        .map(|&v| v.key().map(|k| (k, v)).ok_or("invalid training value"))
        .collect::<Result<Vec<_>, _>>()?;
    let index = match direction {
        Direction::Max => n - lo,
        Direction::Min => lo - 1,
    };
    let (_, (_, cutoff), _) = values.select_nth_unstable_by_key(index, |entry| entry.0);
    Ok(*cutoff)
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Goal<V> {
    Best,
    /// Inclusive in the original measurement units.
    Threshold(V),
    /// Seek the top or bottom fraction, counting ties favorably. Both
    /// parameters must be in (0, 1]. Requires uniform or refined sampling.
    Rank {
        fraction: f64,
        confidence: f64,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Strategy {
    /// Uniform draws without replacement.
    Uniform,
    /// Reserve up to `uniform_budget` draws from the total for exploration.
    /// A rank target may stop the uniform phase sooner. Spend remaining
    /// reads on neighbors of the best rows. Only uniform draws count
    /// toward the rank confidence.
    Refined { uniform_budget: usize },
    /// One random row per contiguous, nearly equal-sized block, in order.
    Stratified,
    /// Visit rows from the start. Set the budget to the length for a scan.
    Sequential,
}

/// The winning row (or its handle), its zero-based position and its score
/// in the original units. Equal values retain the first measured row.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Sample<R, V> {
    pub index: usize,
    pub record: R,
    pub value: V,
}

/// A read budget and stopping rule on a fixed recording. A partial search
/// can report a sampling claim or an empirical winner. Only reading all
/// rows certifies a global optimum for arbitrary data.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Plan<V> {
    pub direction: Direction,
    pub budget: usize,
    pub goal: Goal<V>,
    pub strategy: Strategy,
    /// Supply a previous report's seed to replay random probes.
    pub seed: Option<u64>,
}

impl<V: Value> Plan<V> {
    /// Start with uniform sampling without replacement.
    pub fn new(direction: Direction, budget: usize, goal: Goal<V>) -> Self {
        Self {
            direction,
            budget,
            goal,
            strategy: Strategy::Uniform,
            seed: None,
        }
    }

    /// Project a single channel or compute a scalar from each queried row.
    pub fn search_by<R>(
        self,
        rows: &[R],
        mut value: impl FnMut(&R) -> V,
    ) -> Result<Report<Sample<&R, V>>, String> {
        self.search(rows.len(), |i| Ok((&rows[i], value(&rows[i]))))
    }

    /// Read a record and its value at each requested position. A handle,
    /// timestamp or `()` is sufficient if retaining the whole row is costly.
    /// Invalid settings fail before reading. A read error or invalid value
    /// aborts immediately. No physical limits are inferred from the type.
    pub fn search<R>(
        self,
        len: usize,
        read: impl FnMut(usize) -> Result<(R, V), String>,
    ) -> Result<Report<Sample<R, V>>, String> {
        self.run(len, None, read)
    }

    // Only the validated binary-sensor API supplies a physical endpoint.
    pub(super) fn run<R>(
        self,
        len: usize,
        limit: Option<V::Key>,
        mut read: impl FnMut(usize) -> Result<(R, V), String>,
    ) -> Result<Report<Sample<R, V>>, String> {
        let mut cap = self.budget.min(len);
        if cap == 0 {
            return Err("series search needs a nonempty recording and a positive budget".into());
        }
        let mut uniform_cap = match self.strategy {
            Strategy::Uniform => cap,
            Strategy::Refined { uniform_budget: 0 } => return Err("empty uniform prefix".into()),
            Strategy::Refined { uniform_budget } => cap.min(uniform_budget),
            Strategy::Sequential | Strategy::Stratified => 0,
        };
        let mut stop = StopReason::BudgetReached;
        let mut claim = Claim::Empirical;
        let mut threshold = None;
        let priority = |key| match self.direction {
            Direction::Max => Priority::High(key),
            Direction::Min => Priority::Low(Reverse(key)),
        };
        match self.goal {
            Goal::Best => {}
            Goal::Threshold(t) => threshold = Some(priority(t.key().ok_or("invalid threshold")?)),
            Goal::Rank {
                fraction,
                confidence,
            } => {
                if uniform_cap == 0 {
                    return Err("rank targets require uniform or refined sampling".into());
                }
                let required = rank_budget(len, fraction, confidence)?;
                uniform_cap = uniform_cap.min(required);
                if self.strategy == Strategy::Uniform {
                    cap = uniform_cap;
                }
                if required == cap && required == uniform_cap {
                    stop = StopReason::RankBudget;
                }
                claim = Claim::Sampling {
                    fraction,
                    confidence: uniform::rank_confidence(fraction, uniform_cap),
                };
            }
        }

        let seed = (self.strategy != Strategy::Sequential)
            .then(|| self.seed.unwrap_or_else(|| RandomState::new().hash_one(())));
        let mut state = seed.unwrap_or_default();
        let mut draws = uniform::times(len, state).take(uniform_cap);
        let mut neighbors = (uniform_cap != 0 && uniform_cap < cap).then(Neighbors::new);
        let mut best = None;
        let mut calls = 0;
        for i in 0..cap {
            let index = match self.strategy {
                Strategy::Sequential => i,
                Strategy::Stratified => {
                    let edge = |j: usize| (len as u128 * j as u128 / cap as u128) as usize;
                    let start = edge(i);
                    start + uniform::below(edge(i + 1) - start, &mut state)
                }
                _ => draws
                    .next()
                    .unwrap_or_else(|| neighbors.as_mut().expect("refined").next(len)),
            };
            let (record, value) = read(index)?;
            let key = value
                .key()
                .ok_or_else(|| format!("invalid value at row {index}"))?;
            let score = priority(key);
            calls += 1;
            if best
                .as_ref()
                .is_none_or(|(incumbent, _)| score > *incumbent)
            {
                best = Some((
                    score,
                    Sample {
                        index,
                        record,
                        value,
                    },
                ));
            }
            if Some(key) == limit {
                stop = StopReason::PhysicalLimit;
            } else if calls == len {
                stop = StopReason::Exhausted;
            } else if threshold.is_some_and(|t| score >= t) {
                stop = StopReason::ThresholdReached;
            } else {
                if let Some(neighbors) = &mut neighbors {
                    neighbors.record(index, score);
                }
                continue;
            }
            break;
        }

        if matches!(stop, StopReason::PhysicalLimit | StopReason::Exhausted) {
            claim = Claim::Deterministic { gap: 0 };
        }
        let (best_score, best) = best.expect("positive cap");
        Ok(Report {
            best,
            calls,
            uniform_calls: calls.min(uniform_cap),
            stop,
            threshold_hit: threshold.map(|t| best_score >= t),
            claim,
            seed,
        })
    }
}

// All keys in a given search use the same direction. Reversing the order
// avoids negating signed minima or converting wide integers to floats.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Priority<K> {
    Low(Reverse<K>),
    High(K),
}

// A measured time remains a candidate until both its neighbors have been
// read. Break score ties by measurement order, then look left before right.
// With at least one measured and one unread time there is always an edge
// between the two sets, even if the best peak has been fully explored.
struct Neighbors<K> {
    pending: BinaryHeap<(K, Reverse<usize>, usize)>,
    seen: HashSet<usize>,
}

impl<K: Ord> Neighbors<K> {
    fn new() -> Self {
        Self {
            pending: BinaryHeap::new(),
            seen: HashSet::new(),
        }
    }

    fn record(&mut self, time: usize, score: K) {
        self.seen.insert(time);
        self.pending.push((score, Reverse(self.seen.len()), time));
    }

    fn next(&mut self, len: usize) -> usize {
        loop {
            let &(_, _, time) = self.pending.peek().expect("unread neighbor");
            if time > 0 && !self.seen.contains(&(time - 1)) {
                return time - 1;
            }
            if time + 1 < len && !self.seen.contains(&(time + 1)) {
                return time + 1;
            }
            self.pending.pop();
        }
    }
}

#[cfg(test)]
mod tests;
