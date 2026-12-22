//! Search arbitrary measurements with [series::Plan] or use the specialized
//! 256-binary-sensor API below. Each call measures one row.
//! Use [Policy::search] for repeatable random access, [Policy::search_refined]
//! for clustered peaks or dips, or [windows] and [excursions] for sequential
//! scans of sustained signals.
//! The first observation wins ties.
//!
//! ```
//! use makoto_learn::extrema::{Direction, Policy, Target};
//!
//! let counts = [130, 117, 141, 128];
//! let policy = Policy::new(Direction::Min, 4, Target::Threshold(120));
//! let report = policy.search(counts.len(), |t| Ok(counts[t]))?;
//! assert_eq!(report.best.time, 1);
//! assert_eq!(report.best.count, 117);
//! assert_eq!(report.threshold_hit, Some(true));
//! # Ok::<(), String>(())
//! ```
//!
//! Learn which times to query with [RegionModel], [LagModel] or [CombinedModel].
//! [Calibrate](calibrate) a threshold using whole training recordings or
//! use [rank_budget] for a distribution-free rank target. Only exhaustion,
//! the physical limit, or a justified bound can certify a global optimum.

mod bounded;
mod calibration;
mod combined;
mod excursion;
mod lag;
mod region;
pub mod series;
#[cfg(test)]
mod tests;
mod uniform;
mod window;

pub use calibration::{calibrate, histogram, Calibration, CalibrationRow, Histogram};
pub use combined::CombinedModel;
pub use excursion::{excursions, Excursion};
pub use lag::LagModel;
pub use region::{RegionFeature, RegionModel, RegionPlan};
pub use uniform::rank_budget;
pub use window::{windows, WindowExtrema};

pub const MAX_COUNT: u16 = 256;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Direction {
    Max,
    Min,
}

impl Direction {
    // The most extreme 1% of a training recording including all ties.
    // Return the cutoff in score units, and the number of qualifying times.
    fn tail(self, row: &[u16]) -> Result<(u16, usize), String> {
        if row.is_empty() {
            return Err("empty training recording".into());
        }
        let bins = histogram(row.len(), |t| Ok(row[t]))?;
        let mut hits = 0;
        for score in (0..=MAX_COUNT).rev() {
            hits += bins[self.score(score) as usize];
            if hits >= row.len().div_ceil(100) {
                return Ok((score, hits));
            }
        }
        unreachable!("histogram covers all readings")
    }

    // Search in increasing order of desirability. Keep all public values
    // in the original count units, including thresholds and observations.
    fn score(self, count: u16) -> u16 {
        match self {
            Self::Max => count,
            Self::Min => MAX_COUNT - count,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Target {
    /// Use the whole budget unless the absolute limit is measured.
    Best,
    /// Stop at or above this count for Max, at or below for Min.
    Threshold(u16),
    /// Seek the top (Max) or bottom (Min) fraction, counting ties favorably.
    /// Both numbers are in (0, 1]. A smaller cap reduces the confidence.
    Rank { fraction: f64, confidence: f64 },
    /// The caller guarantees that adjacent counts differ by at most
    /// `max_change`. Stop when the worst possible count gap is at most `gap`.
    Bounded { max_change: u16, gap: u16 },
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Policy {
    pub direction: Direction,
    pub budget: usize,
    pub target: Target,
    /// Leave unset for a fresh seed per uniform search. Set to a previous
    /// report's seed to replay it. Bounded searches ignore this field.
    pub seed: Option<u64>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Observation {
    /// Zero-based index in the recording.
    pub time: usize,
    pub count: u16,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StopReason {
    PhysicalLimit,
    Exhausted,
    ThresholdReached,
    /// The planned number of uniform draws was completed.
    RankBudget,
    GapCertified,
    BudgetReached,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Claim {
    /// Best measured value only. Training performance need not transfer.
    Empirical,
    /// Lower bound on the probability of attaining the requested rank
    /// under uniform sampling without replacement on a fixed recording.
    /// This is a property of the sampling plan, not of any particular seed.
    Sampling { fraction: f64, confidence: f64 },
    /// A zero gap certifies an exact optimum. A nonzero gap is in sensor
    /// counts and relies on the physical bound supplied to [Target::Bounded].
    Deterministic { gap: u16 },
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Report<B = Observation> {
    pub best: B,
    pub calls: usize,
    /// Draws uniform over the recording without replacement. Excludes
    /// local, stratified, bounded and sequential probes.
    pub uniform_calls: usize,
    pub stop: StopReason,
    /// Present for threshold searches, even when a stronger stop reason wins.
    pub threshold_hit: Option<bool>,
    pub claim: Claim,
    /// Replay seed for randomized searches, absent for deterministic probes.
    pub seed: Option<u64>,
}

impl Report {
    fn bounded(best: Observation, calls: usize, stop: StopReason, gap: u16) -> Self {
        Self {
            best,
            calls,
            uniform_calls: 0,
            stop,
            threshold_hit: None,
            claim: Claim::Deterministic { gap },
            seed: None,
        }
    }
}

impl Calibration {
    /// Freeze the fitted threshold and cap for use on a new recording.
    pub fn policy(&self) -> Policy {
        Policy::new(
            self.direction,
            self.budget,
            Target::Threshold(self.threshold),
        )
    }
}

impl Policy {
    pub fn new(direction: Direction, budget: usize, target: Target) -> Self {
        Self {
            direction,
            budget,
            target,
            seed: None,
        }
    }

    /// Measure distinct times in `0..len`, up to the call cap. Invalid
    /// settings fail before the first call. A read error or count outside
    /// `0..=256` aborts the search immediately.
    pub fn search(
        self,
        len: usize,
        read: impl FnMut(usize) -> Result<u16, String>,
    ) -> Result<Report, String> {
        self.run(len, None, read)
    }

    /// Start with up to `uniform_budget` distinct uniform draws. Spend any
    /// remaining policy budget on unread neighbors of the best readings
    /// first. This can help with clusters and can miss isolated spikes.
    ///
    /// A [Target::Rank] plan switches to refinement as soon as its planned
    /// draws finish. Its probability uses only the uniform prefix, even if
    /// refinement improves the result. Threshold and physical stops apply
    /// throughout. [Target::Bounded] already chooses probes adaptively and
    /// cannot be combined with this strategy.
    ///
    /// ```
    /// use makoto_learn::extrema::{Direction, Policy, Target};
    /// let counts = [120, 130, 140, 150, 160, 170];
    /// let mut policy = Policy::new(Direction::Max, 5, Target::Best);
    /// policy.seed = Some(7);
    /// let report = policy.search_refined(counts.len(), 2, |t| Ok(counts[t]))?;
    /// assert_eq!((report.uniform_calls, report.calls), (2, 5));
    /// # Ok::<(), String>(())
    /// ```
    pub fn search_refined(
        self,
        len: usize,
        uniform_budget: usize,
        read: impl FnMut(usize) -> Result<u16, String>,
    ) -> Result<Report, String> {
        if uniform_budget == 0 || matches!(self.target, Target::Bounded { .. }) {
            return Err("refinement needs a positive uniform budget and a uniform target".into());
        }
        self.run(len, Some(uniform_budget), read)
    }

    fn run(
        self,
        len: usize,
        uniform_budget: Option<usize>,
        mut read: impl FnMut(usize) -> Result<u16, String>,
    ) -> Result<Report, String> {
        if len == 0 || self.budget == 0 {
            return Err("extrema search needs a nonempty recording and a positive budget".into());
        }
        let checked = |time| checked_read(&mut read, time);
        match self.target {
            Target::Bounded { max_change, gap } => {
                if max_change > MAX_COUNT || gap > MAX_COUNT {
                    return Err("maximum change and count gap must be in 0..=256".into());
                }
                bounded::search(len, self.direction, self.budget, max_change, gap, checked)
            }
            Target::Threshold(t) if t > MAX_COUNT => {
                Err("count threshold must be in 0..=256".into())
            }
            _ => uniform::search(len, self, uniform_budget, checked),
        }
    }
}

fn checked_read(
    read: &mut impl FnMut(usize) -> Result<u16, String>,
    time: usize,
) -> Result<u16, String> {
    let count = read(time)?;
    if count > MAX_COUNT {
        return Err(format!("invalid firing count {count} at time {time}"));
    }
    Ok(count)
}

fn validate_probability(p: f64) -> Result<(), String> {
    if p > 0.0 && p <= 1.0 {
        Ok(())
    } else {
        Err("probability must be in (0, 1]".into())
    }
}
