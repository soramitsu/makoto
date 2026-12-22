//! Learn where to measure an unsigned 256-bit reading. A compact feature
//! guides the probes. Only the original bytes decide the winner.
//!
//! ```
//! use makoto_learn::extrema::{Direction, series::packed::{Model, Strategy}};
//!
//! let past = [[0x10; 32], [0x80; 32], [0x70; 32]];
//! let other = [[0x11; 32], [0xf0; 32], [0x71; 32]];
//! let model = Model::fit(Direction::Max, &[&past, &other])?;
//! let fresh = [[0x01; 32], [0x90; 32], [0x05; 32], [0x20; 32]];
//! let result = model.search(Strategy::Combined, fresh.len(), 4, Some(42),
//!                           |t| Ok(fresh[t]))?;
//! assert_eq!(result.best.index, 1);
//! assert_eq!(result.best.value, fresh[1]);
//! # Ok::<(), String>(())
//! ```

use super::{Direction, Report, Sample};
use crate::extrema::{lag::Guidance, CombinedModel, RegionFeature, RegionModel};
use std::hash::{BuildHasher, RandomState};

mod phase;
mod tune;
pub use tune::TunedPlan;

/// Most significant byte first.
pub type Reading = [u8; 32];

/// Allocation of a single budget over distinct times.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Strategy {
    /// Use the learned regional allocation for all calls.
    Region,
    /// Uniform pilot, then learned offsets.
    Lag,
    /// Regional pilot, then learned offsets.
    Combined,
    /// Uniform pilot, then prefer regional targets among tied offset proposals.
    Tiebreak,
    /// Half uniform, then favor positive lag predictions from learned sections.
    Weighted,
    /// Same split as Weighted, with the original lag ranking.
    HalfLag,
}

/// The lag and region models share a feature scale fixed before any probes.
#[derive(Clone, Debug)]
pub struct Model {
    direction: Direction,
    learned: CombinedModel,
    sections: RegionModel,
}

// Orient both objectives toward larger codes. Each additional leading one
// halves the distance to the favorable endpoint. Subdivide that interval by
// the four bits after the first zero. Even a saturated code (255) falls short
// of the count planner's physical stop (256).
fn feature(direction: Direction, value: &Reading) -> u16 {
    let prefix = u32::from_be_bytes(value[..4].try_into().unwrap());
    let x = match direction {
        Direction::Max => prefix,
        Direction::Min => !prefix,
    };
    let ones = x.leading_ones();
    if ones >= 16 {
        return 255;
    }
    let fraction = (x >> (27 - ones)) & 15;
    (16 * ones + fraction) as u16
}

impl Model {
    /// Learn from at least two nonempty recordings aligned to a common
    /// origin. Exclude the recording to be searched. No training data or
    /// per-time scores are retained in the model.
    pub fn fit(direction: Direction, training: &[&[Reading]]) -> Result<Self, String> {
        let rows: Vec<Vec<_>> = training
            .iter()
            .map(|row| row.iter().map(|x| feature(direction, x)).collect())
            .collect();
        let training: Vec<_> = rows.iter().map(Vec::as_slice).collect();
        Self::from_features(direction, &training)
    }

    fn from_features(direction: Direction, training: &[&[u16]]) -> Result<Self, String> {
        Ok(Self {
            direction,
            learned: CombinedModel::fit(Direction::Max, training)?,
            sections: RegionModel::fit_feature(
                Direction::Max,
                training,
                RegionFeature::Position(16),
            )?,
        })
    }

    /// Inspect the time bins for Region, Combined and Tiebreak.
    pub fn region(&self) -> &RegionModel {
        self.learned.region()
    }

    /// Source sections used by [Strategy::Weighted]. Positive lag lift from
    /// the preferred four of sixteen sections receives a 25% boost.
    pub fn sections(&self) -> &RegionModel {
        &self.sections
    }

    /// Measure exactly `min(len, budget)` readings on success. Weighted and HalfLag
    /// reserve half the calls for adaptive probes. Lag, Combined and
    /// Tiebreak reserve one quarter. Both fractions round down.
    /// The first measured winner is retained on exact ties. Only exhaustion
    /// certifies the optimum. Supply the reported seed to replay a search.
    pub fn search(
        &self,
        strategy: Strategy,
        len: usize,
        budget: usize,
        seed: Option<u64>,
        read: impl FnMut(usize) -> Result<Reading, String>,
    ) -> Result<Report<Sample<(), Reading>>, String> {
        self.run(
            strategy,
            len,
            budget,
            seed,
            read,
            (tune::Allocation::FIXED, None),
        )
    }

    fn run(
        &self,
        strategy: Strategy,
        len: usize,
        budget: usize,
        seed: Option<u64>,
        mut read: impl FnMut(usize) -> Result<Reading, String>,
        (allocation, phases): (tune::Allocation, Option<phase::Pilot<'_>>),
    ) -> Result<Report<Sample<(), Reading>>, String> {
        let mut best: Option<Sample<(), Reading>> = None;
        let observe = |index| {
            let value = read(index)?;
            if best.as_ref().is_none_or(|b| match self.direction {
                Direction::Max => value > b.value,
                Direction::Min => value < b.value,
            }) {
                best = Some(Sample {
                    index,
                    record: (),
                    value,
                });
            }
            Ok(feature(self.direction, &value))
        };
        let plan = match strategy {
            Strategy::Region => self.region().search(len, budget, seed, observe),
            Strategy::Lag => self.learned.lag().search(len, budget, seed, observe),
            Strategy::Combined => self.learned.search(len, budget, seed, observe),
            Strategy::Tiebreak => self.learned.search_tiebreak(len, budget, seed, observe),
            Strategy::Weighted | Strategy::HalfLag => {
                let pilot = allocation.pilot(len.min(budget));
                let seed = seed.unwrap_or_else(|| RandomState::new().hash_one(()));
                let starts = phases.into_iter().flat_map(|p| p.times(len, seed));
                self.learned.lag().search_with_starts(
                    Guidance::Weighted {
                        region: &self.sections,
                        pilot: phase::uniform_calls(pilot, phases.map(phase::Pilot::phases)),
                        bonus_eighths: if strategy == Strategy::HalfLag {
                            0
                        } else {
                            allocation.bonus
                        },
                    },
                    len,
                    budget,
                    Some(seed),
                    observe,
                    (pilot, starts),
                )
            }
        }?;
        Ok(Report {
            best: best.expect("successful search measured at least one reading"),
            calls: plan.calls,
            uniform_calls: plan.uniform_calls,
            stop: plan.stop,
            seed: plan.seed,
            threshold_hit: None,
            claim: plan.claim,
        })
    }
}

#[cfg(test)]
mod tests;
