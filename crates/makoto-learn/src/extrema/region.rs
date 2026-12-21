//! Learn a fixed-budget allocation from repeatable patterns in past recordings.
use super::{checked_read, uniform, Claim, Direction, Observation, Report, StopReason, MAX_COUNT};
use crate::minimize::word;
use std::hash::{BuildHasher, RandomState};

/// Time coordinates available before any measurements on the new recording.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RegionFeature {
    /// Equal fractions of recording duration.
    Position(usize),
    /// Remainders modulo the period, aligned to time zero.
    Phase(usize),
}

impl RegionFeature {
    fn bins(self) -> usize {
        match self {
            Self::Position(n) | Self::Phase(n) => n,
        }
    }

    fn bin(self, t: usize, len: usize) -> usize {
        match self {
            Self::Position(n) => (t as u128 * n as u128 / len as u128) as usize,
            Self::Phase(n) => t % n,
        }
    }

    // The indices in a bin are first + stride * j for 0 <= j < size.
    fn range(self, i: usize, len: usize) -> (usize, usize, usize) {
        match self {
            Self::Position(n) => {
                let edge = |j: usize| (len as u128 * j as u128).div_ceil(n as u128) as usize;
                (edge(i), 1, edge(i + 1) - edge(i))
            }
            Self::Phase(n) => (i, n, len.saturating_sub(i).div_ceil(n)),
        }
    }
}

use RegionFeature::{Phase, Position};
const FEATURES: [RegionFeature; 6] = [
    Position(16),
    Position(64),
    Phase(16),
    Phase(64),
    Phase(256),
    Phase(1024),
];

/// Opt-in two-stratum sampler. Training uses whole past recordings. Only the
/// length, learned bin membership and requested measurements are needed at run time.
/// A preference for a time region is empirical and may hurt on a new recording.
#[derive(Clone, Debug, PartialEq)]
pub struct RegionModel {
    direction: Direction,
    feature: RegionFeature,
    preferred: Vec<bool>,
    validation_gain: f64,
}

// Record the mass above a recording's own 99th percentile (including ties).
// An event exactly at the cutoff gets weight one. More extreme values get
// one extra unit per count. Equal recording weights prevent long rows dominating.
struct Profile {
    len: usize,
    mass: Vec<f64>,
}

impl Profile {
    fn fit(direction: Direction, row: &[u16]) -> Result<Self, String> {
        let (cutoff, _) = direction.tail(row)?;
        let mut mass = vec![0.0; FEATURES.iter().map(|f| f.bins()).sum()];
        let mut total = 0.0;
        for (time, &value) in row.iter().enumerate() {
            let score = direction.score(value);
            if score < cutoff {
                continue;
            }
            let weight = f64::from(score - cutoff + 1);
            total += weight;
            let mut offset = 0;
            for feature in FEATURES {
                mass[offset + feature.bin(time, row.len())] += weight;
                offset += feature.bins();
            }
        }
        for x in &mut mass {
            *x /= total;
        }
        Ok(Self {
            len: row.len(),
            mass,
        })
    }
}

fn top_quarter(scores: &[f64]) -> Vec<bool> {
    let mut order: Vec<_> = (0..scores.len()).collect();
    order.sort_by(|&a, &b| scores[b].total_cmp(&scores[a]));
    let mut mask = vec![false; scores.len()];
    for &i in &order[..scores.len() / 4] {
        mask[i] = true;
    }
    mask
}

impl RegionModel {
    /// Fit separately for maxima and minima. For each candidate, learn the
    /// preferred quarter of bins from all but one row. Choose the candidate
    /// with the highest mean excess tail mass on omitted rows, then refit.
    /// Requires two or more nonempty recordings aligned to the same origin.
    pub fn fit(direction: Direction, training: &[&[u16]]) -> Result<Self, String> {
        if training.len() < 2 {
            return Err("region fitting needs at least two training recordings".into());
        }
        let profiles = training
            .iter()
            .map(|row| Profile::fit(direction, row))
            .collect::<Result<Vec<_>, _>>()?;
        let mut offset = 0;
        let mut best = None;
        for feature in FEATURES {
            let n = feature.bins();
            let mut pooled = vec![0.0; n];
            let mut excess = Vec::new();
            for p in &profiles {
                let values: Vec<_> = (0..n)
                    .map(|i| {
                        let share = feature.range(i, p.len).2 as f64 / p.len as f64;
                        p.mass[offset + i] - share
                    })
                    .collect();
                for (sum, x) in pooled.iter_mut().zip(&values) {
                    *sum += x;
                }
                excess.push(values);
            }
            offset += n;
            let mut gain = 0.0;
            for held in &excess {
                let train: Vec<_> = pooled.iter().zip(held).map(|(all, x)| all - x).collect();
                let mask = top_quarter(&train);
                gain += held
                    .iter()
                    .zip(mask)
                    .filter_map(|(&value, take)| take.then_some(value))
                    .sum::<f64>();
            }
            let validation_gain = gain / profiles.len() as f64;
            if best
                .as_ref()
                .is_none_or(|m: &Self| validation_gain > m.validation_gain)
            {
                best = Some(Self {
                    direction,
                    feature,
                    preferred: top_quarter(&pooled),
                    validation_gain,
                });
            }
        }
        Ok(best.expect("nonempty feature family"))
    }

    pub fn feature(&self) -> RegionFeature {
        self.feature
    }

    /// Mean share of weighted tail events in the preferred bins minus their
    /// time share, during training validation. Selection biases this upward.
    pub fn validation_gain(&self) -> f64 {
        self.validation_gain
    }

    /// Inspect the fitted allocation without measuring a new count.
    pub fn prefers(&self, time: usize, len: usize) -> bool {
        time < len && self.preferred[self.feature.bin(time, len)]
    }

    /// Number of preferred probes planned before any physical-limit stop.
    pub fn preferred_calls(&self, len: usize, budget: usize) -> usize {
        let size: usize = self
            .preferred
            .iter()
            .enumerate()
            .filter(|(_, take)| **take)
            .map(|(i, _)| self.feature.range(i, len).2)
            .sum();
        let cap = budget.min(len);
        cap.div_ceil(2)
            .min(size)
            .max(cap.saturating_sub(len - size))
    }

    /// Spend half the calls on the preferred quarter of bins and half on
    /// the rest, reallocating if either group is exhausted. Both groups are
    /// sampled without replacement. No draw is uniform over the whole row.
    pub fn search(
        &self,
        len: usize,
        budget: usize,
        seed: Option<u64>,
        mut read: impl FnMut(usize) -> Result<u16, String>,
    ) -> Result<Report, String> {
        if len == 0 || budget == 0 {
            return Err("region search needs a nonempty recording and a positive budget".into());
        }
        let seed = seed.unwrap_or_else(|| RandomState::new().hash_one(()));
        let mut state = seed;
        let cap = budget.min(len);
        let preferred = self.preferred_calls(len, cap);
        let mut best = None;
        let mut calls = 0;
        for (take, draws) in [(true, preferred), (false, cap - preferred)] {
            // Map a uniformly drawn rank to a time by binary search over
            // bin boundaries. Space is O(bins + calls), independent of len.
            let mut ranges = Vec::new();
            let mut size = 0;
            for (i, &selected) in self.preferred.iter().enumerate() {
                if selected == take {
                    let (first, stride, count) = self.feature.range(i, len);
                    if count != 0 {
                        ranges.push((size, first, stride));
                        size += count;
                    }
                }
            }
            for rank in uniform::times(size, word(&mut state) as u64).take(draws) {
                let i = ranges.partition_point(|&(start, _, _)| start <= rank) - 1;
                let (start, first, stride) = ranges[i];
                let time = first + (rank - start) * stride;
                let count = checked_read(&mut read, time)?;
                calls += 1;
                let score = self.direction.score(count);
                let winner = best.get_or_insert(Observation { time, count });
                if score > self.direction.score(winner.count) {
                    *winner = Observation { time, count };
                }
                if score == MAX_COUNT {
                    break;
                }
            }
            if best.is_some_and(|b| self.direction.score(b.count) == MAX_COUNT) {
                break;
            }
        }
        let best = best.expect("positive budget and length");
        let stop = if self.direction.score(best.count) == MAX_COUNT {
            StopReason::PhysicalLimit
        } else if calls == len {
            StopReason::Exhausted
        } else {
            StopReason::BudgetReached
        };
        Ok(Report {
            best,
            calls,
            uniform_calls: 0,
            stop,
            threshold_hit: None,
            seed: Some(seed),
            claim: if stop == StopReason::BudgetReached {
                Claim::Empirical
            } else {
                Claim::Deterministic { gap: 0 }
            },
        })
    }
}

#[cfg(test)]
mod tests;
