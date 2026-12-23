//! Learn which signed offsets from an observed count predict extreme readings.
use super::{
    checked_read, Claim, Direction, Observation, Policy, RegionModel, Report, StopReason, Target,
    MAX_COUNT,
};
use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashSet};

const OFFSETS: [isize; 18] = [
    -1, 1, -2, 2, -4, 4, -8, 8, -16, 16, -32, 32, -64, 64, -128, 128, -256, 256,
];
const BINS: usize = 65; // Raw counts in bins of four, plus 256.
const PRIOR: f64 = 4096.0;

pub(super) enum Guidance<'a> {
    Uniform,
    RegionalPilot(&'a RegionModel),
    RegionalTies(&'a RegionModel),
    Weighted {
        region: &'a RegionModel,
        pilot: usize,
        bonus_eighths: u16,
    },
}

/// Rank unmeasured neighbors by their learned chance of an extreme count.
/// All pilot and follow-up measurements share a single fixed budget.
#[derive(Clone, Debug)]
pub struct LagModel {
    direction: Direction,
    // Each bin's offsets sorted by decreasing worst training-row lift.
    pub(super) ranked: [Vec<(i64, isize)>; BINS],
}

// Fits i64 even for the largest u16 bonus. A source's multiplier is
// constant for all positive proposals, preserving its sorted offset order.
pub(super) fn priority(rate: i64, preferred: bool, bonus_eighths: u16) -> i64 {
    if rate > 0 && preferred {
        rate * (8 + i64::from(bonus_eighths))
    } else {
        rate * 8
    }
}

impl LagModel {
    /// Estimate conditional tail rates at offsets ±1, ±2, ..., ±256 (powers
    /// of two). Prefer effects that recur across whole training recordings.
    pub fn fit(direction: Direction, training: &[&[u16]]) -> Result<Self, String> {
        if training.is_empty() {
            return Err("lag fitting needs a training recording".into());
        }
        let mut lift = [[f64::INFINITY; OFFSETS.len()]; BINS];
        for &row in training {
            let (cutoff, hits) = direction.tail(row)?;
            let base = hits as f64 / row.len() as f64;
            for (i, &delta) in OFFSETS.iter().enumerate() {
                let mut totals = [(0usize, 0usize); BINS];
                let before = row.iter().skip((-delta).max(0) as usize);
                let after = row.iter().skip(delta.max(0) as usize);
                for (&count, &neighbor) in before.zip(after) {
                    let (n, k) = &mut totals[count as usize / 4];
                    *n += 1;
                    *k += usize::from(direction.score(neighbor) >= cutoff);
                }
                for (bin, (n, k)) in totals.into_iter().enumerate() {
                    // Shrink the conditional rate toward the row's baseline.
                    let excess = (k as f64 - base * n as f64) / (n as f64 + PRIOR);
                    lift[bin][i] = lift[bin][i].min(excess);
                }
            }
        }
        let ranked = lift.map(|rates| {
            let mut choices: Vec<_> = rates
                .into_iter()
                .map(|rate| (rate * 1e12).round() as i64)
                .zip(OFFSETS)
                .collect();
            choices.sort_by_key(|&(rate, _)| Reverse(rate));
            choices
        });
        Ok(Self { direction, ranked })
    }

    /// Sample three quarters uniformly, then try the highest-ranked unused
    /// offsets from all observations. Ties favor the earliest observation.
    /// A physical limit can stop either phase. Supply a report's seed to replay.
    pub fn search(
        &self,
        len: usize,
        budget: usize,
        seed: Option<u64>,
        read: impl FnMut(usize) -> Result<u16, String>,
    ) -> Result<Report, String> {
        self.search_guided(Guidance::Uniform, len, budget, seed, read)
    }

    pub(super) fn search_guided(
        &self,
        guidance: Guidance<'_>,
        len: usize,
        budget: usize,
        seed: Option<u64>,
        read: impl FnMut(usize) -> Result<u16, String>,
    ) -> Result<Report, String> {
        self.search_with_starts(guidance, len, budget, seed, read, (0, std::iter::empty()))
    }

    // Fill the remainder of a mixed pilot before following lag proposals.
    // Starts use the same de-duplication set, meter and heap as follow-ups.
    pub(super) fn search_with_starts(
        &self,
        guidance: Guidance<'_>,
        len: usize,
        budget: usize,
        seed: Option<u64>,
        mut read: impl FnMut(usize) -> Result<u16, String>,
        (total_pilot, mut starts): (usize, impl Iterator<Item = usize>),
    ) -> Result<Report, String> {
        let cap = budget.min(len);
        let pilot = match guidance {
            Guidance::Weighted { pilot, .. } => pilot,
            _ => cap - cap / 4,
        };
        let mut seen = HashSet::new();
        // Keep only the next proposal from each observation in the heap.
        let mut pending = BinaryHeap::new();
        let proposal = |time: usize, bin: usize, order, i: usize| {
            let (rate, delta) = self.ranked[bin][i];
            let rate = match guidance {
                Guidance::Weighted {
                    region,
                    bonus_eighths,
                    ..
                } => priority(rate, region.prefers(time, len), bonus_eighths),
                _ => rate,
            };
            let preferred = match guidance {
                Guidance::RegionalTies(region) => time
                    .checked_add_signed(delta)
                    .is_some_and(|t| region.prefers(t, len)),
                _ => false,
            };
            (rate, preferred, order, time, bin, i)
        };
        let explore = |time| {
            let count = checked_read(&mut read, time)?;
            seen.insert(time);
            pending.push(proposal(time, count as usize / 4, Reverse(seen.len()), 0));
            Ok(count)
        };
        let mut result = match guidance {
            Guidance::RegionalPilot(region) => region.search(len, pilot, seed, explore)?,
            _ => {
                let mut policy = Policy::new(self.direction, pilot, Target::Best);
                policy.seed = seed;
                policy.search(len, explore)?
            }
        };
        while seen.len() < cap && result.stop != StopReason::PhysicalLimit {
            let time = if seen.len() < total_pilot {
                starts
                    .find(|&t| t < len && seen.insert(t))
                    .expect("pilot covers remaining times")
            } else {
                // ±1 ensures an edge from a measured time to an unmeasured one.
                let (_, _, order, from, bin, i) = pending.pop().expect("unmeasured neighbor");
                let choices = &self.ranked[bin];
                if i + 1 < choices.len() {
                    pending.push(proposal(from, bin, order, i + 1));
                }
                let Some(time) = from.checked_add_signed(choices[i].1) else {
                    continue;
                };
                if time >= len || !seen.insert(time) {
                    continue;
                }
                time
            };
            let count = checked_read(&mut read, time)?;
            result.calls += 1;
            let score = self.direction.score(count);
            if score > self.direction.score(result.best.count) {
                result.best = Observation { time, count };
            }
            if score == MAX_COUNT || result.calls == len {
                result.stop = if score == MAX_COUNT {
                    StopReason::PhysicalLimit
                } else {
                    StopReason::Exhausted
                };
                result.claim = Claim::Deterministic { gap: 0 };
                break;
            }
            pending.push(proposal(time, count as usize / 4, Reverse(seen.len()), 0));
        }
        Ok(result)
    }
}

#[cfg(test)]
mod tests;
