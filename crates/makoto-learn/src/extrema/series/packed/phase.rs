//! Start some lag searches in phases with excess tail mass.
use super::{Reading, Report, Sample, Strategy, TunedPlan};
use crate::{extrema::uniform, minimize::word};

pub(super) mod learn;
mod weights;

const PERIOD: usize = 1024;
const KEEP: usize = 8;
const PARTS: usize = 16;

#[derive(Clone, Debug)]
pub(super) struct Phases {
    period: usize,
    preferred: Vec<usize>,
    share: usize,
    score: f64,
    weights: Vec<(usize, f64)>,
}

#[derive(Clone, Copy)]
pub(super) enum Pilot<'a> {
    Equal(&'a Phases),
    Weighted(&'a Phases),
}

impl<'a> Pilot<'a> {
    pub(super) fn phases(self) -> &'a Phases {
        match self {
            Self::Equal(p) | Self::Weighted(p) => p,
        }
    }

    pub(super) fn times(self, len: usize, seed: u64) -> Box<dyn Iterator<Item = usize> + 'a> {
        match self {
            Self::Weighted(p) if p.weights.windows(2).any(|pair| pair[0].1 != pair[1].1) => {
                Box::new(p.weighted_times(len, seed))
            }
            _ => Box::new(self.phases().times(len, seed)),
        }
    }
}

impl Phases {
    pub(super) fn fit(rows: &[&[u16]]) -> Option<Self> {
        let mut scores = [0.; PERIOD];
        for row in rows {
            // For either direction, code >= 128 means the first eight
            // bits match the favorable endpoint.
            let mut hits = [0usize; PERIOD];
            let mut total = 0;
            for (t, &code) in row.iter().enumerate() {
                if code >= 128 {
                    hits[t % PERIOD] += 1;
                    total += 1;
                }
            }
            if total == 0 || total == row.len() {
                return None;
            }
            for (i, score) in scores.iter_mut().enumerate() {
                let size = row.len().saturating_sub(i).div_ceil(PERIOD);
                *score += hits[i] as f64 / total as f64 - size as f64 / row.len() as f64;
            }
        }
        let order = rank(&scores);
        (order.len() >= KEEP).then(|| Self::new(PERIOD, &order[..KEEP], PARTS / 2, 0.))
    }

    fn new(period: usize, positions: &[usize], share: usize, score: f64) -> Self {
        let mut preferred = positions.to_vec();
        preferred.sort_unstable();
        Self {
            period,
            preferred,
            share,
            score,
            weights: Vec::new(),
        }
    }

    // The final, partial cycle contains only a prefix of these sorted
    // phases. A second permutation covers the row if the pool runs dry.
    pub(super) fn times(&self, len: usize, mut seed: u64) -> impl Iterator<Item = usize> + '_ {
        let keep = self.preferred.len();
        let size =
            len / self.period * keep + self.preferred.partition_point(|&i| i < len % self.period);
        uniform::times(size, word(&mut seed) as u64)
            .map(move |r| r / keep * self.period + self.preferred[r % keep])
            .chain(uniform::times(len, word(&mut seed) as u64))
    }
}

fn rank(scores: &[f64]) -> Vec<usize> {
    let mut order: Vec<_> = (0..scores.len()).filter(|&i| scores[i] > 0.).collect();
    order.sort_by(|&a, &b| scores[b].total_cmp(&scores[a]));
    order
}

pub(super) fn uniform_calls(pilot: usize, phases: Option<&Phases>) -> usize {
    if let Some(p) = phases {
        pilot - (pilot as u128 * p.share as u128 / PARTS as u128) as usize
    } else {
        pilot
    }
}

impl TunedPlan {
    /// Number of globally uniform draws in [Self::search_phased].
    pub fn phased_uniform_calls(&self, len: usize) -> usize {
        uniform_calls(self.pilot_calls(len), self.phases.as_ref())
    }

    /// Keep the learned lag allocation and source bonus. Spend half the
    /// pilot (rounded down) on learned phases of a 1024-step cycle. Use
    /// aligned recordings. Without enough tail support, use [Self::search].
    /// Only the uniform prefix counts toward the report's uniform calls.
    pub fn search_phased(
        &self,
        len: usize,
        seed: Option<u64>,
        read: impl FnMut(usize) -> Result<Reading, String>,
    ) -> Result<Report<Sample<(), Reading>>, String> {
        self.model.run(
            Strategy::Weighted,
            len,
            self.budget(),
            seed,
            read,
            (self.allocation, self.phases.as_ref().map(Pilot::Equal)),
        )
    }
}

#[cfg(test)]
mod tests;
