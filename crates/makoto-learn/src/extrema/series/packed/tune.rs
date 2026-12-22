//! Choose the pilot and regional bonus on omitted training recordings.
use super::{
    feature, Direction, Model, Reading, RegionFeature, RegionModel, Report, Sample, Strategy,
};
use crate::extrema::{lag::priority, LagModel};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Allocation {
    // The uniform fraction in sixteenths.
    share: usize,
    pub(super) bonus: u16,
}

impl Allocation {
    pub(super) const FIXED: Self = Self { share: 8, bonus: 2 };

    pub(super) fn pilot(self, cap: usize) -> usize {
        (cap as u128 * self.share as u128).div_ceil(16) as usize
    }
}

/// A budget-specific packed search fitted without the recording to be queried.
/// Stores the refitted models and allocation, never the training readings.
#[derive(Clone, Debug)]
pub struct TunedPlan {
    pub(super) model: Model,
    pub(super) phases: Option<super::phase::Phases>,
    pub(super) learned_phases: Option<super::phase::Phases>,
    budget: usize,
    pub(super) allocation: Allocation,
    score: f64,
}

impl TunedPlan {
    /// Total query cap requested at fitting time.
    pub fn budget(&self) -> usize {
        self.budget
    }

    /// Uniform calls after capping the total at the available length.
    pub fn pilot_calls(&self, len: usize) -> usize {
        self.allocation.pilot(self.budget.min(len))
    }

    /// Extra weight for positive lift in a preferred source section, in
    /// eighths. For example, 2 multiplies positive lift by 1.25.
    pub fn bonus_eighths(&self) -> u16 {
        self.allocation.bonus
    }

    /// Relative excess tail mass over the fixed allocation in the training
    /// approximation. This is a selection score, not a predicted value gain.
    pub fn score(&self) -> f64 {
        self.score
    }

    /// Use the frozen budget. First observation wins ties in the original
    /// 256-bit readings. Supply the seed from the report to replay.
    pub fn search(
        &self,
        len: usize,
        seed: Option<u64>,
        read: impl FnMut(usize) -> Result<Reading, String>,
    ) -> Result<Report<Sample<(), Reading>>, String> {
        self.model.run(
            Strategy::Weighted,
            len,
            self.budget,
            seed,
            read,
            (self.allocation, None),
        )
    }
}

// The same compressed features and offset order used by LagModel::search.
// A proposal class fixes the source bin, preference flag and signed offset.
struct Proposal {
    rate: i64,
    preferred: bool,
    frequency: f64,
    reward: Vec<f64>,
}

// Exponential upper-tail utility at scale 1/B. Near full scale this
// approximates x^B, proportional to the expected improvement of x over
// the best of B-1 independent uniform [0,1] values. Subtract the row's
// smallest gap in the exponent to avoid underflow on low-valued rows.
pub(super) fn gap(direction: Direction, x: &Reading) -> f64 {
    x.iter().rev().fold(0., |lo, &byte| {
        let b = match direction {
            Direction::Max => !byte,
            Direction::Min => byte,
        };
        (f64::from(b) + lo) / 256.
    })
}

fn proposals(
    direction: Direction,
    row: &[Reading],
    codes: &[u16],
    mask: &[bool],
    lag: &LagModel,
    budgets: &[usize],
) -> Vec<Proposal> {
    let n = row.len();
    let bins = lag.ranked.len();
    let offsets = lag.ranked[0].len();
    let mut classes = Vec::with_capacity(2 * bins * offsets);
    for preferred in [false, true] {
        for choices in &lag.ranked {
            for &(rate, _) in choices {
                classes.push(Proposal {
                    rate,
                    preferred,
                    frequency: 0.,
                    reward: vec![0.; budgets.len()],
                });
            }
        }
    }

    let gaps: Vec<_> = row.iter().map(|x| gap(direction, x)).collect();
    let best = gaps.iter().copied().fold(f64::INFINITY, f64::min);
    let mut counts = vec![0usize; classes.len()];
    let mut weights = vec![0.; n];
    for (k, &budget) in budgets.iter().enumerate() {
        if budget >= n || budget == 1 {
            continue;
        }
        let mut sum = 0.;
        for (w, &g) in weights.iter_mut().zip(&gaps) {
            *w = (-(budget as f64) * (g - best)).exp();
            sum += *w;
        }
        counts.fill(0);
        for (t, &code) in codes.iter().enumerate() {
            let preferred = mask[(t as u128 * mask.len() as u128 / n as u128) as usize];
            let bin = code as usize / 4;
            let start = (bin + bins * usize::from(preferred)) * offsets;
            for (j, &(_, delta)) in lag.ranked[bin].iter().enumerate() {
                if let Some(&weight) = weights.get(t.wrapping_add_signed(delta)) {
                    counts[start + j] += 1;
                    classes[start + j].reward[k] += weight;
                }
            }
        }
        for (class, &count) in classes.iter_mut().zip(&counts) {
            class.frequency = count as f64 / n as f64;
            class.reward[k] = class.reward[k] / sum - class.frequency;
        }
    }
    classes.retain(|c| c.frequency > 0.);
    classes
}

// Each measurement, including a follow-up, generates one set of proposals.
// Approximate the frontier after B measurements by retaining B-p out of B
// sources' worth of proposals. Split ties in proportion to their frequency.
fn frontier(classes: &[Proposal], allocation: Allocation, budget: usize, k: usize) -> f64 {
    let key = |c: &Proposal| priority(c.rate, c.preferred, allocation.bonus);
    let mut ordered: Vec<_> = classes.iter().collect();
    ordered.sort_unstable_by_key(|c| std::cmp::Reverse(key(c)));
    let mut remaining = (budget - allocation.pilot(budget)) as f64 / budget as f64;
    let mut value = 0.;
    for group in ordered.chunk_by(|a, b| key(a) == key(b)) {
        if remaining <= 0. {
            break;
        }
        let frequency: f64 = group.iter().map(|x| x.frequency).sum();
        let reward: f64 = group.iter().map(|x| x.reward[k]).sum();
        value += (remaining / frequency).min(1.) * reward;
        remaining -= frequency;
    }
    value
}

impl Model {
    /// Learn an exploration share and bonus for one budget. See
    /// [Self::fit_for_budgets] to share the validation work across budgets.
    pub fn fit_for_budget(
        direction: Direction,
        training: &[&[Reading]],
        budget: usize,
    ) -> Result<TunedPlan, String> {
        Ok(Self::fit_for_budgets(direction, training, &[budget])?.remove(0))
    }

    /// Select the exploration fraction and positive lag bonus independently
    /// for each budget. Fit lag ranks and section preferences without each
    /// training recording in turn. Score their proposals on the omitted row
    /// using a budget-dependent tail utility. Test uniform shares 6/16,
    /// 7/16 and 8/16 with bonuses 1/8, 2/8 and 3/8. Maximize mean lift
    /// subject to clearing a heuristic margin of 2 * budget / shortest
    /// training length on every validation row. Otherwise keep
    /// [Strategy::Weighted].
    /// Refit on all training rows after selection.
    /// Also fit the optional [TunedPlan::search_learned_phases] pilot.
    /// Returned plans follow the order of the supplied positive budgets.
    /// Keep the recording to be searched entirely out of training.
    pub fn fit_for_budgets(
        direction: Direction,
        training: &[&[Reading]],
        budgets: &[usize],
    ) -> Result<Vec<TunedPlan>, String> {
        if budgets.is_empty() || budgets.contains(&0) {
            return Err("tuning needs positive query budgets".into());
        }
        let rows: Vec<Vec<_>> = training
            .iter()
            .map(|row| row.iter().map(|x| feature(direction, x)).collect())
            .collect();
        let codes: Vec<_> = rows.iter().map(Vec::as_slice).collect();
        let masks =
            RegionModel::omitted_masks(Direction::Max, &codes, RegionFeature::Position(16))?;
        // Every recording is used for both validation and fitting in
        // different folds. Sparse tails on either side limit support.
        let shortest = codes
            .iter()
            .map(|row| row.len())
            .min()
            .expect("validated rows");
        let mut candidates = vec![Allocation::FIXED];
        for share in [6, 7, 8] {
            for bonus in [1, 2, 3] {
                let choice = Allocation { share, bonus };
                if choice != Allocation::FIXED {
                    candidates.push(choice);
                }
            }
        }
        let mut scores = vec![vec![0.; candidates.len()]; budgets.len()];
        for (i, mask) in masks.iter().enumerate() {
            let mut fit = codes.clone();
            fit.remove(i);
            let lag = LagModel::fit(Direction::Max, &fit)?;
            let classes = proposals(direction, training[i], codes[i], mask, &lag, budgets);
            for (k, &budget) in budgets.iter().enumerate() {
                let fixed = frontier(&classes, Allocation::FIXED, budget, k);
                // Under a uniform reference the smallest row contributes
                // roughly N/B units of tail mass. Allow two units of slack.
                let margin = 2. * budget as f64 / shortest as f64;
                for (j, &choice) in candidates.iter().enumerate().skip(1) {
                    let delta = frontier(&classes, choice, budget, k) - fixed;
                    if delta <= margin {
                        scores[k][j] = f64::NEG_INFINITY;
                    } else {
                        scores[k][j] += delta / training.len() as f64;
                    }
                }
            }
        }
        let model = Self::from_features(direction, &codes)?;
        let phases = super::phase::Phases::fit(&codes);
        let learned = super::phase::learn::fit(direction, training, &codes, budgets);
        Ok(budgets
            .iter()
            .zip(scores)
            .zip(learned)
            .map(|((&budget, s), learned_phases)| {
                let mut best = 0;
                for j in 1..s.len() {
                    if s[j] > s[best] + 1e-12 {
                        best = j;
                    }
                }
                TunedPlan {
                    model: model.clone(),
                    phases: phases.clone(),
                    learned_phases,
                    budget,
                    allocation: candidates[best],
                    score: s[best],
                }
            })
            .collect())
    }
}

#[cfg(test)]
mod tests;
