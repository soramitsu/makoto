//! Validate the expected best count at the budget the caller will spend.
use super::{allocation, Direction, RegionModel, Report, MAX_COUNT};
use crate::extrema::{calibration::hit_probability, Histogram, Policy, Target};

/// A frozen budget and either a fitted regional allocation or uniform sampling.
#[derive(Clone, Debug, PartialEq)]
pub struct RegionPlan {
    direction: Direction,
    budget: usize,
    model: Option<RegionModel>,
    validation_gain: f64,
}

impl RegionPlan {
    /// The selected regional sampler. None means uniform over the entire recording.
    pub fn model(&self) -> Option<&RegionModel> {
        self.model.as_ref()
    }

    /// Smallest expected improvement over uniform on any omitted training row,
    /// in sensor counts. Positive means better for either direction. Selection
    /// can inflate this estimate. Uniform has gain zero.
    pub fn validation_gain(&self) -> f64 {
        self.validation_gain
    }

    /// Spend the budget supplied to [RegionModel::fit_for_budget], stopping
    /// early only at a physical limit or exhaustion. Pass a report's seed to replay.
    pub fn search(
        &self,
        len: usize,
        seed: Option<u64>,
        read: impl FnMut(usize) -> Result<u16, String>,
    ) -> Result<Report, String> {
        if let Some(model) = &self.model {
            model.search(len, self.budget, seed, read)
        } else {
            let mut uniform = Policy::new(self.direction, self.budget, Target::Best);
            uniform.seed = seed;
            uniform.search(len, read)
        }
    }
}

// Histograms are indexed by score, so larger is always better. The expected
// best score is the sum over positive thresholds of the chance of reaching
// that threshold. Compute the difference directly, reusing the probability
// between consecutive occupied scores.
fn gains(preferred: &Histogram, other: &Histogram, budget: usize) -> [f64; 2] {
    let n: usize = preferred.iter().sum();
    let m: usize = other.iter().sum();
    let cap = budget.min(n + m);
    let draws = SHARES.map(|share| allocation(cap, n, m, share));
    let mut gain = [0.0; 2];
    let mut delta = [0.0; 2];
    let (mut a, mut b) = (0, 0);
    for score in (1..=MAX_COUNT as usize).rev() {
        if preferred[score] + other[score] > 0 {
            a += preferred[score];
            b += other[score];
            let uniform = hit_probability(n + m, a + b, cap);
            delta = draws.map(|k| {
                let p = hit_probability(n, a, k);
                let q = hit_probability(m, b, cap - k);
                p + (1.0 - p) * q - uniform
            });
        }
        for j in 0..2 {
            gain[j] += delta[j];
        }
    }
    gain
}

// Eighths of the budget spent in the preferred quarter of bins.
const SHARES: [usize; 2] = [3, 4];

impl RegionModel {
    /// Learn the feature and allocation that maximize the worst improvement
    /// in expected best count when leaving each training recording out in turn.
    /// Try 3/8 and 1/2 of the calls in preferred bins. Use uniform sampling
    /// unless the same choice improves every omitted recording.
    ///
    /// Fit on at least two complete recordings. Keep the search recording
    /// separate. Refit if the direction or budget changes.
    pub fn fit_for_budget(
        direction: Direction,
        training: &[&[u16]],
        budget: usize,
    ) -> Result<RegionPlan, String> {
        if budget == 0 {
            return Err("region fitting needs a positive query budget".into());
        }
        let mut plan = RegionPlan {
            direction,
            budget,
            model: None,
            validation_gain: 0.0,
        };
        for candidate in Self::candidates(direction, training)? {
            let mut worst = [f64::INFINITY; 2];
            for (&row, mask) in training.iter().zip(&candidate.omitted) {
                let mut bins = [[0; MAX_COUNT as usize + 1]; 2];
                for (t, &value) in row.iter().enumerate() {
                    let index = candidate.model.feature.bin(t, row.len());
                    bins[usize::from(mask[index])][direction.score(value) as usize] += 1;
                }
                let improvement = gains(&bins[1], &bins[0], budget);
                for j in 0..2 {
                    worst[j] = worst[j].min(improvement[j]);
                }
            }
            for (gain, preferred_eighths) in worst.into_iter().zip(SHARES) {
                // Keep the earlier choice for numerical ties, including uniform.
                if gain > plan.validation_gain + 1e-12 {
                    plan.validation_gain = gain;
                    plan.model = Some(Self {
                        preferred_eighths,
                        ..candidate.model.clone()
                    });
                }
            }
        }
        Ok(plan)
    }
}

#[cfg(test)]
mod tests;
