//! Select a phase pilot from whole training recordings. Only the winner's
//! sorted positions and allocation survive fitting.
use super::super::{tune::gap, Direction};
use super::{
    rank, uniform_calls, Phases, Reading, Report, Sample, Strategy, TunedPlan, KEEP, PARTS, PERIOD,
};

const PERIODS: [usize; 6] = [PERIOD, 128, 256, 512, 2048, 4096];
const COUNTS: [usize; 4] = [KEEP, 4, 16, 32];

struct Row {
    len: usize,
    hits: Vec<(usize, f64)>,
}

impl Row {
    fn exposure(&self, period: usize, phase: usize) -> f64 {
        self.len.saturating_sub(phase).div_ceil(period) as f64 / self.len as f64
    }

    // Match the fixed policy's per-recording, exposure-adjusted histogram.
    fn profile(&self, period: usize) -> Vec<f64> {
        let mut bins = vec![0.; period];
        for &(time, _) in &self.hits {
            bins[time % period] += 1.;
        }
        for (i, b) in bins.iter_mut().enumerate() {
            *b = *b / self.hits.len() as f64 - self.exposure(period, i);
        }
        bins
    }

    // Estimate tail density relative to uniform. One unit per endpoint
    // byte stabilizes the estimate when only a handful of readings matter
    // to the maximum. The extra unit places more weight near the endpoint
    // at scale 1/budget, as in the lag allocation objective.
    fn validate(&self, period: usize, order: &[usize], budget: usize, estimates: &mut [Estimate]) {
        let mut mass = vec![0.; period];
        let (mut sum, mut squares) = (0., 0.);
        for &(time, gap) in &self.hits {
            let w = 1. + (-(budget as f64) * gap).exp();
            mass[time % period] += w;
            sum += w;
            squares += w * w;
        }
        for (&count, estimate) in COUNTS.iter().zip(estimates) {
            let Some(mask) = order.get(..count) else {
                continue;
            };
            let f: f64 = mask.iter().map(|&i| self.exposure(period, i)).sum();
            if f == 0. || f == 1. {
                continue;
            }
            let captured: f64 = mask.iter().map(|&i| mass[i]).sum();
            estimate.sum += captured / (sum * f) - 1.;
            // Null variance of weighted mass / f for independent events
            // with probability f. Used as a scale, not a confidence interval.
            estimate.variance += (1. - f) / f * squares / (sum * sum);
            estimate.rows += 1;
        }
    }
}

#[derive(Clone, Copy, Default)]
struct Estimate {
    rows: usize,
    sum: f64,
    variance: f64,
}

impl Estimate {
    fn error(self) -> f64 {
        self.variance.sqrt() / self.rows as f64
    }
}

pub(in super::super) fn fit(
    direction: Direction,
    training: &[&[Reading]],
    codes: &[&[u16]],
    budgets: &[usize],
) -> Vec<Option<Phases>> {
    let mut best = vec![None; budgets.len()];
    let mut rows = Vec::new();
    for (&readings, &features) in training.iter().zip(codes) {
        let hits: Vec<_> = features
            .iter()
            .enumerate()
            .filter(|&(_, &code)| code >= 128)
            .map(|(t, _)| (t, gap(direction, &readings[t])))
            .collect();
        if hits.is_empty() || hits.len() == readings.len() {
            return best;
        }
        rows.push(Row {
            len: readings.len(),
            hits,
        });
    }
    let mut reference = vec![0.; budgets.len()];
    for period in PERIODS {
        let profiles: Vec<_> = rows.iter().map(|row| row.profile(period)).collect();
        let pooled: Vec<f64> = (0..period)
            .map(|i| profiles.iter().map(|v| v[i]).sum())
            .collect();
        let order = rank(&pooled);
        let mut estimates = vec![[Estimate::default(); COUNTS.len()]; budgets.len()];
        for (held, row) in rows.iter().enumerate() {
            // Sum only the other profiles, even for near-ties.
            let fit: Vec<f64> = (0..period)
                .map(|i| {
                    profiles
                        .iter()
                        .enumerate()
                        .filter(|&(j, _)| j != held)
                        .map(|(_, v)| v[i])
                        .sum()
                })
                .collect();
            let validation_order = rank(&fit);
            for (e, &budget) in estimates.iter_mut().zip(budgets) {
                row.validate(period, &validation_order, budget, e);
            }
        }
        for (k, choices) in estimates.iter().enumerate() {
            for (&count, &e) in COUNTS.iter().zip(choices) {
                if e.rows != rows.len() || count > order.len() {
                    continue;
                }
                // Charge a one-standard-error margin for changing the
                // established geometry. Shrink the split toward half when
                // omitting a recording gives a noisy estimate of lift.
                let error = e.error();
                let cost = if period == PERIOD && count == KEEP {
                    reference[k] = error;
                    0.
                } else {
                    error.hypot(reference[k])
                };
                let lift = e.sum / e.rows as f64 - cost;
                for share in 1..=14 {
                    let s = share as f64 / PARTS as f64;
                    let score = s * lift - 2. * error * (s - 0.5).powi(2);
                    let previous = best[k].as_ref().map_or(0., |p: &Phases| p.score);
                    if score > previous + 1e-12 {
                        best[k] = Some(Phases::new(period, &order[..count], share, score));
                    }
                }
            }
        }
    }
    for (selected, &budget) in best.iter_mut().zip(budgets) {
        if let Some(p) = selected {
            p.fit_weights(
                budget,
                codes
                    .iter()
                    .zip(&rows)
                    .map(|(&codes, row)| (codes, row.hits.as_slice())),
            );
        }
    }
    best
}

impl TunedPlan {
    /// Selected period, number of preferred phases and regularized
    /// validation score. All zero means a wholly uniform pilot.
    pub fn phase_settings(&self) -> (usize, usize, f64) {
        self.learned_phases
            .as_ref()
            .map_or((0, 0, 0.), |p| (p.period, p.preferred.len(), p.score))
    }

    /// Global uniform prefix in [Self::search_learned_phases]. The other
    /// pilot calls draw from the fitted positions, with overflow reassigned.
    pub fn learned_uniform_calls(&self, len: usize) -> usize {
        uniform_calls(self.pilot_calls(len), self.learned_phases.as_ref())
    }

    /// Use the period, preferred count and pilot split fitted for this cap.
    /// Align time zero and sampling cadence across recordings. The total
    /// pilot size, lag search, comparison and replay rules match [Self::search_phased].
    pub fn search_learned_phases(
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
            (
                self.allocation,
                self.learned_phases.as_ref().map(super::Pilot::Equal),
            ),
        )
    }
}
