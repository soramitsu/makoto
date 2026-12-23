//! Give more pilot mass to phases that reliably produce large readings.
use super::{uniform, word, Phases, Pilot, Reading, Report, Sample, Strategy, TunedPlan};

impl Phases {
    // Each row's hits are (time, normalized distance from the endpoint).
    // The phase set was selected using eight bits. We look three bits
    // deeper to distinguish the strongest positions within that set.
    pub(super) fn fit_weights<'a>(
        &mut self,
        budget: usize,
        rows: impl Iterator<Item = (&'a [u16], &'a [(usize, f64)])>,
    ) {
        let mut profiles = Vec::new();
        for (codes, hits) in rows {
            let len = codes.len();
            let mut mass = vec![0.; self.period];
            let (mut total, mut squares, mut count) = (0., 0., 0.);
            for &(t, gap) in hits {
                // Use the exact prefix, even if converting the gap to f64
                // rounded it up to the cutoff.
                if codes[t] >= 11 * 16 {
                    let weight = 1. + (-(budget as f64) * gap).exp();
                    mass[t % self.period] += weight;
                    total += weight;
                    squares += weight * weight;
                    count += 1.;
                }
            }
            // Require evidence from every recording. With no support,
            // preserve exactly the equal-weight search, including its seed.
            if count == 0. {
                profiles.clear();
                break;
            }
            let mut profile = Vec::with_capacity(self.preferred.len());
            for &phase in &self.preferred {
                let exposure = len.saturating_sub(phase).div_ceil(self.period) as f64 / len as f64;
                // Scale the excess by its approximate Poisson deviation,
                // floored at the weight of one average event for sparse bins.
                let scale = (squares * exposure).sqrt().max(total / count);
                profile.push((mass[phase] - total * exposure) / scale);
            }
            profiles.push(profile);
        }
        let n = profiles.len().max(1) as f64;
        let mut weights: Vec<_> = self
            .preferred
            .iter()
            .enumerate()
            .map(|(i, &phase)| {
                let mean = profiles.iter().map(|p| p[i]).sum::<f64>() / n;
                let variance = profiles.iter().map(|p| (p[i] - mean).powi(2)).sum::<f64>() / n;
                let score = mean - 2. * variance.sqrt();
                (phase, score.clamp(-4., 4.).exp())
            })
            .collect();
        let sum = weights.iter().map(|&(_, w)| w).sum::<f64>();
        for (_, weight) in &mut weights {
            *weight /= sum;
        }
        self.weights = weights;
    }

    // Draw a phase in proportion to weight times remaining population,
    // then a uniform time within it. Filtering prefix collisions in the
    // lag search leaves the same law over the remaining eligible times.
    pub(super) fn weighted_times(
        &self,
        len: usize,
        mut seed: u64,
    ) -> impl Iterator<Item = usize> + '_ {
        // Split a fresh stream from the uniform prefix. Each within-phase
        // permutation and the categorical draws use distinct child seeds.
        let mut seed = word(&mut seed) as u64;
        let mut pools: Vec<_> = self
            .weights
            .iter()
            .filter_map(|&(phase, weight)| {
                let n = len.saturating_sub(phase).div_ceil(self.period);
                (n > 0).then(|| (phase, weight, n, uniform::times(n, word(&mut seed) as u64)))
            })
            .collect();
        let fallback = uniform::times(len, word(&mut seed) as u64);
        let mut selector = word(&mut seed) as u64;
        std::iter::from_fn(move || {
            if pools.is_empty() {
                return None;
            }
            let total: f64 = pools.iter().map(|(_, w, n, _)| w * *n as f64).sum();
            let u = (word(&mut selector) >> 11) as f64 / (1u64 << 53) as f64;
            let mut target = u * total;
            let mut i = 0;
            while i + 1 < pools.len() {
                target -= pools[i].1 * pools[i].2 as f64;
                if target < 0. {
                    break;
                }
                i += 1;
            }
            let (phase, _, remaining, times) = &mut pools[i];
            let t = *phase + times.next().expect("nonempty phase") * self.period;
            *remaining -= 1;
            if *remaining == 0 {
                let _ = pools.swap_remove(i);
            }
            Some(t)
        })
        .chain(fallback)
    }
}

impl TunedPlan {
    /// Fitted (phase, normalized per-time weight) pairs, in phase order.
    /// Empty for an all-uniform pilot. Realized shares depend on how many
    /// times remain available in each phase.
    pub fn phase_weights(&self) -> &[(usize, f64)] {
        self.learned_phases.as_ref().map_or(&[], |p| &p.weights)
    }

    /// Keep [Self::search_learned_phases]'s allocation, uniform prefix,
    /// selected phases and lag ranking. Reweight the remaining pilot calls
    /// by the cross-recording consistency of the budget-specific tail scores.
    pub fn search_weighted_phases(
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
                self.learned_phases.as_ref().map(Pilot::Weighted),
            ),
        )
    }
}

#[cfg(test)]
mod tests;
