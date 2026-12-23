use super::{describe, lowest_index, Features, Group, Model, Report, Sample, Value, STRIDES};

/// Information available when predicting the cost of each starting stride.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Predictors {
    /// The original ten pilot features.
    Basic,
    /// Also include the log of one plus the local correlation length in rows.
    Correlation,
}

/// The nearest half of the observations form a window around the winner.
pub(super) fn window(prefix: &[(usize, f64)], winner: usize) -> Option<&[(usize, f64)]> {
    if prefix.len() < 8 {
        return None;
    }
    let count = prefix.len().div_ceil(2).max(8);
    let mut left = prefix.partition_point(|p| p.0 < winner);
    let mut right = left + 1;
    while right - left < count {
        if right == prefix.len()
            || (left > 0 && winner - prefix[left - 1].0 <= prefix[right].0 - winner)
        {
            left -= 1;
        } else {
            right += 1;
        }
    }
    Some(&prefix[left..right])
}

/// Estimate the lag at which the local semivariogram reaches 1 - exp(-1)
/// times the variance. The input is sorted by row and scaled to [0, 1].
pub(super) fn local_length(prefix: &[(usize, f64)], winner: usize) -> Option<f64> {
    let window = window(prefix, winner)?;
    let count = window.len();
    let mean = window.iter().map(|p| p.1).sum::<f64>() / count as f64;
    let variance = window.iter().map(|p| (p.1 - mean).powi(2)).sum::<f64>() / (count - 1) as f64;
    let target = (1. - std::f64::consts::E.recip()) * variance;
    if target == 0. {
        return None;
    }

    // Bin by actual row distance, not by rank in the pilot. Limit the
    // number of partners per point to keep the work linear on long pilots.
    let mut bins = [(0usize, 0., 0.); usize::BITS as usize];
    for (k, &(i, v)) in window.iter().enumerate() {
        for &(j, w) in window[k + 1..].iter().take(16) {
            let lag = j - i;
            let bin = &mut bins[lag.ilog2() as usize];
            bin.0 += 1;
            bin.1 += lag as f64;
            bin.2 += 0.5 * (v - w).powi(2);
        }
    }
    // Pool sparse adjacent bins. Interpolate to the first crossing,
    // starting at zero semivariance at zero lag.
    let (mut pairs, mut distance, mut total) = (0, 0., 0.);
    let (mut lag, mut gamma) = (0., 0.);
    for (n, d, g) in bins {
        pairs += n;
        distance += d;
        total += g;
        if pairs >= 6 {
            let next_lag = distance / pairs as f64;
            let next_gamma = total / pairs as f64;
            if next_gamma >= target {
                return Some(lag + (next_lag - lag) * ((target - gamma) / (next_gamma - gamma)));
            }
            (lag, gamma) = (next_lag, next_gamma);
            (pairs, distance, total) = (0, 0., 0.);
        }
    }
    None
}

/// The choice made before spending any of the refinement budget.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Decision {
    /// Starting stride actually used, in retained rows.
    pub stride: usize,
    /// Lowest predicted cost before the confidence check.
    pub proposed: usize,
    /// Predicted improvement over the static choice, in fractions of range.
    pub gain: f64,
    /// Group jackknife standard error of that predicted difference.
    pub uncertainty: f64,
    /// Local correlation length in rows when requested and estimable.
    pub length: Option<f64>,
}

/// Compare one proposed change against the static policy. The optional
/// gate uses training stability as a heuristic. It provides no calibrated
/// probability of success.
#[derive(Clone, Debug)]
pub struct SwitchModel {
    predictors: Predictors,
    full: Model,
    omitted: Vec<Vec<Model>>,
}

impl SwitchModel {
    /// Each domain gets one vote. Supply at least two independent groups
    /// per domain so a jackknife replicate can omit any complete group.
    pub fn fit(domains: &[&[&Group]], predictors: Predictors) -> Result<Self, String> {
        if domains.is_empty() || domains.iter().any(|groups| groups.len() < 2) {
            return Err("need at least one domain with at least two groups per domain".into());
        }
        let means = domains
            .iter()
            .map(|g| Group::mean(g))
            .collect::<Result<Vec<_>, _>>()?;
        let pooled: Vec<_> = means.iter().collect();
        let full = Model::regress(Group::mean(&pooled)?, predictors);
        let mut omitted = Vec::new();
        for (d, groups) in domains.iter().enumerate() {
            let mut models = Vec::with_capacity(groups.len());
            for i in 0..groups.len() {
                let training: Vec<_> = groups[..i]
                    .iter()
                    .chain(&groups[i + 1..])
                    .copied()
                    .collect();
                let reduced = Group::mean(&training)?;
                let mut sources = pooled.clone();
                sources[d] = &reduced;
                models.push(Model::regress(Group::mean(&sources)?, predictors));
            }
            omitted.push(models);
        }
        Ok(Self {
            predictors,
            full,
            omitted,
        })
    }

    /// Stride with the smallest mean training error for this task.
    pub fn static_stride(&self) -> usize {
        self.full.static_stride()
    }

    fn decide(&self, x: Features, length: Option<f64>, guarded: bool) -> Decision {
        let baseline = lowest_index(self.full.intercept);
        let costs = self.full.costs(x);
        let candidate = lowest_index(costs);
        let gain = costs[baseline] - costs[candidate];
        // Compare the same pair in every replicate. Re-selecting either
        // stride in a replicate would measure a different contrast.
        let mut variance = 0.;
        if candidate != baseline {
            for domain in &self.omitted {
                let (mut mean, mut sum) = (0., 0.);
                for (i, model) in domain.iter().enumerate() {
                    let cost = model.costs(x);
                    let change = cost[baseline] - cost[candidate];
                    let delta = change - mean;
                    mean += delta / (i + 1) as f64;
                    sum += delta * (change - mean);
                }
                let n = domain.len() as f64;
                variance += sum * (n - 1.) / n;
            }
        }
        let uncertainty = variance.max(0.).sqrt();
        let proposed = STRIDES[candidate];
        let stride = if !guarded || gain > 2. * uncertainty {
            proposed
        } else {
            STRIDES[baseline]
        };
        Decision {
            stride,
            proposed,
            gain,
            uncertainty,
            length,
        }
    }

    /// When guarded, require a predicted gain larger than twice the group
    /// jackknife standard error. All pilot observations count as reads.
    pub fn search<R>(
        &self,
        len: usize,
        seed: Option<u64>,
        guarded: bool,
        read: impl FnMut(usize) -> Result<(R, f64), String>,
    ) -> Result<(Decision, Report<Sample<R, f64>>), String> {
        self.search_by(len, seed, guarded, read, |v| v)
    }

    /// Use a finite numeric projection of pilot values while retaining
    /// the native measurement type and ordering throughout the search.
    pub fn search_by<R, V: Value>(
        &self,
        len: usize,
        seed: Option<u64>,
        guarded: bool,
        read: impl FnMut(usize) -> Result<(R, V), String>,
        project: impl FnMut(V) -> f64,
    ) -> Result<(Decision, Report<Sample<R, V>>), String> {
        let mut decision = Decision {
            stride: self.static_stride(),
            proposed: self.static_stride(),
            gain: 0.,
            uncertainty: 0.,
            length: None,
        };
        let (_, report) = self.full.run(len, seed, read, project, |prefix| {
            let (x, length) = describe(
                prefix,
                len,
                self.full.direction,
                self.predictors,
                self.full.sampling,
            );
            decision = self.decide(x, length, guarded);
            decision.stride
        })?;
        Ok((decision, report))
    }
}
