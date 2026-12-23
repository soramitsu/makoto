//! Predict a starting stride after reading one quarter of a search budget.
//!
//! Each training example pairs the same random prefix with the errors of
//! all eight continuations. Fit on whole groups, keeping related traces
//! together. At search time only paid readings and their indices are used.
//! [SwitchModel] also supports a local correlation length estimate and
//! switching only when a proposed gain exceeds its training uncertainty.
//!
//! ```
//! use makoto_learn::extrema::{Direction, series::multiscale::pilot::{Group, Model}};
//!
//! let past: Vec<_> = (0..4096).map(|i| (i as f64 / 100.).sin()).collect();
//! let group = Group::measure(Direction::Max, 64, &[&past], &[101, 102, 103])?;
//! let model = Model::fit(&[&group])?;
//! let (stride, report) = model.search(8000, Some(7), |i| Ok((i, (i as f64 / 50.).sin())))?;
//! assert_eq!((report.uniform_calls, report.calls), (16, 64));
//! assert!(stride.is_power_of_two());
//! # Ok::<(), String>(())
//! ```

use super::{Direction, Goal, Plan, Report, Sample, Strategy, Value};

mod confidence;
mod sampling;
pub use confidence::{Decision, Predictors, SwitchModel};
pub(super) use sampling::estimate;
pub use sampling::{Sampling, LAGS};

/// Candidate starting distances in retained rows.
pub const STRIDES: [usize; 8] = [16, 32, 64, 128, 256, 512, 1024, 2048];

const BASIC: usize = 10;
const N: usize = BASIC + 1;
type Features = [f64; N];
type Costs = [f64; STRIDES.len()];

// Use the same orientation for minima and maxima. Range normalization
// here uses only the pilot, even when training on a complete recording.
fn describe(
    prefix: &mut [(usize, f64)],
    len: usize,
    direction: Direction,
    predictors: Predictors,
    sampling: Sampling,
) -> (Features, Option<f64>) {
    let n = prefix.len();
    if direction == Direction::Min {
        for (_, v) in prefix.iter_mut() {
            *v = -*v;
        }
    }
    prefix.sort_by(|a, b| b.1.total_cmp(&a.1));
    let (winner, hi) = prefix[0];
    let lo = prefix[n - 1].1;
    if hi == lo {
        return ([0.0; N], None);
    }
    let scale = if (hi - lo).is_finite() { 1.0 } else { 0.5 };
    let span = hi * scale - lo * scale;
    for (_, v) in prefix.iter_mut() {
        *v = (*v * scale - lo * scale) / span;
    }
    let gap = 1.0 - prefix[1].1;
    let mean = prefix.iter().map(|p| p.1).sum::<f64>() / n as f64;
    let width = prefix[n / 4].1 - prefix[3 * n / 4].1;
    let median = prefix[n / 2].1;
    let pos = winner as f64 / len as f64;
    let separation = winner.abs_diff(prefix[1].0) as f64 / len as f64;
    let top = &prefix[..n.min(4)];
    let spread = top.iter().map(|p| winner.abs_diff(p.0) as f64).sum::<f64>()
        / (len as f64 * top.len() as f64);
    prefix.sort_unstable_by_key(|p| p.0);
    let variation = prefix
        .windows(2)
        .map(|w| (w[1].1 - w[0].1).abs())
        .sum::<f64>()
        / (n - 1) as f64;
    let mut nearest = (usize::MAX, 0.0);
    for &(i, value) in prefix.iter() {
        if i != winner && i.abs_diff(winner) < nearest.0 {
            nearest = (i.abs_diff(winner), value);
        }
    }
    let length = match predictors {
        Predictors::Basic => None,
        Predictors::Correlation => match sampling {
            Sampling::Uniform => confidence::local_length(prefix, winner),
            _ => confidence::window(prefix, winner).and_then(sampling::estimate),
        },
    };
    let x = [
        gap,
        mean,
        width,
        median,
        pos,
        pos.min(1.0 - pos),
        separation,
        spread,
        variation,
        nearest.1,
        length.map_or(0.0, |lag| lag.ln_1p()),
    ];
    (x, length)
}

/// Sufficient statistics for one star, participant or event. No training
/// samples are retained. Recordings within a group receive equal weight.
#[derive(Clone, Debug)]
pub struct Group {
    sampling: Sampling,
    direction: Direction,
    budget: usize,
    x: Features,
    y: Costs,
    xx: [Features; N],
    xy: [Costs; N],
}

impl Group {
    fn empty(direction: Direction, budget: usize) -> Self {
        Self {
            sampling: Sampling::Uniform,
            direction,
            budget,
            x: [0.; N],
            y: [0.; STRIDES.len()],
            xx: [[0.; N]; N],
            xy: [[0.; STRIDES.len()]; N],
        }
    }

    /// Simulate the fixed searches with matched seeds. Labels use the
    /// exhaustive optimum and full range only on these training traces.
    pub fn measure(
        direction: Direction,
        budget: usize,
        recordings: &[&[f64]],
        seeds: &[u64],
    ) -> Result<Self, String> {
        Self::measure_with(direction, budget, recordings, seeds, Sampling::Uniform)
    }

    /// Train every continuation using the requested pilot design. The fit
    /// retains that design for inference on previously unseen recordings.
    pub fn measure_with(
        direction: Direction,
        budget: usize,
        recordings: &[&[f64]],
        seeds: &[u64],
        sampling: Sampling,
    ) -> Result<Self, String> {
        if recordings.is_empty() || seeds.is_empty() || budget == 0 {
            return Err("expected a positive budget, training recordings and seeds".into());
        }
        let mut group = Self::empty(direction, budget);
        group.sampling = sampling;
        let pilot = budget.div_ceil(4);
        let mut plan = Plan::new(direction, budget, Goal::Best);
        plan.strategy = Strategy::Refined {
            uniform_budget: pilot,
        };
        let weight = 1.0 / recordings.len() as f64 / seeds.len() as f64;
        for &values in recordings {
            if values.is_empty() || !values.iter().all(|v| v.is_finite()) {
                return Err("expected nonempty finite training data".into());
            }
            let lo = values.iter().copied().fold(f64::INFINITY, f64::min);
            let hi = values.iter().copied().fold(f64::NEG_INFINITY, f64::max);
            if lo == hi || budget >= values.len() {
                continue;
            }
            let best = if direction == Direction::Max { hi } else { lo };
            let scale = if (hi - lo).is_finite() { 1.0 } else { 0.5 };
            let span = hi * scale - lo * scale;
            let mut prefix = Vec::with_capacity(pilot);
            for &seed in seeds {
                prefix.clear();
                let indices = sampling.positions(values.len(), pilot, seed);
                prefix.extend(indices.iter().map(|&i| (i, values[i])));
                plan.seed = Some(seed);
                let mut costs = [0.; STRIDES.len()];
                for (cost, stride) in costs.iter_mut().zip(STRIDES) {
                    let result = plan.run_with_pilot(
                        values.len(),
                        None,
                        |n, _| (sampling.anchors(n), indices.iter().copied()),
                        |_, _, _| Ok(stride),
                        |i| Ok(((), values[i])),
                    )?;
                    *cost = (best * scale - result.best.value * scale).abs() / span;
                }
                // Measure the superset once so the two fits use exactly
                // the same observed prefixes and continuation costs.
                let (x, _) = describe(
                    &mut prefix,
                    values.len(),
                    direction,
                    Predictors::Correlation,
                    sampling,
                );
                for (i, &xi) in x.iter().enumerate() {
                    group.x[i] += weight * xi;
                    for (v, xj) in group.xx[i].iter_mut().zip(x) {
                        *v += weight * xi * xj;
                    }
                    for (v, y) in group.xy[i].iter_mut().zip(costs) {
                        *v += weight * xi * y;
                    }
                }
                for (v, y) in group.y.iter_mut().zip(costs) {
                    *v += weight * y;
                }
            }
        }
        Ok(group)
    }

    /// Average groups before fitting to give a whole source domain one vote.
    pub fn mean(groups: &[&Self]) -> Result<Self, String> {
        let first = groups.first().ok_or("missing training groups")?;
        let mut mean = Self::empty(first.direction, first.budget);
        mean.sampling = first.sampling;
        let add = |v: &mut f64, x: f64| *v += x / groups.len() as f64;
        for g in groups {
            if g.sampling != first.sampling {
                return Err("training groups need the same pilot design".into());
            }
            if g.direction != first.direction || g.budget != first.budget {
                return Err("training groups need the same direction and budget".into());
            }
            mean.x.iter_mut().zip(g.x).for_each(|(v, x)| add(v, x));
            mean.y.iter_mut().zip(g.y).for_each(|(v, x)| add(v, x));
            for i in 0..N {
                mean.xx[i]
                    .iter_mut()
                    .zip(g.xx[i])
                    .for_each(|(v, x)| add(v, x));
                mean.xy[i]
                    .iter_mut()
                    .zip(g.xy[i])
                    .for_each(|(v, x)| add(v, x));
            }
        }
        Ok(mean)
    }
}

/// One linear prediction of normalized error per stride. The intercepts
/// alone give a matched static control with the same pilot design and budget.
#[derive(Clone, Debug)]
pub struct Model {
    sampling: Sampling,
    direction: Direction,
    budget: usize,
    center: Features,
    scale: Features,
    intercept: Costs,
    slopes: [Costs; N],
}

fn lowest_index(costs: Costs) -> usize {
    (0..STRIDES.len())
        .min_by(|&a, &b| costs[a].total_cmp(&costs[b]))
        .unwrap()
}

impl Model {
    /// Fit ridge regressions with equal group weights. The penalty applies
    /// only to the standardized features, leaving the mean costs unchanged.
    pub fn fit(groups: &[&Group]) -> Result<Self, String> {
        Ok(Self::regress(Group::mean(groups)?, Predictors::Basic))
    }

    fn regress(g: Group, predictors: Predictors) -> Self {
        let n = match predictors {
            Predictors::Basic => BASIC,
            Predictors::Correlation => N,
        };
        let scale: Features =
            std::array::from_fn(|i| (g.xx[i][i] - g.x[i].powi(2)).max(0.0).sqrt().max(0.02));
        let mut a = [[0.; N]; N];
        let mut b = [[0.; STRIDES.len()]; N];
        for i in 0..n {
            for j in 0..n {
                a[i][j] = (g.xx[i][j] - g.x[i] * g.x[j]) / (scale[i] * scale[j]);
            }
            a[i][i] += 0.5;
            for (j, y) in g.y.iter().enumerate() {
                b[i][j] = (g.xy[i][j] - g.x[i] * y) / scale[i];
            }
        }
        // The ridge penalty makes the covariance positive definite. Solve
        // all eight right hand sides with the same elimination steps.
        for i in 0..n {
            let pivot = a[i][i];
            for v in &mut a[i] {
                *v /= pivot;
            }
            for v in &mut b[i] {
                *v /= pivot;
            }
            let (row, rhs) = (a[i], b[i]);
            for j in 0..n {
                if i != j {
                    let factor = a[j][i];
                    for (v, u) in a[j].iter_mut().zip(row) {
                        *v -= factor * u;
                    }
                    for (v, u) in b[j].iter_mut().zip(rhs) {
                        *v -= factor * u;
                    }
                }
            }
        }
        Self {
            sampling: g.sampling,
            direction: g.direction,
            budget: g.budget,
            center: g.x,
            scale,
            intercept: g.y,
            slopes: b,
        }
    }

    /// Lowest training loss with no conditioning on the new recording.
    pub fn static_stride(&self) -> usize {
        STRIDES[lowest_index(self.intercept)]
    }

    fn costs(&self, x: Features) -> Costs {
        let mut costs = self.intercept;
        for (i, xi) in x.iter().enumerate() {
            // Limit extrapolation when a new domain has a different scale.
            let z = ((xi - self.center[i]) / self.scale[i]).clamp(-3., 3.);
            for (v, w) in costs.iter_mut().zip(self.slopes[i]) {
                *v += z * w;
            }
        }
        costs
    }

    /// Return the selected stride and the ordinary search report. The
    /// pilot observations are part of the budget and are never read again.
    pub fn search<R>(
        &self,
        len: usize,
        seed: Option<u64>,
        read: impl FnMut(usize) -> Result<(R, f64), String>,
    ) -> Result<(usize, Report<Sample<R, f64>>), String> {
        self.search_by(len, seed, read, |v| v)
    }

    /// A projection supplies finite pilot features for other value types.
    /// The full search still compares and returns the original values.
    pub fn search_by<R, V: Value>(
        &self,
        len: usize,
        seed: Option<u64>,
        read: impl FnMut(usize) -> Result<(R, V), String>,
        project: impl FnMut(V) -> f64,
    ) -> Result<(usize, Report<Sample<R, V>>), String> {
        self.run(len, seed, read, project, |prefix| {
            let (x, _) = describe(
                prefix,
                len,
                self.direction,
                Predictors::Basic,
                self.sampling,
            );
            STRIDES[lowest_index(self.costs(x))]
        })
    }

    fn run<R, V: Value>(
        &self,
        len: usize,
        seed: Option<u64>,
        read: impl FnMut(usize) -> Result<(R, V), String>,
        mut project: impl FnMut(V) -> f64,
        mut select: impl FnMut(&mut [(usize, f64)]) -> usize,
    ) -> Result<(usize, Report<Sample<R, V>>), String> {
        let cap = self.budget.min(len);
        let pilot = cap.div_ceil(4);
        let mut plan = Plan::new(self.direction, cap, Goal::Best);
        plan.seed = seed;
        plan.strategy = Strategy::Refined {
            uniform_budget: pilot,
        };
        let mut prefix = Vec::new();
        let mut stride = self.static_stride();
        let report = plan.run_with_pilot(
            len,
            None,
            |n, s| self.sampling.draws(len, n, s),
            |i, v, last| {
                let value = project(v);
                if !value.is_finite() {
                    return Err("expected a finite pilot projection".into());
                }
                prefix.push((i, value));
                if last {
                    stride = select(&mut prefix);
                }
                Ok(stride)
            },
            read,
        )?;
        Ok((stride, report))
    }
}

#[cfg(test)]
mod tests;
