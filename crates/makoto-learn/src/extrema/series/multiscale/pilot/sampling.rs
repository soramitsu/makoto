use super::{Direction, Goal, Plan, Report, Sample, Strategy, Value};
use crate::extrema::uniform;
use std::collections::HashSet;

/// Probe short and long lags even with just four partners. Each block
/// of twelve visits all powers of two from 1 through 2,048 rows.
pub const LAGS: [usize; 12] = [1, 8, 64, 512, 2, 16, 128, 1024, 4, 32, 256, 2048];

/// How to spend the first quarter of the budget. All designs use the
/// same multiscale refinement and keep every observed value.
///
/// Pass the design to [super::Group::measure_with] to use it for both
/// training and search. Paired designs draw anchors uniformly without
/// replacement, then add partners at distances from [LAGS]. If neither
/// side of any anchor is available, the requested distance is halved.
///
/// With [super::Predictors::Correlation], all designs except
/// [Self::Uniform] fit an exponential correlation model to the nearest
/// half of the pilot around its best reading (at least eight readings).
/// The candidate lengths are powers of two from 1 to 2,048 retained rows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sampling {
    /// Original uniform positions and binned semivariogram.
    Uniform,
    /// Uniform positions with the same lag estimator as paired sampling.
    UniformLags,
    /// One partner per uniform anchor, rounding down the number of pairs.
    Paired,
    /// Reserve one quarter of the pilot for partners, rounding down.
    Sparse,
}

impl Sampling {
    /// Number of uniform draws in a pilot of the given size.
    pub fn anchors(self, pilot: usize) -> usize {
        match self {
            Self::Uniform | Self::UniformLags => pilot,
            Self::Paired => pilot - pilot / 2,
            Self::Sparse => pilot - pilot / 4,
        }
    }

    pub(super) fn positions(self, len: usize, pilot: usize, seed: u64) -> Vec<usize> {
        let anchors = self.anchors(pilot);
        let mut indices: Vec<_> = uniform::times(len, seed).take(anchors).collect();
        if pilot == anchors {
            return indices;
        }
        let mut seen: HashSet<_> = indices.iter().copied().collect();
        for k in 0..pilot - anchors {
            let mut lag = LAGS[k % LAGS.len()];
            let positive = (seed ^ k as u64) & 1 == 0;
            let partner = loop {
                let available = |&i: &usize| {
                    let left = i.checked_sub(lag);
                    let right = i.checked_add(lag).filter(|&j| j < len);
                    let sides = if positive {
                        [right, left]
                    } else {
                        [left, right]
                    };
                    sides.into_iter().flatten().find(|j| !seen.contains(j))
                };
                // At a boundary or collision, preserve the lag by trying
                // other anchors before falling back to a shorter distance.
                if let Some(j) = indices[k..anchors]
                    .iter()
                    .chain(&indices[..k])
                    .find_map(available)
                {
                    break j;
                }
                if lag == 1 {
                    // A nonempty proper subset must have an unread neighbor.
                    break indices[anchors..]
                        .iter()
                        .find_map(available)
                        .expect("unread neighbor");
                }
                lag /= 2;
            };
            seen.insert(partner);
            indices.push(partner);
        }
        indices
    }

    pub(super) fn draws(
        self,
        len: usize,
        pilot: usize,
        seed: u64,
    ) -> (usize, std::vec::IntoIter<usize>) {
        (
            self.anchors(pilot),
            self.positions(len, pilot, seed).into_iter(),
        )
    }

    /// A no-training control with the same pilot as the corresponding fit.
    /// Only uniform anchors count toward `uniform_calls`.
    pub fn search_fixed<R, V: Value>(
        self,
        direction: Direction,
        budget: usize,
        stride: usize,
        len: usize,
        seed: Option<u64>,
        read: impl FnMut(usize) -> Result<(R, V), String>,
    ) -> Result<Report<Sample<R, V>>, String> {
        super::super::row_level(stride)?;
        let mut plan = Plan::new(direction, budget, Goal::Best);
        plan.seed = seed;
        plan.strategy = Strategy::Refined {
            uniform_budget: len.min(budget).div_ceil(4),
        };
        plan.run_with_pilot(
            len,
            None,
            |n, s| self.draws(len, n, s),
            |_, _, _| Ok(stride),
            read,
        )
    }
}

// Local exponential covariance model on irregularly spaced pilot indices.
// For consecutive readings separated by h, rho = exp(-h / length).
// Profile out the common mean and variance for each candidate length.
pub(in crate::extrema::series::multiscale) fn estimate(window: &[(usize, f64)]) -> Option<f64> {
    let center = window.iter().map(|p| p.1).sum::<f64>() / window.len() as f64;
    let first = window[0].1 - center;
    if window.iter().all(|p| p.1 == window[0].1) {
        return None;
    }
    let mut best = None;
    let mut minimum = f64::INFINITY;
    for level in 0..=11 {
        let length = (1usize << level) as f64;
        let (mut a, mut b, mut c) = (1., first, first * first);
        let mut log_det = 0.;
        for w in window.windows(2) {
            let delta = (w[1].0 - w[0].0) as f64;
            let rho = (-delta / length).exp();
            let var = 1. - rho * rho;
            let residual = (w[1].1 - center) - rho * (w[0].1 - center);
            a += (1. - rho) / (1. + rho);
            b += residual / (1. + rho);
            c += residual * residual / var;
            log_det += var.ln();
        }
        let ss = c - b * b / a;
        if ss > 0. {
            let score = log_det + window.len() as f64 * ss.ln();
            if score < minimum {
                minimum = score;
                best = Some(length);
            }
        }
    }
    best
}
