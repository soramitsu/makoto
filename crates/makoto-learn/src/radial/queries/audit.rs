//! Learn where a more complex coordinate could invalidate a simple fit.
//! This only chooses measurements. It cannot certify a threshold or stop
//! the minimum-cut search on the basis of a sampled vote.

use super::{axes, cost, Axis, Bounds, Data, Point, Profile, MASS, MAX_CUTS};

/// A check chosen before seeing the corresponding response. The one-based
/// query number points into the ordinary measurement trace.
#[derive(Debug)]
pub struct Check {
    pub query: usize,
    pub index: usize,
    pub kind: &'static str,
    pub predicted: i64,
    pub alternatives: usize,
}

/// Start a fresh audit whenever a measurement raises the cut minimum.
#[derive(Default)]
pub(super) struct Audit {
    cuts: usize,
    rounds: usize,
    candidates: Vec<Axis>,
}

pub(super) struct Context<'a> {
    pub inputs: &'a [Bounds],
    pub pool: &'a [Point],
    pub seen: &'a [bool],
    pub data: &'a Data,
}

impl Axis {
    fn radius(self, z: i64) -> f64 {
        (z as f64).powf(1. / self.degree as f64)
    }
}

impl Profile {
    // For k independent uniform radial cut positions sorted into order,
    // the probability of hitting all k disjoint gaps is k! times this
    // product. Work relative to the minimum k so the common k! cancels.
    fn volume(&self, inputs: &[Bounds]) -> f64 {
        let a = self.axis;
        let far = std::array::from_fn(|i| {
            let b = inputs[i];
            if a.center[i] - b.min > b.max - a.center[i] {
                b.min
            } else {
                b.max
            }
        });
        let bound = a.radius(a.score(far));
        self.gaps
            .iter()
            .map(|g| (a.radius(g.hi) - a.radius(g.lo)) / bound)
            .product()
    }
}

impl Audit {
    // While the minimum stays fixed, no coordinate previously exceeding
    // the limit can come back. Refit cached candidates on the new labels.
    fn alternatives(&mut self, cx: &Context, m: usize) -> Vec<f64> {
        let limit = MAX_CUTS.min(m + 2);
        let mut scratch = Vec::with_capacity(cx.data.points.len());
        let viable = |a, buf: &mut Vec<_>| cost(a, cx.data, limit, buf).is_some_and(|k| k > m);
        if self.rounds == 0 {
            self.candidates = axes(cx.inputs)
                .filter(|&a| viable(a, &mut scratch))
                .collect();
        } else {
            self.candidates.retain(|&a| viable(a, &mut scratch));
        }
        let mut total = 0.;
        self.candidates
            .iter()
            .map(|&a| {
                let p = Profile::new(a, cx.data);
                let factor = if p.gaps.len() == m + 1 {
                    1.
                } else {
                    (m + 2) as f64
                };
                total += p.volume(cx.inputs) * factor;
                total
            })
            .collect()
    }

    // Spend at most one challenge on the first unique coordinate and one
    // more at agreement. A disk gets a final check even at low odds, as
    // a thin patch of a band can have a very convincing one-cut fit.
    pub(super) fn choose(
        &mut self,
        cx: &Context,
        axis: Axis,
        m: usize,
        early: bool,
    ) -> Option<Check> {
        if m != self.cuts {
            *self = Self {
                cuts: m,
                ..Self::default()
            };
        }
        let current = Profile::new(axis, cx.data);
        let round = if early { 1 } else { 2 };
        if self.rounds < round && m < MAX_CUTS {
            let weights = self.alternatives(cx, m);
            self.rounds = round;
            let total = weights.last().copied().unwrap_or(0.);
            if total > 0.
                && ((!early && m == 1) || total * (m + 1) as f64 >= current.volume(cx.inputs))
            {
                if let Some(check) = cx.challenge(&current, &self.candidates, &weights, total) {
                    return Some(check);
                }
            }
        }
        if !cx.data.points.iter().any(|&(p, _)| p == axis.center) {
            if let Some(i) = cx.pool.iter().position(|&p| p == axis.center) {
                return Some(cx.check(i, "center", current.first, 0));
            }
        }
        if !early && m == 1 {
            return cx.interior(&current);
        }
        None
    }
}

impl Context<'_> {
    fn check(&self, index: usize, kind: &'static str, class: usize, alternatives: usize) -> Check {
        Check {
            query: self.data.points.len() + 1,
            index,
            kind,
            predicted: self.data.values[class],
            alternatives,
        }
    }

    fn challenge(
        &self,
        current: &Profile,
        axes: &[Axis],
        cumulative: &[f64],
        total: f64,
    ) -> Option<Check> {
        // Stratify the fitted weights. Use the same linear score-gap
        // interpolation as ordinary acquisition to cast each vote.
        const N: usize = 128;
        let profiles: Vec<_> = (0..N)
            .map(|j| {
                let quantile = total * ((j as f64 + 0.5) / N as f64);
                let pos = cumulative
                    .partition_point(|&x| x < quantile)
                    .min(axes.len() - 1);
                Profile::new(axes[pos], self.data)
            })
            .collect();
        let mut best = 0;
        let mut next = None;
        let mut seed = 71u64;
        for j in 0..self.pool.len().min(4096) {
            let i = if self.pool.len() <= 4096 {
                j
            } else {
                seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                (seed >> 32) as usize % self.pool.len()
            };
            if self.seen[i] {
                continue;
            }
            let mut votes = [0; MAX_CUTS + 1];
            current.vote(self.pool[i], &mut votes);
            // Never challenge an unsettled threshold. We want an answer
            // that can invalidate *every* current minimum-cut prediction.
            let Some(y) = votes.iter().position(|&v| v == MASS) else {
                continue;
            };
            votes.fill(0);
            for p in &profiles {
                p.vote(self.pool[i], &mut votes);
            }
            let delta = N as u64 * MASS - votes[y];
            if delta > best {
                best = delta;
                next = Some(self.check(i, "challenge", y, axes.len()));
            }
        }
        next
    }

    // With a single cutoff, a band *on this same coordinate* might leave
    // no visible transitions. In a gap (l,h), two new cuts straddle r on
    // a region of area (r-l)(h-r). Weight by r to favor larger rings.
    fn interior(&self, current: &Profile) -> Option<Check> {
        let a = current.axis;
        let outer = current.gaps[0].lo;
        let mut inside: Vec<_> = self
            .data
            .points
            .iter()
            .map(|&(p, _)| a.score(p))
            .filter(|&z| z <= outer)
            .map(|z| a.radius(z))
            .collect();
        inside.sort_unstable_by(f64::total_cmp);
        let min_gap = a.radius(outer) / 4.;
        let mut best = 0.;
        let mut next = None;
        for (i, &p) in self.pool.iter().enumerate() {
            if self.seen[i] {
                continue;
            }
            let z = a.score(p);
            if z >= outer {
                continue;
            }
            let r = a.radius(z);
            let j = inside.partition_point(|&x| x <= r);
            if j == 0 || j == inside.len() {
                continue;
            }
            let (lo, hi) = (inside[j - 1], inside[j]);
            if hi - lo < min_gap {
                continue;
            }
            let score = r * (hi - r) * (r - lo);
            if score > best {
                best = score;
                next = Some(self.check(i, "interior", current.first, 0));
            }
        }
        next
    }
}
