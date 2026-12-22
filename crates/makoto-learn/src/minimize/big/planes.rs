//! Lower envelopes of tangent planes for convex objectives with sharp ridges.

use super::curve::round;
use super::*;

/// `value + slope . (x - at)`, which a convex objective never falls below.
struct Plane {
    at: Vec<BigInt>,
    value: BigInt,
    slope: Vec<BigInt>,
}

impl Plane {
    fn below(&self, x: &[BigInt]) -> BigInt {
        let terms = self.slope.iter().zip(x).zip(&self.at);
        &self.value + terms.map(|((g, x), a)| g * (x - a)).sum::<BigInt>()
    }
}

/// Minimize the largest plane over a box. Return the nearest integer point
/// and the exact minimum rounded up, which bounds a convex objective.
///
/// This is the dual simplex method on an integer tableau. The first plane
/// alone is minimal at a corner of the box, and every other plane adds one
/// violated constraint at most.
fn lowest(planes: &[Plane], limits: &[(BigInt, BigInt)]) -> Option<(Vec<BigInt>, BigInt)> {
    let d = limits.len();
    let first = planes.first()?;
    // Distances from the best corner are nonnegative variables.
    let inward: Vec<i8> = first
        .slope
        .iter()
        .map(|g| if g.is_negative() { -1 } else { 1 })
        .collect();
    let corner: Vec<&BigInt> = limits
        .iter()
        .zip(&inward)
        .map(|((l, h), s)| if *s > 0 { l } else { h })
        .collect();
    let corner: Vec<BigInt> = corner.into_iter().cloned().collect();
    let base = first.below(&corner);
    // Columns: d distances, the first plane's slack, the constant. Rows hold
    // basic variables. Entries share the denominator `den`.
    let mut costs: Vec<BigInt> = first.slope.iter().map(BigInt::abs).collect();
    costs.push(BigInt::one());
    costs.push(base.clone());
    let mut rows: Vec<Vec<BigInt>> = Vec::with_capacity(planes.len() + d);
    let mut basic: Vec<usize> = Vec::new();
    let mut free: Vec<usize> = (0..=d).collect();
    for (j, (l, h)) in limits.iter().enumerate() {
        let mut row = vec![BigInt::zero(); d + 2];
        row[j] = -BigInt::one();
        row[d + 1] = h - l;
        rows.push(row);
        basic.push(d + 1 + j);
    }
    for (k, plane) in planes.iter().enumerate().skip(1) {
        let mut row: Vec<BigInt> = (0..d)
            .map(|j| &costs[j] - &plane.slope[j] * inward[j])
            .collect();
        row.push(BigInt::one());
        row.push(&base - plane.below(&corner));
        rows.push(row);
        basic.push(2 * d + k);
    }
    let mut den = BigInt::one();
    for _ in 0..64 * (d + 1) {
        // The most violated constraint leaves.
        let r = (0..rows.len()).min_by(|&a, &b| rows[a][d + 1].cmp(&rows[b][d + 1]))?;
        if !rows[r][d + 1].is_negative() {
            let mut x = corner;
            for (j, x) in x.iter_mut().enumerate() {
                if let Some(i) = basic.iter().position(|&b| b == j) {
                    *x += round(&rows[i][d + 1], &den) * inward[j];
                }
            }
            // The denominator is positive and the bound rounds up.
            let bound = &costs[d + 1];
            let up = bound / &den + u8::from((bound % &den).is_positive());
            return Some((x, up));
        }
        // The entering column keeps every cost nonnegative.
        let s = (0..=d)
            .filter(|&j| rows[r][j].is_positive())
            .min_by(|&a, &b| {
                (&costs[a] * &rows[r][b])
                    .cmp(&(&costs[b] * &rows[r][a]))
                    .then(free[a].cmp(&free[b]))
            })?;
        let pivot = rows[r].clone();
        let p = pivot[s].clone();
        let update = |row: &mut Vec<BigInt>| {
            let f = std::mem::take(&mut row[s]);
            for (j, x) in row.iter_mut().enumerate() {
                if j != s {
                    *x = (&*x * &p - &f * &pivot[j]) / &den;
                }
            }
            row[s] = f;
        };
        for (i, row) in rows.iter_mut().enumerate() {
            if i != r {
                update(row);
            }
        }
        update(&mut costs);
        for (j, x) in rows[r].iter_mut().enumerate() {
            *x = if j == s { den.clone() } else { -&pivot[j] };
        }
        den = p;
        std::mem::swap(&mut basic[r], &mut free[s]);
    }
    None
}

impl Run<'_> {
    // Underestimate a convex objective by tangent planes from unit
    // differences and measure where their upper envelope is lowest. True if
    // a measurement reaches that bound. Measurements below a plane show that
    // the objective is not convex.
    pub(super) fn planes(
        &mut self,
        start: usize,
        axes: &[usize],
        offsets: &[BigInt],
    ) -> Step<bool> {
        let origin = self.input(self.best).to_vec();
        let place = |x: &[BigInt]| axes.iter().map(|&j| x[j].clone()).collect::<Vec<_>>();
        let related = |x: &[BigInt]| (0..x.len()).all(|j| axes.contains(&j) || x[j] == origin[j]);
        let mut radius = offsets.iter().map(BigInt::abs).max().unwrap_or_default() + 1u8;
        let mut planes: Vec<Plane> = Vec::new();
        let mut misses = 0;
        let mut center = origin.clone();
        for _ in 0..8 * axes.len() {
            let plane = self.tangent(&center, axes)?;
            if planes.is_empty() && misses == 0 && !self.straight(&plane, axes, &origin)? {
                self.newton(start, axes)?;
                return Ok(false);
            }
            planes.push(plane);
            let count = planes.len();
            let mut rows = self.observations.iter().filter(|o| related(&o.input));
            let rows: Vec<_> = rows.by_ref().map(|o| (place(&o.input), &o.value)).collect();
            planes.retain(|p| rows.iter().all(|(x, y)| p.below(x) <= **y));
            // A few mixed tangents are bad luck. More show a concave part.
            misses += count - planes.len();
            if misses > 2 {
                return Ok(false);
            }
            if planes.len() < count {
                continue;
            }
            let mut grow = 4u32;
            loop {
                let limits: Vec<(BigInt, BigInt)> = axes
                    .iter()
                    .map(|&j| {
                        let (min, max) = self.range(j);
                        (min.max(&origin[j] - &radius), max.min(&origin[j] + &radius))
                    })
                    .collect();
                let Some((x, bound)) = lowest(&planes, &limits) else {
                    return Ok(false);
                };
                // Limits of the model rather than of the domain.
                let edge = x.iter().zip(axes).zip(&limits).any(|((x, &j), (l, h))| {
                    let (min, max) = &self.search.bounds[j];
                    (x == l && min.as_ref() != Some(l)) || (x == h && max.as_ref() != Some(h))
                });
                for (x, &j) in x.into_iter().zip(axes) {
                    center[j] = x;
                }
                if edge && planes.len() > axes.len() && radius.bits() <= self.reach() {
                    radius <<= grow;
                    grow = (grow * 2).min(4096);
                    continue;
                }
                if !edge && *self.value(self.best) <= bound {
                    return Ok(true);
                }
                break;
            }
            // Return to a point near an earlier tangent only for its value.
            let near = |p: &Plane| {
                let mut gaps = axes.iter().zip(&p.at).map(|(&j, a)| &center[j] - a);
                gaps.all(|gap| gap.bits() < 8)
            };
            if planes.iter().any(near) {
                if self.known(&center).is_some() {
                    return Ok(false);
                }
                self.probe(center.clone())?;
            }
        }
        Ok(false)
    }

    // A plane through unit differences. Exactly on a ridge they would mix two
    // sides, so step off it.
    fn tangent(&mut self, center: &[BigInt], axes: &[usize]) -> Step<Plane> {
        let mut at = center.to_vec();
        for &j in axes {
            let (min, max) = self.range(j);
            let off = BigInt::from(self.word() % 61 + 3);
            let x = if &at[j] + &off < max {
                &at[j] + off
            } else {
                &at[j] - off
            };
            at[j] = x.clamp(min, max);
        }
        let k = self.probe(at.clone())?;
        let mut slope = Vec::with_capacity(axes.len());
        for &j in axes {
            let mut x = at.clone();
            let up = x[j] < self.range(j).1;
            x[j] += if up { 1 } else { -1 };
            let i = self.probe(x)?;
            let rise = self.value(i) - self.value(k);
            slope.push(if up { rise } else { -rise });
        }
        Ok(Plane {
            at: axes.iter().map(|&j| at[j].clone()).collect(),
            value: self.value(k).clone(),
            slope,
        })
    }

    // A straight piece has no second difference. Test the steepest axis.
    fn straight(&mut self, plane: &Plane, axes: &[usize], origin: &[BigInt]) -> Step<bool> {
        let steepest = (0..axes.len()).max_by_key(|&i| plane.slope[i].magnitude());
        let i = steepest.expect("a coordinate");
        let mut at = plane.at.clone();
        let up = at[i] < self.range(axes[i]).1;
        at[i] += if up { 2 } else { -2 };
        let mut x = origin.to_vec();
        for (&j, t) in axes.iter().zip(&at) {
            x[j].clone_from(t);
        }
        if !inside(self.search.bounds, &x) {
            return Ok(true);
        }
        let k = self.probe(x)?;
        Ok(*self.value(k) == plane.below(&at))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn envelopes_match_a_direct_search() {
        let mut state = 5u64;
        let mut small = |n: u64| {
            state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            BigInt::from((state >> 33) % (2 * n + 1)) - n
        };
        for case in 0..200 {
            let limits = vec![(BigInt::from(-6), BigInt::from(6)); 2];
            let planes: Vec<Plane> = (0..1 + case % 7)
                .map(|_| Plane {
                    at: vec![small(6), small(6)],
                    value: small(50),
                    slope: vec![small(4), small(4)],
                })
                .collect();
            let (x, bound) = lowest(&planes, &limits).unwrap();
            let height = |x: &[BigInt]| planes.iter().map(|p| p.below(x)).max().unwrap();
            let grid = (-6..=6).flat_map(|a| (-6..=6).map(move |b| [a.into(), b.into()]));
            let best = grid.map(|x: [BigInt; 2]| height(&x)).min().unwrap();
            assert!(bound <= best);
            // Rounding moves each coordinate by at most a half.
            assert!(height(&x) <= &bound + 4, "case {case}");
            assert!(best <= bound + 4, "case {case}");
        }
    }
}
