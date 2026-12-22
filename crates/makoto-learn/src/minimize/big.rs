//! Exact-integer search for objectives with arbitrary-precision arguments or results.
//!
//! Coordinates and costs have their original signs and units. A missing endpoint
//! means the line extends indefinitely. Models can suggest distant points but
//! only observations enter the result or satisfy the target.

use super::Stop;
use num_bigint::BigInt;
use num_traits::{Signed, Zero};
use std::cmp::{Ordering, Reverse};
use std::collections::BTreeSet;

#[cfg(test)]
mod tests;

#[derive(Debug, PartialEq, Eq)]
pub struct Observation {
    pub input: Vec<BigInt>,
    pub value: BigInt,
    /// Original pool index, even when several rows have the same features.
    pub index: Option<usize>,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Minimum {
    /// Index of the first lowest measurement in `observations`.
    pub best: usize,
    pub observations: Vec<Observation>,
    pub stop: Stop,
}

fn search(
    dimensions: usize,
    budget: usize,
    target: Option<&BigInt>,
    floor: Option<&BigInt>,
    mut next: impl FnMut(&[Observation], usize) -> Result<Option<Observation>, String>,
) -> Result<Minimum, String> {
    if budget == 0 || dimensions == 0 {
        return Err("minimization needs a positive budget and at least one coordinate".into());
    }
    let mut observations = Vec::with_capacity(budget.min(super::INITIAL_CAPACITY));
    let mut best = 0;
    let stop = loop {
        if observations.len() == budget {
            break Stop::Budget;
        }
        let Some(o) = next(&observations, best)? else {
            break Stop::Exhausted;
        };
        if observations.is_empty() || o.value < observations[best].value {
            best = observations.len();
        }
        observations.push(o);
        let low = &observations[best].value;
        if target.is_some_and(|t| low <= t) {
            break Stop::Target;
        }
        if floor == Some(low) {
            break Stop::LowerBound;
        }
    };
    Ok(Minimum {
        best,
        observations,
        stop,
    })
}

type Bound = (Option<BigInt>, Option<BigInt>);

/// Minimize over a product of inclusive intervals, each possibly unbounded.
/// `floor` is the output type's true minimum, or `None` for a signed BigInt.
/// No finite search on an unbounded domain can exhaust the domain.
pub fn minimize(
    bounds: &[Bound],
    budget: usize,
    target: Option<&BigInt>,
    floor: Option<&BigInt>,
    mut measure: impl FnMut(&[BigInt]) -> Result<BigInt, String>,
) -> Result<Minimum, String> {
    let mut start = Vec::with_capacity(bounds.len());
    let mut axes = Vec::new();
    for (j, (lo, hi)) in bounds.iter().enumerate() {
        let seed = match (lo, hi) {
            (Some(l), Some(h)) if h < l => return Err("minimum exceeds maximum".into()),
            (Some(l), Some(h)) => (l + h + 1u8) >> 1,
            (None, None) => BigInt::zero(),
            (Some(x), None) | (None, Some(x)) => x.clone(),
        };
        if lo.is_none() || lo != hi {
            axes.push(j);
        }
        start.push(seed);
    }

    // Use the cursor only after an entire coordinate pass finds no new point.
    // Such a pass implies every interval has finite endpoints. The cursor
    // advances once per seen input and never materializes the product.
    let mut cursor = Vec::new();
    let mut seen = BTreeSet::new();
    let mut axis = 0;
    let mut steps = 0;
    let mut exhausted = None;
    let joint = axes.len() > 1 && bounds.iter().any(|(l, h)| l.is_none() || h.is_none());
    search(bounds.len(), budget, target, floor, |history, best| {
        let input = if history.is_empty() {
            start.clone()
        } else {
            // Flat slices can hide improvements that require moving several
            // axes together. Open lines never reach the finite cursor.
            let n = history.len();
            let mut candidate = (joint && n.is_multiple_of(8) && n - best >= 8)
                .then(|| joint_probe(bounds, n / 8))
                .filter(|x| !seen.contains(x));
            for _ in 0..axes.len() {
                // More observations cannot reopen a fully measured line.
                if candidate.is_some() || exhausted == Some(best) {
                    break;
                }
                let j = axes[axis];
                let x = line(history, best, j, &bounds[j], &start[j]);
                // Allow time to bracket and fit one line before changing axes.
                steps += 1;
                if steps == 4 || x.is_none() {
                    steps = 0;
                    axis = (axis + 1) % axes.len();
                }
                if let Some(x) = x {
                    let mut point = history[best].input.clone();
                    point[j] = x;
                    candidate = Some(point);
                    break;
                }
            }
            if let Some(point) = candidate {
                point
            } else {
                exhausted = Some(best);
                if cursor.is_empty() {
                    cursor.extend(bounds.iter().map(|(lo, _)| lo.clone().unwrap()));
                }
                while seen.contains(&cursor) {
                    let Some(j) = bounds
                        .iter()
                        .enumerate()
                        .position(|(j, (_, hi))| &cursor[j] < hi.as_ref().unwrap())
                    else {
                        return Ok(None);
                    };
                    for (x, (lo, _)) in cursor.iter_mut().zip(bounds).take(j) {
                        x.clone_from(lo.as_ref().unwrap());
                    }
                    cursor[j] += 1u8;
                }
                cursor.clone()
            }
        };
        if !seen.insert(input.clone()) {
            return Err("minimization repeated a measured input".into());
        }
        let value = measure(&input)?;
        Ok(Some(Observation {
            input,
            value,
            index: None,
        }))
    })
}

fn joint_probe(bounds: &[Bound], round: usize) -> Vec<BigInt> {
    bounds
        .iter()
        .enumerate()
        .map(|(j, (lo, hi))| {
            // Alternate corners and vary the sign pattern between rounds.
            let positive = match round % 4 {
                1 => true,
                2 => false,
                3 => j.is_multiple_of(2),
                _ => !j.is_multiple_of(2),
            };
            match (lo, hi) {
                (Some(l), Some(h)) => {
                    if positive {
                        h.clone()
                    } else {
                        l.clone()
                    }
                }
                (Some(l), None) => l + round,
                (None, Some(h)) => h - round,
                (None, None) => {
                    let step = BigInt::from(round.div_ceil(4));
                    if positive {
                        step
                    } else {
                        -step
                    }
                }
            }
        })
        .collect()
}

type Knot<'a> = (&'a BigInt, &'a BigInt);

// Only observations with all other coordinates equal belong on this line.
fn line(
    history: &[Observation],
    best: usize,
    j: usize,
    (lo, hi): &Bound,
    seed: &BigInt,
) -> Option<BigInt> {
    let point = &history[best].input;
    let mut knots: Vec<_> = history
        .iter()
        .filter(|o| o.input[..j] == point[..j] && o.input[j + 1..] == point[j + 1..])
        .map(|o| (&o.input[j], &o.value))
        .collect();
    knots.sort_unstable_by_key(|k| k.0);
    let n = knots.len();
    let (l, yl) = knots[0];
    let (h, yh) = knots[n - 1];

    // Seed a finite axis at its endpoints. On an open side start one
    // unit from the seed, keeping even tiny minima in reach.
    let left = lo.clone().unwrap_or_else(|| seed - 1u8);
    let right = hi.clone().unwrap_or_else(|| seed + 1u8);
    if l > &left {
        return Some(left);
    }
    if h < &right {
        return Some(right);
    }

    let i = knots.binary_search_by_key(&&point[j], |k| k.0).unwrap();
    let descending = (i == 0 && lo.is_none() && yl < knots[1].1)
        || (i + 1 == n && hi.is_none() && yh < knots[n - 2].1);

    // Smooth objectives can yield the exact center long before a wide line
    // has been explored. Permit extrapolation only on the first fit.
    if n >= 3 && (descending || n.is_multiple_of(2)) {
        let mid = i.clamp(1, n - 2);
        if let Some(x) = vertex(knots[mid - 1], knots[mid], knots[mid + 1]) {
            let inside = l < &x && &x < h;
            let open = (lo.is_none() && &x < l) || (hi.is_none() && &x > h);
            if (inside || (n == 3 && open)) && knots.binary_search_by_key(&&x, |k| k.0).is_err() {
                return Some(x);
            }
        }
    }

    // A positive decreasing line often models distance to a setpoint.
    // Its zero crossing is a query suggestion, never a stopping criterion.
    if descending && n <= 3 && knots[i].1.is_positive() {
        let (x, y) = knots[i];
        let (x1, y1) = knots[if i == 0 { 1 } else { n - 2 }];
        let shift = (x - x1) * y / (y1 - y);
        if !shift.is_zero() {
            return Some(x + shift);
        }
    }

    let open = lo.is_none() || hi.is_none();
    if !descending && !(open && n.is_multiple_of(8)) {
        if let Some(x) = gap(&knots) {
            return Some(x);
        }
    }
    if !open {
        return None;
    }
    // Expand faster than simple doubling on a long downhill run. Limit
    // additional bits per step so monotone objectives cannot turn a modest
    // probe budget into exponential memory use.
    let span = h - l;
    let step = if descending {
        &span << span.bits().min(64)
    } else {
        span
    };
    let grow_left = hi.is_some()
        || (lo.is_none()
            && if descending {
                i == 0
            } else {
                seed - l < h - seed
            });
    Some(if grow_left { l - step } else { h + step })
}

// Vertex of the interpolating parabola, rounded to a nearby integer.
// Work relative to the middle point so a huge common offset cancels.
fn vertex((x, y): Knot, (m, z): Knot, (w, v): Knot) -> Option<BigInt> {
    let left = m - x;
    let right = w - m;
    let a = (y - z) * &right;
    let b = (v - z) * &left;
    let curvature = &a + &b;
    if !curvature.is_positive() {
        return None;
    }
    let delta = a * right - b * left;
    let rounded = (&delta + delta.signum() * &curvature) / (curvature * 2u8);
    Some(m + rounded)
}

// Estimate the largest observed slope k = num / den. Rank intervals by
// the value at the crossing of the two descending lines from their ends,
// (y + z - k * width) / 2. Common denominators keep comparisons exact.
fn gap(knots: &[Knot]) -> Option<BigInt> {
    let mut num = BigInt::zero();
    let mut den = BigInt::from(1u8);
    for pair in knots.windows(2) {
        let [(l, y), (h, z)] = [pair[0], pair[1]];
        let rise = (z - y).abs();
        let width = h - l;
        if &rise * &den > &width * &num {
            num = rise;
            den = width;
        }
    }
    if num.is_zero() {
        num = BigInt::from(1u8);
    }
    let mut best = None;
    for pair in knots.windows(2) {
        let [(l, y), (h, z)] = [pair[0], pair[1]];
        let width = h - l;
        if width == BigInt::from(1u8) {
            continue;
        }
        let score = (y + z) * &den - &num * &width;
        if best.as_ref().is_none_or(|(s, _)| &score < s) {
            let step = (&num * &width + (y - z) * &den) / (&num * 2u8);
            let x = l + if step.is_zero() || step == width {
                width >> 1
            } else {
                step
            };
            best = Some((score, x));
        }
    }
    best.map(|(_, x)| x)
}

// One coordinate's distance divided by 2^scale. Compare leading bit
// positions before aligning significands. Even for a very wide axis the
// alignment never allocates more bits than the larger of the two deltas.
struct Distance {
    delta: BigInt,
    scale: u64,
}

impl Distance {
    fn compare(&self, other: &Self) -> Ordering {
        if self.delta.is_zero() || other.delta.is_zero() {
            return self.delta.cmp(&other.delta);
        }
        let exponent = |d: &Self| i128::from(d.delta.bits()) - i128::from(d.scale);
        exponent(self)
            .cmp(&exponent(other))
            .then_with(|| match self.scale.cmp(&other.scale) {
                Ordering::Greater => self
                    .delta
                    .cmp(&(&other.delta << (self.scale - other.scale))),
                Ordering::Less => (&self.delta << (other.scale - self.scale)).cmp(&other.delta),
                Ordering::Equal => self.delta.cmp(&other.delta),
            })
    }
}

/// Search a finite list without replacement. Equal features may describe
/// distinct underlying values, so indices remain distinct throughout.
pub fn minimize_pool(
    rows: &[Vec<BigInt>],
    budget: usize,
    target: Option<&BigInt>,
    floor: Option<&BigInt>,
    mut measure: impl FnMut(usize) -> Result<BigInt, String>,
) -> Result<Minimum, String> {
    let first = rows.first().ok_or("empty minimization pool")?;
    let mut spans = Vec::with_capacity(first.len());
    for row in rows {
        if row.len() != first.len() {
            return Err("inconsistent feature dimensions".into());
        }
    }
    for j in 0..first.len() {
        let values = rows.iter().map(|row| &row[j]);
        spans.push((values.clone().max().unwrap() - values.min().unwrap()).bits());
    }
    // Store the nearest observation and the axis realizing its maximum
    // normalized distance. Recompute just that one difference instead of
    // retaining an arbitrarily large integer per row.
    let mut used = vec![false; rows.len()];
    let mut nearest = vec![None::<(usize, usize)>; rows.len()];
    search(first.len(), budget, target, floor, |history, _| {
        let mut index = 0;
        if !history.is_empty() {
            let last = history.len() - 1;
            let explore = history.len().is_multiple_of(4);
            let mut best = None;
            for (i, (row, entry)) in rows.iter().zip(&mut nearest).enumerate() {
                if used[i] {
                    continue;
                }
                let component = |k: usize, j: usize| Distance {
                    delta: (&row[j] - &history[k].input[j]).abs(),
                    scale: spans[j],
                };
                let (axis, fresh) = (0..row.len())
                    .map(|j| (j, component(last, j)))
                    .max_by(|(_, a), (_, b)| a.compare(b))
                    .unwrap();
                let prior = entry.map(|(k, j)| (k, component(k, j)));
                let (neighbor, d) =
                    if let Some(old) = prior.filter(|(_, d)| !fresh.compare(d).is_lt()) {
                        old
                    } else {
                        *entry = Some((last, axis));
                        (last, fresh)
                    };
                // Favor lower predicted costs and break ties by distance.
                // Every fourth step explores by distance alone.
                let rank = (!explore).then_some(Reverse(&history[neighbor].value));
                if best
                    .as_ref()
                    .is_none_or(|(r, old)| rank.cmp(r).then_with(|| d.compare(old)).is_gt())
                {
                    best = Some((rank, d));
                    index = i;
                }
            }
            if best.is_none() {
                return Ok(None);
            }
        }
        used[index] = true;
        Ok(Some(Observation {
            input: rows[index].clone(),
            value: measure(index)?,
            index: Some(index),
        }))
    })
}
