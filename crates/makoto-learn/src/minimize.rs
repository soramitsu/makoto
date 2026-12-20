//! Budgeted black-box minimization on integer boxes and finite feature pools.
//! All integers are ordered offsets from their type minima. In particular,
//! a full-width axis has maximum offset u128::MAX, not a representable length.
//! Models choose queries. Only measured values can win or stop the search.

use std::collections::BTreeSet;

#[cfg(test)]
mod tests;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stop {
    Target,
    LowerBound,
    Exhausted,
    Budget,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Observation {
    pub input: Vec<u128>,
    pub value: u128,
    /// Original row number for a finite pool, even if feature vectors coincide.
    pub index: Option<usize>,
}

/// A nearest-neighbor regressor over normalized coordinates. The ordered
/// observations also supply the knots for local line models in box search.
#[derive(Debug, PartialEq, Eq)]
pub struct Surrogate {
    spans: Vec<u128>,
    observations: Vec<Observation>,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Minimum {
    pub input: Vec<u128>,
    pub value: u128,
    pub index: Option<usize>,
    pub evaluations: usize,
    pub stop: Stop,
    pub model: Surrogate,
}

#[derive(Clone, Copy)]
struct Neighbor {
    distance: f64,
    value: u128,
}

impl Neighbor {
    // Prefer a low predicted cost and reward distance from measured points.
    // Periodically use distance alone. Subtract before casting:
    // two consecutive high u128 costs can have the same f64 representation.
    fn priority(self, low: u128, high: u128, explore: bool) -> f64 {
        let penalty = if explore {
            0.0
        } else {
            (self.value - low) as f64 / (high - low).max(1) as f64
        };
        0.5 * self.distance.sqrt() - penalty
    }
}

impl Surrogate {
    /// Coordinate ranges used for normalization. A constant feature has
    /// span zero and a nominal denominator of one.
    pub fn spans(&self) -> &[u128] {
        &self.spans
    }

    pub fn observations(&self) -> &[Observation] {
        &self.observations
    }

    /// Estimate the output offset for another point of the same dimension.
    /// Ties (including identical feature rows) prefer the earlier observation.
    pub fn predict(&self, input: &[u128]) -> Option<u128> {
        (input.len() == self.spans.len()).then(|| self.nearest(input).value)
    }

    fn distance(&self, a: &[u128], b: &[u128]) -> f64 {
        let mut sum = 0.;
        for ((x, y), span) in a.iter().zip(b).zip(&self.spans) {
            let d = x.abs_diff(*y) as f64 / (*span).max(1) as f64;
            sum += d * d;
        }
        sum / a.len() as f64
    }

    fn nearest(&self, input: &[u128]) -> Neighbor {
        self.observations
            .iter()
            .map(|o| Neighbor {
                distance: self.distance(&o.input, input),
                value: o.value,
            })
            .min_by(|a, b| a.distance.total_cmp(&b.distance))
            .expect("measured model")
    }
}

fn search(
    spans: Vec<u128>,
    budget: usize,
    at_most: Option<u128>,
    mut next: impl FnMut(&Surrogate, usize, u128) -> Result<Option<Observation>, String>,
) -> Result<Minimum, String> {
    if budget == 0 || spans.is_empty() {
        return Err("minimization needs a positive budget and at least one coordinate".into());
    }
    let mut model = Surrogate {
        spans,
        observations: vec![],
    };
    let mut best = 0;
    let mut high = 0;
    let stop = loop {
        if model.observations.len() == budget {
            break Stop::Budget;
        }
        let Some(o) = next(&model, best, high)? else {
            break Stop::Exhausted;
        };
        let value = o.value;
        if model.observations.is_empty() || value < model.observations[best].value {
            best = model.observations.len();
        }
        high = high.max(value);
        model.observations.push(o);
        if at_most.is_some_and(|t| value <= t) {
            break Stop::Target;
        }
        if value == 0 {
            break Stop::LowerBound;
        }
    };
    let winner = &model.observations[best];
    Ok(Minimum {
        input: winner.input.clone(),
        value: winner.value,
        index: winner.index,
        evaluations: model.observations.len(),
        stop,
        model,
    })
}

/// Choose among supplied data. Each distinct index is queried at most once.
/// Retain the best neighbor of each unused row incrementally, so the cost is
/// linear in both pool size and the number of evaluations.
pub fn minimize_pool(
    rows: &[Vec<u128>],
    budget: usize,
    at_most: Option<u128>,
    mut measure: impl FnMut(usize) -> Result<u128, String>,
) -> Result<Minimum, String> {
    let first = rows.first().ok_or("empty minimization pool")?;
    let (mut lo, mut hi) = (first.clone(), first.clone());
    for row in rows {
        if row.len() != first.len() {
            return Err("inconsistent feature dimensions".into());
        }
        for (j, &x) in row.iter().enumerate() {
            lo[j] = lo[j].min(x);
            hi[j] = hi[j].max(x);
        }
    }
    let spans = hi.iter().zip(&lo).map(|(h, l)| h - l).collect();
    let mut available = vec![
        Some(Neighbor {
            distance: f64::INFINITY,
            value: 0
        });
        rows.len()
    ];
    search(spans, budget, at_most, |model, best, high| {
        let mut index = 0;
        if let Some(last) = model.observations.last() {
            let low = model.observations[best].value;
            let explore = model.observations.len().is_multiple_of(4);
            let mut priority = f64::NEG_INFINITY;
            for (i, entry) in available.iter_mut().enumerate() {
                let Some(neighbor) = entry else { continue };
                let distance = model.distance(&last.input, &rows[i]);
                if distance < neighbor.distance {
                    *neighbor = Neighbor {
                        distance,
                        value: last.value,
                    };
                }
                let score = neighbor.priority(low, high, explore);
                if score > priority {
                    priority = score;
                    index = i;
                }
            }
            if priority == f64::NEG_INFINITY {
                return Ok(None);
            }
        }
        available[index] = None;
        Ok(Some(Observation {
            input: rows[index].clone(),
            value: measure(index)?,
            index: Some(index),
        }))
    })
}

/// Minimize a deterministic function over `[0, maxes[0]] × ...` without forming
/// the product. Queries are distinct and a smaller budget gives a prefix of
/// the same search. A failed evaluation aborts the run.
pub fn minimize(
    maxes: &[u128],
    budget: usize,
    at_most: Option<u128>,
    mut measure: impl FnMut(&[u128]) -> Result<u128, String>,
) -> Result<Minimum, String> {
    let mut seen = BTreeSet::new();
    let mut cursor = vec![0; maxes.len()];
    let mut rng = 0x6d616b6f746f_u64;
    // Fixed data may occupy most of a record. Never spend line searches on
    // pinned fields. Binary coordinates need just one alternate value.
    let axes: Vec<_> = maxes
        .iter()
        .enumerate()
        .flat_map(|(j, &max)| std::iter::repeat_n(j, max.min(3) as usize))
        .collect();
    let mut local = axes.iter().cycle();
    search(maxes.to_vec(), budget, at_most, |model, best, high| {
        let n = model.observations.len();
        if n > 0 && axes.is_empty() {
            return Ok(None);
        }
        let candidate = match n {
            0 => Some(maxes.iter().map(|x| x.div_ceil(2)).collect()),
            1 => Some(vec![0; maxes.len()]),
            2 => Some(maxes.to_vec()),
            _ if n.is_multiple_of(8) => None,
            _ => local
                .next()
                .and_then(|&axis| line(model, &model.observations[best], axis)),
        };
        let input = if let Some(x) = candidate.filter(|x| !seen.contains(x)) {
            x
        } else if let Some(x) = explore_box(model, best, high, &mut rng) {
            x
        } else {
            // Even degenerate boxes and nearly exhausted small domains make
            // progress. This cursor advances at most once per seen point.
            while seen.contains(&cursor) {
                let Some(j) = cursor.iter().zip(maxes).position(|(x, m)| x < m) else {
                    return Ok(None);
                };
                cursor[..j].fill(0);
                cursor[j] += 1;
            }
            cursor.clone()
        };
        seen.insert(input.clone());
        let value = measure(&input)?;
        Ok(Some(Observation {
            input,
            value,
            index: None,
        }))
    })
}

// Alternate global proposals with changes to subsets of the incumbent's
// coordinates. Neither the batch size nor a query depends on the box volume.
fn explore_box(model: &Surrogate, best: usize, high: u128, rng: &mut u64) -> Option<Vec<u128>> {
    fn word(state: &mut u64) -> u128 {
        *state = state.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = *state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        u128::from(z ^ (z >> 31))
    }
    let incumbent = &model.observations[best];
    let explore = model.observations.len().is_multiple_of(16);
    let mut priority = f64::NEG_INFINITY;
    let mut candidate = None;
    for trial in 0..8 {
        let mut input = incumbent.input.clone();
        for (x, &max) in input.iter_mut().zip(&model.spans) {
            if trial % 2 == 1 && word(rng) & 1 == 0 {
                continue;
            }
            let bits = word(rng) << 64 | word(rng);
            *x = if max == u128::MAX {
                bits
            } else {
                bits % (max + 1)
            };
        }
        let neighbor = model.nearest(&input);
        if neighbor.distance == 0. {
            continue;
        }
        let score = neighbor.priority(incumbent.value, high, explore);
        if score > priority {
            priority = score;
            candidate = Some(input);
        }
    }
    candidate
}

// Fit a one-dimensional model only to measurements on this exact line.
// Moving another coordinate changes the slice, including for interacting axes.
fn line(model: &Surrogate, best: &Observation, j: usize) -> Option<Vec<u128>> {
    let x = &best.input;
    let mut knots: Vec<_> = model
        .observations
        .iter()
        .filter(|o| o.input[..j] == x[..j] && o.input[j + 1..] == x[j + 1..])
        .map(|o| (o.input[j], o.value))
        .collect();
    knots.sort_unstable();
    let max = model.spans[j];
    let mut input = x.clone();
    input[j] = if knots.first()?.0 > 0 {
        0
    } else if knots.last()?.0 < max {
        max
    } else {
        propose(&knots, x[j], best.value)?
    };
    Some(input)
}

fn propose(knots: &[(u128, u128)], best: u128, low: u128) -> Option<u128> {
    // On smooth bowls also try a parabola through the incumbent and its
    // immediate neighbors. Use differences, never absolute floating positions.
    if knots.len() > 3 && knots.len().is_multiple_of(2) {
        if let Some(triple) = knots.windows(3).find(|w| w[1].0 == best) {
            let (a, b) = (best - triple[0].0, triple[2].0 - best);
            let l = (triple[0].1 - low) as f64 / a as f64;
            let r = (triple[2].1 - low) as f64 / b as f64;
            if l + r > 0. {
                let shift = ((l * b as f64 - r * a as f64) / (2. * (l + r))).round();
                let step = shift.abs() as u128;
                if step > 0 && step < if shift < 0. { a } else { b } {
                    return Some(if shift < 0. { best - step } else { best + step });
                }
            }
        }
    }

    // Heuristic slope, not a Lipschitz certificate. In each gap, minimize
    // max(y_left - k*t, y_right - k*(width-t)). From the lower end the
    // crossing is (width - |dy|/k)/2. For shallow slopes use the reciprocal
    // of an integer instead of rounding every rate up to one. In this case
    // |dy| * scale <= width in every gap, including at full u128 width.
    let k = knots
        .windows(2)
        .map(|w| w[1].1.abs_diff(w[0].1).div_ceil(w[1].0 - w[0].0))
        .max()?
        .max(1);
    let scale = if k == 1 {
        knots
            .windows(2)
            .filter_map(|w| (w[1].0 - w[0].0).checked_div(w[1].1.abs_diff(w[0].1)))
            .min()
            .unwrap_or(1)
    } else {
        1
    };
    let mut candidate = None;
    let mut priority = f64::NEG_INFINITY;
    for pair in knots.windows(2) {
        let [(a, y), (b, z)] = [pair[0], pair[1]];
        let width = b - a;
        if width <= 1 {
            continue;
        }
        let step = (width - y.abs_diff(z) / k * scale) / 2;
        let score = step as f64 - (y.min(z) - low) as f64 / k as f64 * scale as f64;
        if score > priority {
            priority = score;
            candidate = Some(if step == 0 {
                a + width / 2
            } else if y < z {
                a + step
            } else {
                b - step
            });
        }
    }
    candidate
}
