//! Budgeted black-box minimization on integer boxes and finite feature pools.
//! For machine integers, coordinates and costs are offsets from their type minima.
//! Use [`big`] for unbounded coordinates or costs, in their original units.
//! In the machine-integer API,
//! a full-width axis has maximum offset u128::MAX, not a representable length.
//! Models choose queries. Only measured values can win or stop the search.

// Reserve space for short runs without trusting an unbounded user budget.
const INITIAL_CAPACITY: usize = 256;

pub mod big;

#[path = "minimize/block.rs"]
mod block;
#[path = "minimize/regions.rs"]
mod regions;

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
        self.nearest_in(input, self.observations.iter())
    }

    // Only proposal generation uses a window. Predictions still see every
    // observation. Include the incumbent exactly once even if it's older.
    fn recent(&self, best: usize) -> impl Iterator<Item = &Observation> {
        const WINDOW: usize = 64;
        let start = self.observations.len().saturating_sub(WINDOW);
        let older = (best < start).then(|| &self.observations[best]);
        older.into_iter().chain(&self.observations[start..])
    }

    fn nearest_in<'a>(
        &self,
        input: &[u128],
        rows: impl Iterator<Item = &'a Observation>,
    ) -> Neighbor {
        rows.map(|o| Neighbor {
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
        observations: Vec::with_capacity(budget.min(INITIAL_CAPACITY)),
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
    let mut seen = Visited::new(budget);
    let mut cursor = Vec::new();
    let mut rng = SEED;
    // The sum of the first d odd weights is d². Reuse that factor
    // for both corners and the midpoint on boxes with equal spans.
    let uniform = maxes.first().copied().filter(|&m| {
        // Combine differences within each group to allow vectorization
        // while still stopping early when spans differ.
        let (groups, rest) = maxes.as_chunks::<32>();
        groups
            .iter()
            .all(|row| row.iter().fold(0u128, |bits, &v| bits | (v ^ m)) == 0)
            && rest.iter().all(|&v| v == m)
    });
    let mut active = Vec::with_capacity(maxes.len());
    // For uniform blocks the first permutation can fill the entire
    // axis buffer directly. A single axis still needs its index here.
    let defer_axes = uniform.is_some_and(|m| m != 0) && maxes.len() >= block::BLOCK;
    let initial = if let Some(m) = uniform {
        if m != 0 && !defer_axes {
            active.extend(0..maxes.len());
        }
        let weight = (maxes.len() as u128).pow(2);
        let mid = m.div_ceil(2);
        Some((mid, mid.wrapping_mul(weight), m.wrapping_mul(weight)))
    } else {
        active.extend(
            maxes
                .iter()
                .enumerate()
                .filter_map(|(j, &m)| (m != 0).then_some(j)),
        );
        None
    };
    let fixed = !defer_axes && active.is_empty();
    // For a block search, reuse the active list as the shuffle buffer.
    // One movable axis retains the list for its line search.
    let count = if defer_axes {
        maxes.len()
    } else {
        active.len()
    };
    let mut blocks = block::Blocks::new(
        &mut active,
        count,
        uniform.is_some_and(|m| m <= u64::MAX as u128),
    );
    // Wider boxes leave local minima with joint probes across all axes.
    let mut regions = (2..block::PROJECTED)
        .contains(&count)
        .then(regions::Regions::new);
    let axis = active.first().copied();
    search(maxes.to_vec(), budget, at_most, |model, best, high| {
        let n = model.observations.len();
        if n > 0 && fixed {
            return Ok(None);
        }
        let candidate = match n {
            0 if let Some((mid, key, _)) = initial => Some((vec![mid; maxes.len()], key)),
            0 => Some(Visited::point(
                maxes.iter().map(|x| x.div_ceil(2)).collect(),
            )),
            1 => Some((vec![0; maxes.len()], 0)),
            2 if let Some((_, _, key)) = initial => Some((maxes.to_vec(), key)),
            2 => Some(Visited::point(maxes.to_vec())),
            _ if let Some(block) = &mut blocks => match &mut regions {
                Some(r) => r.next(block, model, best, &mut rng, &seen),
                None => block.next(model, best, &mut rng, &seen),
            },
            _ if n.is_multiple_of(8) => None,
            _ => axis.and_then(|j| line(model, best, j)).map(Visited::point),
        };
        let input = if let Some((x, _)) = candidate.filter(|(x, key)| seen.insert(model, x, *key)) {
            x
        } else {
            // A duplicate, flat block or exhausted line gets a fresh proposal.
            // Never interpret that measurement as a slope on the skipped line.
            let alternative = if let Some(block) = &mut blocks {
                block.restart();
                Some(perturb(model, best, &mut rng, false))
            } else {
                explore_box(model, best, high, &mut rng)
            };
            if let Some(x) = alternative.filter(|x| seen.insert(model, x, Visited::key(x))) {
                x
            } else {
                // The cursor advances at most once per distinct measured point.
                cursor.resize(maxes.len(), 0);
                while !seen.insert(model, &cursor, Visited::key(&cursor)) {
                    let Some(j) = cursor.iter().zip(maxes).position(|(x, m)| x < m) else {
                        return Ok(None);
                    };
                    cursor[..j].fill(0);
                    cursor[j] += 1;
                }
                cursor.clone()
            }
        };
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
    let incumbent = &model.observations[best];
    let explore = model.observations.len().is_multiple_of(16);
    let mut priority = f64::NEG_INFINITY;
    let mut candidate = None;
    for trial in 0..8 {
        let input = perturb(model, best, rng, trial % 2 == 1);
        let neighbor = model.nearest_in(&input, model.recent(best));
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
fn line(model: &Surrogate, index: usize, j: usize) -> Option<Vec<u128>> {
    let best = &model.observations[index];
    let x = &best.input;
    let mut knots: Vec<_> = model
        .recent(index)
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

const SEED: u64 = 0x6d616b6f746f;
const STRIDE: u64 = 0x9e3779b97f4a7c15;
// SplitMix64, shared with the recording sampler. Widen for box coordinates.
pub(super) const fn word(state: &mut u64) -> u128 {
    *state = state.wrapping_add(STRIDE);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
    (z ^ (z >> 31)) as u128
}

fn perturb(model: &Surrogate, best: usize, rng: &mut u64, subset: bool) -> Vec<u128> {
    let mut input = model.observations[best].input.clone();
    for (x, &max) in input.iter_mut().zip(&model.spans) {
        if subset && word(rng) & 1 == 0 {
            continue;
        }
        let bits = word(rng) << 64 | word(rng);
        *x = if max == u128::MAX {
            bits
        } else {
            bits % (max + 1)
        };
    }
    input
}

// Index by weighted distance from the lower corner, modulo 2^128. A block
// updates just the changed terms. Equal distances (including wraparound)
// only narrow the comparison: exact rows decide equality. Keep the rows in
// one place, the observation log, rather than duplicating every wide input.
struct Visited {
    keys: Vec<u128>,
    // A zero marks an empty slot. Occupied slots hold one-based row numbers.
    // Keys and observations use the same zero-based row number.
    // The number of slots is a power of two and the load at most 1/2.
    slots: Vec<usize>,
}

impl Visited {
    const END: usize = 0;

    fn new(budget: usize) -> Self {
        let capacity = budget.min(INITIAL_CAPACITY);
        Self {
            keys: Vec::with_capacity(capacity),
            // Start sparsely for short searches. Limit the initial table
            // to 1024 slots (8 KiB on 64-bit machines).
            slots: vec![Self::END; (capacity * 8).clamp(2, 1024).next_power_of_two()],
        }
    }

    fn point(x: Vec<u128>) -> (Vec<u128>, u128) {
        let key = Self::key(&x);
        (x, key)
    }

    fn term(j: usize, x: u128) -> u128 {
        // A u128 slice index is less than isize::MAX, so its odd
        // weight fits in usize. Only the product can wrap.
        x.wrapping_mul((2 * j + 1) as u128)
    }

    fn key(x: &[u128]) -> u128 {
        x.iter()
            .enumerate()
            .fold(0u128, |sum, (j, &v)| sum.wrapping_add(Self::term(j, v)))
    }

    // Fold high and low bits before mixing the sum into a bucket.
    // Inputs with matching sums still require exact comparison.
    fn bucket(key: u128, len: usize) -> usize {
        let folded = key as u64 ^ ((key >> 64) as u64).rotate_left(23);
        (folded.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> (64 - len.trailing_zeros())) as usize
    }

    // Triangular offsets visit every slot in a power-of-two table.
    // For 0 <= i < j < len, (j-i)(j+i+1) cannot be a multiple of
    // 2*len since one factor is odd and the other is below 2*len.
    // There are no deletions, so the first vacant slot ends a lookup.
    #[inline(always)]
    fn locate(&self, key: u128, mut matches: impl FnMut(usize) -> bool) -> usize {
        let mask = self.slots.len() - 1;
        let mut slot = Self::bucket(key, self.slots.len());
        let mut distance = 1;
        loop {
            let row = self.slots[slot];
            if row == Self::END || matches(row - 1) {
                return slot;
            }
            slot = (slot + distance) & mask;
            distance += 1;
        }
    }

    #[inline(always)]
    fn lookup(&self, model: &Surrogate, x: &[u128], key: u128) -> usize {
        self.locate(key, |i| {
            self.keys[i] == key && model.observations[i].input == x
        })
    }

    fn contains(&self, model: &Surrogate, x: &[u128], key: u128) -> bool {
        self.slots[self.lookup(model, x, key)] != Self::END
    }

    // Reinsert the known distinct rows under the new mask. The pending
    // key was also checked before growth, so only find a free slot.
    #[inline(never)]
    fn grow(&mut self, key: u128) -> usize {
        let len = self.slots.len() * 2;
        self.slots.fill(Self::END);
        self.slots.resize(len, Self::END);
        for (i, &prior) in self.keys.iter().enumerate() {
            let slot = self.locate(prior, |_| false);
            self.slots[slot] = i + 1;
        }
        self.locate(key, |_| false)
    }

    #[inline(always)]
    fn insert(&mut self, model: &Surrogate, x: &[u128], key: u128) -> bool {
        debug_assert_eq!(key, Self::key(x));
        let mut slot = self.lookup(model, x, key);
        if self.slots[slot] != Self::END {
            return false;
        }
        if 2 * self.keys.len() == self.slots.len() {
            slot = self.grow(key);
        }
        self.slots[slot] = self.keys.len() + 1;
        self.keys.push(key);
        true
    }
}
