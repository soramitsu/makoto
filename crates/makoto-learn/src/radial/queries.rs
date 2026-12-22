//! Adaptive probes for a single radial coordinate with unknown degree
//! and a variable number of transitions. Center and degree hypotheses can
//! re-enter when the smallest feasible number of transitions rises.
use super::{axes, cost, domain, midpoint, Axis, Data, Point, Profile, MAX_CUTS};
use crate::{geometry, Bounds};

mod audit;
mod cover;
pub(super) mod subunit;
pub use audit::Check;

#[derive(Debug)]
pub struct Trace {
    pub samples: geometry::Trace,
    /// Minimum observed transitions after each query.
    pub cuts: Vec<usize>,
    /// Number of center and degree choices attaining that minimum.
    pub remaining: Vec<usize>,
    /// Probes aimed at overturning an apparently simple explanation.
    pub checks: Vec<Check>,
    pub stop: &'static str,
}

#[derive(Default)]
struct Frontier {
    axes: Vec<Axis>,
    cuts: usize,
    scratch: Vec<(i64, usize)>,
}

impl Frontier {
    fn update(&mut self, inputs: &[Bounds], data: &Data) -> Result<(), String> {
        // Adding a measurement cannot reduce the required cut count.
        self.axes
            .retain(|&a| cost(a, data, self.cuts, &mut self.scratch).is_some());
        if self.axes.is_empty() {
            let mut limit = MAX_CUTS;
            for a in axes(inputs) {
                if let Some(n) = cost(a, data, limit, &mut self.scratch) {
                    if n < limit {
                        limit = n;
                        self.axes.clear();
                    }
                    self.axes.push(a);
                }
            }
            if self.axes.is_empty() {
                return Err(format!(
                    "no radial fit with at most {MAX_CUTS} cuts after {} probes",
                    data.points.len()
                ));
            }
            self.cuts = limit;
        }
        Ok(())
    }
}

const LIMIT: usize = 160;
const MASS: u64 = 1 << 20;

impl Profile {
    // A score strictly inside a gap admits both neighboring labels. Keep
    // both possible even if their relative weights round to zero.
    fn vote(&self, p: Point, hist: &mut [u64; MAX_CUTS + 1]) {
        let z = self.axis.score(p);
        let mut label = self.first;
        for g in &self.gaps {
            if z <= g.lo {
                break;
            }
            if z < g.hi {
                let right = ((z - g.lo) as f64 / (g.hi - g.lo) as f64 * MASS as f64) as u64;
                let right = right.clamp(1, MASS - 1);
                hist[g.left] += MASS - right;
                hist[g.right] += right;
                return;
            }
            label = g.right;
        }
        hist[label] += MASS;
    }

    // With one coordinate left, bisect distinct attainable scores. This
    // avoids spending probes in large integer gaps between fourth powers.
    fn bisect(&self, pool: &[Point]) -> Option<usize> {
        let mut bins = vec![Vec::new(); self.gaps.len()];
        for (i, &p) in pool.iter().enumerate() {
            let z = self.axis.score(p);
            if let Some(j) = self.gaps.iter().position(|g| g.lo < z && z < g.hi) {
                bins[j].push((z, i));
            }
        }
        for bin in &mut bins {
            bin.sort_unstable();
            bin.dedup_by_key(|(z, _)| *z);
        }
        let (bin, gap) = bins.iter().zip(&self.gaps).max_by_key(|(v, _)| v.len())?;
        if bin.is_empty() {
            return None;
        }
        // Favor an integer radius but always test its neighbor. If no
        // perfect power lies in this gap, bisect the attainable scores.
        let mut choices = Vec::new();
        // For p >= 2 the largest radius is at most sqrt(2) * 255.
        for r in 0..=361i64 {
            let z = r.pow(self.axis.degree);
            if z > gap.hi {
                break;
            }
            if z == gap.lo {
                return Some(bin.first()?.1);
            }
            if z == gap.hi {
                return Some(bin.last()?.1);
            }
            if z > gap.lo {
                if let Ok(k) = bin.binary_search_by_key(&z, |t| t.0) {
                    choices.push(k);
                }
            }
        }
        let k = choices
            .get(choices.len() / 2)
            .copied()
            .unwrap_or(bin.len() / 2);
        Some(bin[k].1)
    }
}

fn disagreement(
    pool: &[Point],
    seen: &[bool],
    profiles: &[Profile],
    indices: impl Iterator<Item = usize>,
) -> Option<usize> {
    let total = MASS * profiles.len() as u64;
    let mut best = 0;
    let mut next = None;
    for i in indices {
        if seen[i] {
            continue;
        }
        let mut hist = [0; MAX_CUTS + 1];
        for profile in profiles {
            profile.vote(pool[i], &mut hist);
        }
        let score = total * total - hist.iter().map(|n| n * n).sum::<u64>();
        if score > best {
            best = score;
            next = Some(i);
        }
    }
    next
}

impl Frontier {
    fn choose(&self, pool: &[Point], seen: &[bool], data: &Data, middle: Point) -> Option<usize> {
        let len = self.axes.len();
        let n = len.min(LIMIT);
        let mut profiles: Vec<_> = (0..n)
            .map(|i| {
                let j = (2 * i + 1) * len / (2 * n);
                Profile::new(self.axes[j], data)
            })
            .collect();
        if len == 1 {
            return profiles[0].bisect(pool);
        }
        if len > LIMIT {
            // The initial symmetry hypothesis also participates, but can
            // never override a contradiction or justify early agreement.
            for &axis in self.axes.iter().filter(|a| a.center == middle) {
                profiles.push(Profile::new(axis, data));
            }
            if pool.len() > 2048 {
                let mut seed = data.points.len() as u64;
                let sample = (0..2048).map(|_| {
                    seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                    (seed >> 32) as usize % pool.len()
                });
                if let Some(i) = disagreement(pool, seen, &profiles, sample) {
                    return Some(i);
                }
            }
        }
        disagreement(pool, seen, &profiles, 0..pool.len())
    }
}

fn squared(p: Point, q: Point) -> i64 {
    (p[0] - q[0]).pow(2) + (p[1] - q[1]).pow(2)
}

// Probe opposite points on the same chord. A ring can otherwise look
// exactly like a small disk around the first point in its band.
struct Chord {
    coarse: Vec<usize>,
    fine: Vec<usize>,
}

impl Chord {
    fn new(pool: &[Point], middle: Point, dim: usize, size: i64) -> Self {
        let at = |d| {
            let mut p = middle;
            p[dim] += d;
            pool.iter().position(|&q| q == p)
        };
        let mut coarse: Vec<_> = [size / 2, -((size - 1) / 2)]
            .into_iter()
            .filter_map(at)
            .collect();
        let mut fine = Vec::new();
        for n in [4, 8, 16] {
            for j in (1..n / 2).step_by(2) {
                let delta = size * j / n;
                let pair = [delta, -delta].into_iter().filter_map(at);
                if n == 16 {
                    fine.extend(pair);
                } else {
                    coarse.extend(pair);
                }
            }
        }
        Self { coarse, fine }
    }
    fn next(&self, pool: &[Point], seen: &[bool], data: &Data, middle: Point) -> Option<usize> {
        let missing = |seq: &[usize]| seq.iter().copied().find(|&i| !seen[i]);
        if let Some(i) = missing(&self.coarse) {
            return Some(i);
        }
        if data.values.len() == 1 {
            return missing(&self.fine);
        }
        // When the first different response arrives on a finer chord,
        // complete its reflected pair before moving to arbitrary rows.
        let (&(p, y), others) = data.points.split_last()?;
        if y != data.points[0].1 && others.iter().all(|(_, v)| *v != y) {
            let opposite = [2 * middle[0] - p[0], 2 * middle[1] - p[1]];
            return pool
                .iter()
                .enumerate()
                .position(|(i, &q)| !seen[i] && q == opposite);
        }
        None
    }
}

// The midpoint and the first four opposite pairs are shared with the
// training procedure. Until the first distinct answer the entire branch
// can be learned offline, regardless of the numerical value of that label.
const PREFIX: usize = 9;

// Translate the learned offsets into actual pool indices. Arbitrary row
// order and translations are fine. A sparse or duplicate pool changes the
// experiment, so keep the general coverage rule in those cases.
fn cover_plan(pool: &[Point], inputs: &[Bounds]) -> Vec<(usize, usize)> {
    if pool.len() != 256 * 256 || inputs.iter().any(|b| b.max - b.min != 255) {
        return Vec::new();
    }
    let mut rows = vec![usize::MAX; pool.len()];
    for (i, &[x, y]) in pool.iter().enumerate() {
        let slot = &mut rows[((x - inputs[0].min) + 256 * (y - inputs[1].min)) as usize];
        if *slot != usize::MAX {
            return Vec::new();
        }
        *slot = i;
    }
    cover::PLAN
        .iter()
        .map(|&(x, y, n)| (rows[usize::from(x) + 256 * usize::from(y)], n))
        .collect()
}

fn coverage(pool: &[Point], seen: &[bool], data: &Data, middle: Point) -> Option<usize> {
    (0..pool.len()).filter(|&i| !seen[i]).max_by_key(|&i| {
        let p = pool[i];
        let d = squared(p, middle);
        let mut nearest = i64::MAX;
        let mut radius = i64::MAX;
        for &(q, _) in &data.points {
            nearest = nearest.min(squared(p, q));
            radius = radius.min((d - squared(q, middle)).abs());
        }
        (nearest + 2 * radius, std::cmp::Reverse(i))
    })
}

/// Query each chosen row once. Agreement applies only to the profiles
/// fitting the observed labels with the smallest number of cuts.
pub fn probe(
    rows: &[Vec<i64>],
    inputs: &[Bounds],
    budget: usize,
    mut measure: impl FnMut(usize) -> Result<Vec<i64>, String>,
) -> Result<Trace, String> {
    domain(inputs)?;
    geometry::validate(rows, budget)?;
    if rows[0].len() != 2
        || rows.iter().any(|r| {
            r.iter()
                .zip(inputs)
                .any(|(&x, b)| !(b.min..=b.max).contains(&x))
        })
    {
        return Err("radial pool must lie within the declared ranges".into());
    }
    let pool: Vec<Point> = rows.iter().map(|x| [x[0], x[1]]).collect();
    let middle = midpoint(inputs);
    let widths = [0, 1].map(|i| inputs[i].max - inputs[i].min + 1);
    let dim = usize::from(widths[1] > widths[0]);
    let size = widths[dim];
    let chord = Chord::new(&pool, middle, dim, size);
    let mut next = (0..pool.len())
        .min_by_key(|&i| squared(pool[i], middle))
        .unwrap();
    let mut seen = vec![false; pool.len()];
    let mut data = Data::default();
    let mut front = Frontier::default();
    let mut audit = audit::Audit::default();
    let mut checks = Vec::new();
    let mut plan = Vec::new();
    let mut samples = geometry::Trace {
        indices: Vec::new(),
        labels: Vec::new(),
        views: Vec::new(),
    };
    let mut remaining = Vec::new();
    let mut cuts = Vec::new();
    let mut stop = "budget";
    for step in 0..budget {
        let label = measure(next)?;
        if label.len() != 1 {
            return Err("radial requires a single output".into());
        }
        data.push(pool[next], label[0])
            .ok_or("too many distinct responses for radial")?;
        samples.indices.push(next);
        samples.labels.push(label);
        seen[next] = true;
        if data.values.len() == 1 {
            cuts.push(0);
            let count = inputs
                .iter()
                .map(|b| (b.max - b.min + 1) as usize)
                .product::<usize>();
            remaining.push(count * super::DEGREES.len());
            let measured = step + 1;
            if measured == PREFIX && measured < budget {
                plan = cover_plan(&pool, inputs);
            }
            if measured >= PREFIX && measured < budget {
                if let Some(&(index, alternatives)) = plan.get(measured - PREFIX) {
                    debug_assert!(!seen[index]);
                    checks.push(Check {
                        query: measured + 1,
                        index,
                        kind: "cover",
                        predicted: data.values[0],
                        alternatives,
                    });
                    next = index;
                    continue;
                }
            }
        } else {
            front.update(inputs, &data)?;
            cuts.push(front.cuts);
            remaining.push(front.axes.len());
            if step + 1 == budget && front.axes.len() > LIMIT {
                break;
            }
            let cx = audit::Context {
                inputs,
                pool: &pool,
                seen: &seen,
                data: &data,
            };
            if front.axes.len() == 1 {
                if let Some(check) = audit.choose(&cx, front.axes[0], front.cuts, true) {
                    if step + 1 == budget {
                        break;
                    }
                    next = check.index;
                    checks.push(check);
                    continue;
                }
            }
            if let Some(i) = chord
                .next(&pool, &seen, &data, middle)
                .or_else(|| front.choose(&pool, &seen, &data, middle))
            {
                next = i;
                continue;
            }
            if front.axes.len() <= LIMIT {
                if let Some(check) = audit.choose(&cx, front.axes[0], front.cuts, false) {
                    if step + 1 == budget {
                        break;
                    }
                    next = check.index;
                    checks.push(check);
                    continue;
                }
                stop = "minimal-agreement";
                break;
            }
        }
        if step + 1 < budget {
            next = chord
                .next(&pool, &seen, &data, middle)
                .or_else(|| coverage(&pool, &seen, &data, middle))
                .unwrap();
        }
    }
    Ok(Trace {
        samples,
        remaining,
        checks,
        cuts,
        stop,
    })
}
