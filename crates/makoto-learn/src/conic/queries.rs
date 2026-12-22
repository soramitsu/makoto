//! Sequential queries on the feasible center intervals. Subsampling guides
//! exploration only. Agreement requires an exhaustive vote over the pool.

use super::{difference, domain, value, Gap, Point, Space, Strip};
use crate::{geometry, Bounds};

#[derive(Debug)]
pub struct Trace {
    pub samples: geometry::Trace,
    /// Feasible signed forms and centers, without counting threshold choices.
    pub remaining: Vec<usize>,
    pub stop: &'static str,
}

const LIMIT: usize = 256;
const ONE: u64 = 1 << 20;

impl Gap {
    // Uniform vote over all integer thresholds lo..hi. The strict interior
    // is preserved under rounding (the full coordinate span is below ONE).
    fn vote(&self, point: Point) -> u64 {
        let z = value(self.form, difference(point, self.center));
        ((z.clamp(self.lo, self.hi) - self.lo) as u64 * ONE) / (self.hi - self.lo) as u64
    }
}

impl Space {
    // Screen for radial symmetry about the input midpoint. Break ties
    // by distance from previous queries. A violation drops this preference.
    fn radial(&self, pool: &[Point], nearest: &[i64], center: Point) -> Option<usize> {
        let gap = Gap::new([1, 0, 1], center, &self.classes);
        if gap.lo >= gap.hi {
            return None;
        }
        pool.iter()
            .enumerate()
            .filter_map(|(i, &p)| {
                let z = value(gap.form, difference(p, center));
                (gap.lo < z && z < gap.hi).then_some((
                    (2 * z - gap.lo - gap.hi).abs(),
                    -nearest[i],
                    i,
                ))
            })
            .min()
            .map(|(_, _, i)| i)
    }

    // Stratify across all feasible (form,x,y) triples without expanding
    // the y intervals. Every center contributes when count <= LIMIT.
    fn sample(&self, strips: &[Strip], count: usize) -> Vec<Gap> {
        let n = count.min(LIMIT);
        let mut gaps = Vec::with_capacity(n);
        let mut base = 0;
        for strip in strips {
            while gaps.len() < n {
                let index = ((2 * gaps.len() + 1) as u64 * count as u64 / (2 * n) as u64) as usize;
                if index >= base + strip.len() {
                    break;
                }
                let center = [strip.x, strip.lo + (index - base) as i64];
                let gap = Gap::new(strip.form, center, &self.classes);
                debug_assert!(gap.lo < gap.hi);
                gaps.push(gap);
            }
            base += strip.len();
        }
        gaps
    }

    fn next(&self, pool: &[Point], seen: &[bool], count: usize, slot: usize) -> Option<usize> {
        let mut gaps = self.sample(&self.strips, count);
        // Oversample circles when many more tilted forms remain feasible.
        let end = self
            .strips
            .partition_point(|s| s.form[0] == s.form[2] && s.form[1] == 0);
        if end > 0 && count > LIMIT {
            let circles = &self.strips[..end];
            let n = circles.iter().map(Strip::len).sum();
            gaps.extend(self.sample(circles, n));
        }
        // Early on use a deterministic subset of large pools. Resolve close
        // competitors over the full pool, including one-point disagreements.
        if pool.len() > 2048 && count > LIMIT {
            let mut seed = (slot + 1) as u64;
            let candidates = (0..2048).map(|_| {
                seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                (seed >> 32) as usize % pool.len()
            });
            if let Some(i) = best_vote(pool, seen, &gaps, candidates) {
                return Some(i);
            }
        }
        best_vote(pool, seen, &gaps, 0..pool.len())
    }
}

fn best_vote(
    pool: &[Point],
    seen: &[bool],
    gaps: &[Gap],
    candidates: impl Iterator<Item = usize>,
) -> Option<usize> {
    let total = gaps.len() as u64 * ONE;
    let mut best = 0;
    let mut result = None;
    for i in candidates {
        if seen[i] {
            continue;
        }
        let votes: u64 = gaps.iter().map(|g| g.vote(pool[i])).sum();
        let balance = votes.min(total - votes);
        if balance > best {
            best = balance;
            result = Some(i);
        }
    }
    result
}

/// Measure at most `budget` distinct indices. The only source of labels is
/// `measure`. A third response or an infeasible class ordering ends the search.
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
        return Err("conic pool rows must lie in the two declared input ranges".into());
    }
    let pool: Vec<Point> = rows.iter().map(|row| [row[0], row[1]]).collect();
    let mut nearest = vec![i64::MAX; pool.len()];
    let mut seen = vec![false; pool.len()];
    let mut space = Space::new(inputs);
    let mut indices = Vec::new();
    let mut labels = Vec::new();
    let mut classes = Vec::new();
    let mut remaining = Vec::new();
    let mut stop = "budget";
    let center = super::midpoint(inputs);
    let distance = |a, b| value([1, 0, 1], difference(a, b));
    let mut next = (0..pool.len())
        .min_by_key(|&i| distance(pool[i], center))
        .unwrap();
    for slot in 0..budget {
        let y = measure(next)?;
        if y.len() != 1 {
            return Err("conic requires a single output".into());
        }
        let class = classes.iter().position(|&v| v == y[0]).unwrap_or_else(|| {
            classes.push(y[0]);
            classes.len() - 1
        });
        if class > 1 {
            return Err("conic requires at most two observed output values".into());
        }
        indices.push(next);
        labels.push(y);
        seen[next] = true;
        let point = pool[next];
        space.observe(point, class);
        let count = space.count();
        remaining.push(count);
        if count == 0 {
            return Err(format!("no separating conic after {} probes", slot + 1));
        }
        // A sampled vote cannot establish agreement. At the cap there
        // is no need to compute one just to choose an unused next row.
        if slot + 1 == budget && count > LIMIT {
            break;
        }
        for (d, &p) in nearest.iter_mut().zip(&pool) {
            *d = (*d).min(distance(point, p));
        }
        if classes.len() == 2 {
            if let Some(i) = space
                .radial(&pool, &nearest, center)
                .or_else(|| space.next(&pool, &seen, count, slot))
            {
                next = i;
                continue;
            }
            if count <= LIMIT {
                stop = "agreement";
                break;
            }
        }
        if slot + 1 < budget {
            // Coverage until the second class appears, or when a sample of
            // the large feasible set happened to agree on the whole pool.
            next = (0..pool.len())
                .filter(|&i| !seen[i])
                .max_by_key(|&i| {
                    let [x, y] = pool[i];
                    let edge = [
                        x - inputs[0].min,
                        inputs[0].max - x,
                        y - inputs[1].min,
                        inputs[1].max - y,
                    ]
                    .into_iter()
                    .min()
                    .unwrap();
                    // Reserve room around a trial point for a small unseen
                    // region. The second measurement still spans the box.
                    let radius = if slot == 0 {
                        nearest[i]
                    } else {
                        nearest[i].min((2 * edge + 1).pow(2))
                    };
                    (radius, nearest[i], std::cmp::Reverse(i))
                })
                .unwrap();
        }
    }
    Ok(Trace {
        samples: geometry::Trace {
            indices,
            labels,
            views: vec![],
        },
        remaining,
        stop,
    })
}
