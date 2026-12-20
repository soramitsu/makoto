//! Adaptive teacher queries on a finite pool. Views compete on predictions
//! made *before* each observation. Their weights guide sampling only. The
//! integer source fitter and the proof checker never use predicted labels.

#[cfg(test)]
mod tests;

/// Maximum number of sequential queries in one search.
pub const MAX_PROBES: usize = 256;

/// Competing notions of proximity in range-normalized feature space.
#[derive(Clone, Debug, PartialEq)]
pub enum Geometry {
    /// Interpolate the two closest rows using inverse squared distance.
    Joint,
    /// Interpolate between the nearest measured values on one input axis.
    Axis(usize),
    /// Interpolate on a direction fitted from input/output covariances.
    /// Coefficients are in normalized input order. Zero means use Joint.
    Projection(Vec<f64>),
}

/// Acquisition order and outcomes. Each entry in `views` is a geometry and
/// its final normalized prediction weight, not a calibrated probability.
#[derive(Debug, PartialEq)]
pub struct Trace {
    pub indices: Vec<usize>,
    pub labels: Vec<Vec<i64>>,
    pub views: Vec<(Geometry, f64)>,
}

// Normalize columns using only the supplied rows. In particular no output
// ranges can be read from the unqueried part of the pool.
fn normalize(rows: &[Vec<i64>]) -> Vec<Vec<f64>> {
    let mut low = rows[0].clone();
    let mut high = low.clone();
    for row in rows {
        for (i, &x) in row.iter().enumerate() {
            low[i] = low[i].min(x);
            high[i] = high[i].max(x);
        }
    }
    rows.iter()
        .map(|row| {
            row.iter()
                .enumerate()
                .map(|(i, &x)| x.abs_diff(low[i]) as f64 / high[i].abs_diff(low[i]).max(1) as f64)
                .collect()
        })
        .collect()
}

fn dot(x: &[f64], y: &[f64]) -> f64 {
    x.iter().zip(y).map(|(a, b)| a * b).sum()
}

// For each output, find the direction with greatest linear covariance.
// Use the strongest of these directions as a shared scalar embedding.
fn projection(pool: &[Vec<f64>], indices: &[usize], labels: &[Vec<f64>]) -> Vec<f64> {
    let mut direction = vec![0.; pool[0].len()];
    let mut best = 0.;
    for j in 0..labels[0].len() {
        let mean = labels.iter().map(|y| y[j]).sum::<f64>() / labels.len() as f64;
        let mut cov = vec![0.; direction.len()];
        for (&i, y) in indices.iter().zip(labels) {
            for (c, x) in cov.iter_mut().zip(&pool[i]) {
                *c += x * (y[j] - mean);
            }
        }
        let energy = dot(&cov, &cov);
        if energy > best {
            best = energy;
            direction = cov;
        }
    }
    direction
}

#[derive(Clone, Copy)]
struct Blend {
    a: usize,
    b: usize,
    // Probability of the second measured response.
    p: f64,
}

impl Blend {
    fn point(a: usize) -> Self {
        Self { a, b: a, p: 0. }
    }

    fn moments(self, y: &[Vec<f64>], j: usize) -> (f64, f64) {
        let a = y[self.a][j];
        let b = y[self.b][j];
        (a + self.p * (b - a), a * a + self.p * (b * b - a * a))
    }
}

// Maintain two nearest neighbors incrementally. Ties prefer older readings.
#[derive(Clone, Copy)]
struct Neighbors([(f64, usize); 2]);

impl Neighbors {
    fn insert(&mut self, distance: f64, slot: usize) {
        if distance < self.0[1].0 {
            self.0[1] = (distance, slot);
            if distance < self.0[0].0 {
                self.0.swap(0, 1);
            }
        }
    }

    fn blend(self) -> Blend {
        let [(u, a), (v, b)] = self.0;
        if u == 0. || v.is_infinite() {
            return Blend::point(a);
        }
        Blend {
            a,
            b,
            p: u / (u + v),
        }
    }
}

struct View {
    geometry: Geometry,
    weight: f64,
    knots: Vec<(f64, usize)>,
}

impl View {
    fn new(geometry: Geometry, weight: f64) -> Self {
        Self {
            geometry,
            weight,
            knots: Vec::new(),
        }
    }

    fn coordinate(&self, x: &[f64]) -> f64 {
        match &self.geometry {
            Geometry::Axis(j) => x[*j],
            Geometry::Projection(direction) => dot(direction, x),
            Geometry::Joint => unreachable!(),
        }
    }

    fn refresh(&mut self, pool: &[Vec<f64>], indices: &[usize], labels: &[Vec<f64>]) {
        self.knots.clear();
        match &mut self.geometry {
            Geometry::Joint => return,
            Geometry::Projection(direction) => {
                *direction = projection(pool, indices, labels);
                if direction.iter().all(|&x| x == 0.) {
                    return;
                }
            }
            Geometry::Axis(_) => {}
        }
        for (slot, &index) in indices.iter().enumerate() {
            self.knots.push((self.coordinate(&pool[index]), slot));
        }
        // A projection may collapse distinct rows. Keep the earliest label
        // at each knot and let subsequent errors penalize that view.
        self.knots.sort_by(|a, b| a.0.total_cmp(&b.0));
        self.knots.dedup_by(|a, b| a.0 == b.0);
    }

    fn predict(&self, x: &[f64], nearest: Neighbors) -> Blend {
        if self.knots.is_empty() {
            return nearest.blend();
        }
        let q = self.coordinate(x);
        let i = self.knots.partition_point(|&(k, _)| k < q);
        if i == 0 || i == self.knots.len() {
            return Blend::point(self.knots[i.saturating_sub(1)].1);
        }
        let (left, a) = self.knots[i - 1];
        let (right, b) = self.knots[i];
        Blend {
            a,
            b,
            p: (q - left) / (right - left),
        }
    }
}

// Variance of a mixture includes both local ambiguity and disagreement
// between geometries. Preserve a small preference for uncovered inputs.
fn priority(
    views: &[View],
    x: &[f64],
    nearest: Neighbors,
    labels: &[Vec<f64>],
    coverage: f64,
) -> f64 {
    let width = labels[0].len();
    let mut mean = [0.; 8];
    let mut second = 0.;
    for view in views {
        let blend = view.predict(x, nearest);
        for (j, m) in mean[..width].iter_mut().enumerate() {
            let (first, square) = blend.moments(labels, j);
            *m += view.weight * first;
            second += view.weight * square;
        }
    }
    (second - dot(&mean, &mean)).max(0.) / width as f64 + 0.005 * coverage
}

/// Choose exactly `budget` distinct pool indices and call `measure` once per
/// index. Supports 2..=65536 rows with 1..=16 scalar features and 1..=8
/// output coordinates. Identical feature rows may represent distinct inputs.
/// The callback can fail and is the only source of labels.
///
/// The first two probes span the pool, then every eighth probe is reserved
/// for coverage. All others maximize mixture variance plus a distance bonus.
/// Ties use pool order. No early termination or guarantee on unobserved rows.
pub fn probe(
    rows: &[Vec<i64>],
    budget: usize,
    measure: impl FnMut(usize) -> Result<Vec<i64>, String>,
) -> Result<Trace, String> {
    resume(rows, budget, measure, Vec::new())
}

pub(crate) fn validate(rows: &[Vec<i64>], budget: usize) -> Result<(), String> {
    if !(2..=65536).contains(&rows.len())
        || !(1..=16).contains(&rows[0].len())
        || rows.iter().any(|x| x.len() != rows[0].len())
    {
        return Err("geometry needs 2..=65536 rows of 1..=16 features".into());
    }
    if !(2..=MAX_PROBES).contains(&budget) || budget > rows.len() {
        return Err(format!(
            "--probes needs 2..={} rows from this pool",
            MAX_PROBES.min(rows.len())
        ));
    }
    Ok(())
}

// If a more specific acquisition model fails, initialize the interpolators
// from its actual transcript without asking the teacher for any repeats.
pub(crate) fn resume(
    rows: &[Vec<i64>],
    budget: usize,
    mut measure: impl FnMut(usize) -> Result<Vec<i64>, String>,
    prefix: Vec<(usize, Vec<i64>)>,
) -> Result<Trace, String> {
    validate(rows, budget)?;
    let pool = normalize(rows);
    let axes: Vec<_> = (0..rows[0].len())
        .filter(|&j| pool.iter().any(|x| x[j] != 0.))
        .collect();
    let mut views = match axes.as_slice() {
        [] => vec![View::new(Geometry::Joint, 1.)],
        &[j] => vec![View::new(Geometry::Axis(j), 1.)],
        _ => {
            let mut views = vec![
                View::new(Geometry::Joint, 1. / 3.),
                View::new(Geometry::Projection(vec![]), 1. / 3.),
            ];
            for &j in &axes {
                views.push(View::new(Geometry::Axis(j), 1. / (3 * axes.len()) as f64));
            }
            views
        }
    };
    let mut indices = Vec::with_capacity(budget);
    let mut labels: Vec<Vec<i64>> = Vec::with_capacity(budget);
    let mut scaled = Vec::new();
    let mut seen = vec![false; pool.len()];
    let mut near = vec![Neighbors([(f64::INFINITY, 0); 2]); pool.len()];
    let mut past = prefix.into_iter();
    for slot in 0..budget {
        let (next, y) = if let Some(known) = past.next() {
            known
        } else {
            let mut best = f64::NEG_INFINITY;
            let mut next = 0;
            for (i, x) in pool.iter().enumerate() {
                if seen[i] {
                    continue;
                }
                let distance = near[i].0[0].0 / axes.len().max(1) as f64;
                let score = if slot == 0 {
                    -dot(x, x)
                } else if slot == 1 || (slot + 1) % 8 == 0 {
                    distance
                } else {
                    priority(&views, x, near[i], &scaled, distance)
                };
                if score > best {
                    best = score;
                    next = i;
                }
            }
            (next, measure(next)?)
        };
        if !(1..=8).contains(&y.len()) || labels.first().is_some_and(|first| y.len() != first.len())
        {
            return Err(format!(
                "expected consistent 1..=8 outputs at pool row {next}"
            ));
        }
        seen[next] = true;
        indices.push(next);
        labels.push(y);
        scaled = normalize(&labels);
        // Evaluate the old interpolation against the new label. Only the
        // common output scale includes this label. Refresh knots afterwards.
        if slot > 0 {
            let mut total = 0.;
            for view in &mut views {
                let blend = view.predict(&pool[next], near[next]);
                let mse = scaled[slot]
                    .iter()
                    .enumerate()
                    .map(|(j, y)| {
                        let error = blend.moments(&scaled, j).0 - y;
                        error * error
                    })
                    .sum::<f64>()
                    / scaled[slot].len() as f64;
                view.weight /= 1. + 4. * mse;
                total += view.weight;
            }
            for view in &mut views {
                view.weight /= total;
            }
        }
        for view in &mut views {
            view.refresh(&pool, &indices, &scaled);
        }
        for (i, x) in pool.iter().enumerate() {
            if !seen[i] {
                let square = x
                    .iter()
                    .zip(&pool[next])
                    .map(|(a, b)| (a - b) * (a - b))
                    .sum();
                near[i].insert(square, slot);
            }
        }
    }
    Ok(Trace {
        indices,
        labels,
        views: views.into_iter().map(|v| (v.geometry, v.weight)).collect(),
    })
}
