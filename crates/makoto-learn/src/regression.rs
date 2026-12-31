//! Fit an affine function or a shallow rectified network with an affine skip.
//! Floating point is used only to propose parameters. Selection within a fit
//! scores the exact signed integer division and clipping used at inference.

use crate::general::{Bounds, Linear, Model, Sample};

pub(crate) mod deep;

pub(crate) fn affine(train: &[Sample], output: Bounds) -> Option<Model> {
    Fit::new(train, output)?.quantize(&[])
}

/// Squared residual after refitting the readout with one more feature.
/// For graph layers, many different activations share the same prefix.
/// Projecting off its QR basis avoids solving for each proposal separately.
pub(crate) fn incremental_loss(
    train: &[Sample],
    output: Bounds,
) -> Option<impl Fn(&[f64]) -> Option<f64> + '_> {
    let fit = Fit::new(train, output)?;
    let loss = dot(&fit.residual, &fit.residual);
    if loss < 1e-10 * train.len() as f64 {
        return None;
    }
    Some(move |column: &[f64]| {
        debug_assert_eq!(column.len(), train.len());
        let mean = column.iter().sum::<f64>() / column.len() as f64;
        let scale = column.iter().map(|x| (x - mean).powi(2)).sum::<f64>();
        let residual = fit
            .basis
            .iter()
            .fold(scale, |remaining, c| remaining - dot(column, &c.q).powi(2));
        if residual <= scale * 1e-12 {
            return None;
        }
        let remaining = loss - dot(column, &fit.residual).powi(2) / residual;
        Some(if remaining <= loss * 1e-12 {
            0.
        } else {
            remaining
        })
    })
}

/// Train the requested widths in one pass. A unit is max(0, v·x - t), with
/// v drawn from axes, pair sums and pair differences. Each step optimizes
/// the threshold t and refits *all* output weights, including the skip.
/// Stop at zero residual or when no independent unit improves the fit.
pub(crate) fn relu_path(train: &[Sample], output: Bounds, widths: &[usize]) -> Vec<(usize, Model)> {
    let Some(mut fit) = Fit::new(train, output) else {
        return Vec::new();
    };
    let mut hidden = Vec::new();
    let mut path = Vec::new();
    let max = widths.iter().copied().max().unwrap_or(0);
    for width in 1..=max {
        let Some(unit) = fit.best_unit() else { break };
        let data = train
            .iter()
            .map(|s| {
                let x = unit
                    .weights
                    .iter()
                    .zip(&s.x)
                    .map(|(a, b)| a * b)
                    .sum::<i64>();
                (x + unit.bias).max(0)
            })
            .collect();
        if !fit.add_column(data, fit.dim + hidden.len()) {
            break;
        }
        hidden.push(unit);
        if widths.contains(&width) {
            if let Some(model) = fit.quantize(&hidden) {
                path.push((width, model));
            }
        }
    }
    // A fit that converges at three units also satisfies a requested
    // capacity of four, even when three was not itself requested.
    if !hidden.is_empty() && hidden.len() < max {
        if let Some(model) = fit.quantize(&hidden) {
            for &capacity in widths.iter().filter(|&&w| w > hidden.len()) {
                path.push((capacity, model.clone()));
            }
        }
    }
    path
}

fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).map(|(a, b)| a * b).sum()
}

fn center(data: impl Iterator<Item = i64>) -> Vec<f64> {
    let mut x: Vec<_> = data.map(|v| v as f64).collect();
    let mean = x.iter().sum::<f64>() / x.len() as f64;
    for v in &mut x {
        *v -= mean;
    }
    x
}

// Incremental QR on centered columns. The intercept is fitted separately
// after quantization. Keep the raw column for integer scoring.
struct Column {
    slot: usize,
    raw: Vec<i64>,
    q: Vec<f64>,
    r: Vec<f64>,
    coefficient: f64,
}

struct Fit<'a> {
    train: &'a [Sample],
    output: Bounds,
    dim: usize,
    residual: Vec<f64>,
    basis: Vec<Column>,
}

impl<'a> Fit<'a> {
    fn new(train: &'a [Sample], output: Bounds) -> Option<Self> {
        let dim = train.first()?.x.len();
        let range = i64::from(i32::MIN)..=i64::from(u32::MAX);
        if !range.contains(&output.min)
            || !range.contains(&output.max)
            || train.iter().any(|s| {
                s.x.len() != dim
                    || !s.x.iter().all(|v| range.contains(v))
                    || !(output.min..=output.max).contains(&s.y)
            })
        {
            return None;
        }
        let mut fit = Self {
            train,
            output,
            dim,
            residual: center(train.iter().map(|s| s.y)),
            basis: Vec::new(),
        };
        for axis in 0..dim {
            fit.add_column(train.iter().map(|s| s.x[axis]).collect(), axis);
        }
        Some(fit)
    }

    fn add_column(&mut self, raw: Vec<i64>, slot: usize) -> bool {
        let mut q = center(raw.iter().copied());
        let scale = dot(&q, &q);
        let mut r = vec![0.; self.basis.len()];
        // Reorthogonalize to keep nearly dependent features stable.
        for _ in 0..2 {
            for (c, projection) in self.basis.iter().zip(&mut r) {
                let d = dot(&q, &c.q);
                *projection += d;
                for (x, u) in q.iter_mut().zip(&c.q) {
                    *x -= d * u;
                }
            }
        }
        let norm = dot(&q, &q).sqrt();
        if norm <= scale.sqrt() * 1e-12 {
            return false;
        }
        r.push(norm);
        for x in &mut q {
            *x /= norm;
        }
        let coefficient = dot(&q, &self.residual);
        for (x, u) in self.residual.iter_mut().zip(&q) {
            *x -= coefficient * u;
        }
        self.basis.push(Column {
            slot,
            raw,
            q,
            r,
            coefficient,
        });
        true
    }

    fn solve(&self, project: impl Fn(&Column) -> f64) -> Vec<f64> {
        let mut result: Vec<_> = self.basis.iter().map(project).collect();
        for (j, c) in self.basis.iter().enumerate().rev() {
            let weight = result[j] / c.r[j];
            result[j] = weight;
            for (x, r) in result[..j].iter_mut().zip(&c.r) {
                *x -= weight * r;
            }
        }
        result
    }

    fn best_unit(&self) -> Option<Linear> {
        let loss = dot(&self.residual, &self.residual);
        if loss < 1e-10 * self.train.len() as f64 {
            return None;
        }
        let mut best = None;
        let mut best_gain = loss * 1e-12;
        let mut sorted = Vec::with_capacity(self.train.len());
        for i in 0..self.dim {
            // The first case is the axis itself. Opposite directions
            // are redundant because the skip can absorb the difference.
            let pairs = (i + 1..self.dim).flat_map(|j| [(j, -1), (j, 1)]);
            for (j, sign) in std::iter::once((i, 0)).chain(pairs) {
                sorted.clear();
                sorted.extend(
                    self.train
                        .iter()
                        .enumerate()
                        .map(|(k, s)| (s.x[i] + sign * s.x[j], k)),
                );
                sorted.sort_unstable();
                if let Some((gain, t)) = self.knot(&sorted, best_gain, false) {
                    let mut weights = vec![0; self.dim];
                    weights[j] = sign;
                    weights[i] = 1;
                    best = Some(Linear { weights, bias: -t });
                    best_gain = gain;
                    if best_gain >= loss * (1. - 1e-12) {
                        return best;
                    }
                }
            }
        }
        best
    }

    /// On each interval between observed projections z, h(t)=max(0,z-t)
    /// is a linear combination of two fixed vectors u=z·[z>t] and v=[z>t].
    /// If P projects off the current basis and r is the residual, adding
    /// the unit reduces squared error by (r·h)² / ||P h||². Suffix moments
    /// let us evaluate all intervals in one sweep, including unseen knots.
    fn knot(
        &self,
        sorted: &[(i64, usize)],
        mut best: f64,
        through_zero: bool,
    ) -> Option<(f64, i64)> {
        let n = sorted.len() as f64;
        let lo = sorted.first()?.0;
        let hi = sorted.last()?.0;
        if lo == hi {
            return None;
        }
        let origin = (lo + hi) / 2;
        let mut answer = None;
        let mut distance = f64::INFINITY;
        let mut projections = vec![(0., 0.); self.basis.len()];
        let (mut count, mut sum, mut squares) = (0., 0., 0.);
        let (mut p, mut q) = (0., 0.);
        for pair in sorted.windows(2).rev() {
            let (z, index) = pair[1];
            let x = (z - origin) as f64;
            count += 1.;
            sum += x;
            squares += x * x;
            p += x * self.residual[index];
            q += self.residual[index];
            for ((u, v), col) in projections.iter_mut().zip(&self.basis) {
                *u += x * col.q[index];
                *v += col.q[index];
            }
            let prev = pair[0].0;
            if z == prev || (through_zero && (prev > 0 || z <= 0)) {
                continue;
            }
            // ||P h||² = a - 2tb + t²c, r·h = p - tq.
            let mut a = squares - sum * sum / n;
            let mut b = sum - sum * count / n;
            let mut c = count - count * count / n;
            for &(u, v) in &projections {
                a -= u * u;
                b -= u * v;
                c -= v * v;
            }
            // Near a perfect fit on large inputs, adjacent knots can
            // have indistinguishable gains. Prefer the one nearest
            // the stationary point of the ratio.
            let point = (p * b - q * a) / (p * c - q * b);
            let mut consider = |t: i64| {
                if t <= lo || t >= hi {
                    return;
                }
                let shift = (t - origin) as f64;
                let norm = a + shift * (shift * c - 2. * b);
                if norm <= 1e-12 * (hi - lo) as f64 * (hi - lo) as f64 * n {
                    return;
                }
                let corr = p - shift * q;
                let gain = corr * corr / norm;
                let delta = (point - shift).abs();
                if gain > best * (1. + 1e-12)
                    || (answer.is_some() && gain >= best * (1. - 1e-12) && delta < distance)
                {
                    distance = delta;
                    best = gain;
                    answer = Some((gain, t));
                }
            };
            if through_zero {
                consider(0);
                return answer;
            }
            consider(prev);
            // The sole interior maximum, if present, is between these
            // two integer knots. Only the endpoints can win otherwise.
            if z - prev > 1 && point > (prev - origin) as f64 && point < x {
                consider(origin + point.floor() as i64);
                consider(origin + point.ceil() as i64);
            }
        }
        answer
    }

    fn quantize(&self, hidden: &[Linear]) -> Option<Model> {
        let (mut linear, divisor) = self.readout(self.dim + hidden.len())?;
        if hidden.is_empty() {
            return Some(Model::Affine { linear, divisor });
        }
        let units: Vec<_> = hidden
            .iter()
            .cloned()
            .zip(linear.weights.drain(self.dim..))
            .filter(|(_, w)| *w != 0)
            .collect();
        (!units.is_empty()).then_some(Model::Relu {
            linear,
            hidden: units,
            divisor,
        })
    }

    fn readout(&self, width: usize) -> Option<(Linear, i64)> {
        let real = self.solve(|c| c.coefficient);
        // Division truncates toward zero. The center of the integer
        // numerator interval for label y is d*y + (d-1)*sign(y)/2.
        // Project the correction once for all candidate denominators.
        let signs = center(self.train.iter().map(|s| s.y.signum()));
        let correction = self.solve(|c| dot(&c.q, &signs));
        let mut best = None;
        let mut score = (i64::MAX, i128::MAX);
        let mut sums = vec![0i128; self.train.len()];
        for d in divisors(&real) {
            let mut weights = vec![0; width];
            sums.fill(0);
            for ((column, &w), delta) in self.basis.iter().zip(&real).zip(&correction) {
                let a = (w * d as f64 + delta * (d - 1) as f64 / 2.).round() as i64;
                weights[column.slot] = a;
                if a != 0 {
                    for (s, v) in sums.iter_mut().zip(&column.raw) {
                        *s += i128::from(a) * i128::from(*v);
                    }
                }
            }
            let Some(bias) = self.bias(&sums, d) else {
                continue;
            };
            let mut loss = (0, 0);
            for (s, sample) in sums.iter().zip(self.train) {
                let value = (s + i128::from(bias)) / i128::from(d);
                let y = value.clamp(self.output.min.into(), self.output.max.into()) as i64;
                let error = (y - sample.y).abs();
                loss.0 = loss.0.max(error);
                loss.1 += i128::from(error);
            }
            if loss < score {
                best = Some((Linear { weights, bias }, d));
                score = loss;
                if score.0 == 0 {
                    break;
                }
            }
        }
        best
    }

    // For each target derive the interval of biases which produce it.
    // Truncation is toward zero, and clipping removes one bound at each
    // endpoint. If the intervals disagree, balance the two worst misses.
    fn bias(&self, sums: &[i128], divisor: i64) -> Option<i64> {
        let d = i128::from(divisor);
        let (mut lo, mut hi) = (i128::MIN, i128::MAX);
        for (&s, sample) in sums.iter().zip(self.train) {
            let y = sample.y;
            let b = i128::from(y) * d - s;
            if y > self.output.min {
                lo = lo.max(if y > 0 { b } else { b - d + 1 });
            }
            if y < self.output.max {
                hi = hi.min(if y < 0 { b } else { b + d - 1 });
            }
        }
        let b = if lo <= hi {
            0i128.clamp(lo, hi)
        } else {
            (lo + hi) / 2
        };
        b.try_into().ok()
    }
}

// Try small denominators, fixed-point scales and the convergents of each
// fitted weight. This can recover an uncommon exact rational cheaply.
fn divisors(weights: &[f64]) -> Vec<i64> {
    let mut scales: Vec<_> = (1..=128)
        .chain([255, 256, 257, 512, 1024, 4096, 65536, 1 << 20])
        .collect();
    for w in weights {
        let mut fraction = w.abs().fract();
        let (mut prev, mut curr) = (0, 1);
        while fraction >= 1e-6 {
            let r = 1. / fraction;
            let next = curr * r.floor() as i64 + prev;
            if next > 1 << 20 {
                break;
            }
            scales.push(next);
            prev = curr;
            curr = next;
            fraction = r.fract();
        }
    }
    scales.sort_unstable();
    scales.dedup();
    scales
}
