//! Seeded objectives with known minima. Every coordinate, weight and offset
//! comes from the instance's own random stream. The searches see only bounds
//! and measured values.
use num_bigint::BigInt;
use num_traits::{Signed, Zero};

pub type Bound = (Option<BigInt>, Option<BigInt>);
type Objective = Box<dyn Fn(&[BigInt]) -> BigInt>;

pub const FAMILIES: [&str; 16] = [
    "quadratic",
    "distance",
    "asymmetric",
    "kinks",
    "waves",
    "rotated",
    "crossed",
    "valley",
    "parabola",
    "steps",
    "penalty",
    "quartic",
    "unbounded",
    "needle",
    "rounded",
    "ripples",
];

pub struct Instance {
    pub bounds: Vec<Bound>,
    /// The exact minimum. Absent when the objective decreases without limit.
    pub optimum: Option<BigInt>,
    pub objective: Objective,
}

// SplitMix64, as in the machine-integer benchmark.
pub struct Random(pub u64);

impl Random {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }

    pub fn within(&mut self, low: i64, high: i64) -> i64 {
        low + (self.next() % (high - low + 1) as u64) as i64
    }

    pub fn weight(&mut self, high: i64) -> BigInt {
        self.within(1, high).into()
    }

    /// Uniform on [0, 2^bits).
    pub fn below(&mut self, bits: usize) -> BigInt {
        let mut x = BigInt::zero();
        for _ in 0..bits.div_ceil(64) {
            x = (x << 64) + self.next();
        }
        x >> (bits.div_ceil(64) * 64 - bits)
    }

    /// Exactly `bits` significant bits.
    pub fn exactly(&mut self, bits: usize) -> BigInt {
        self.below(bits - 1) + (BigInt::from(1u8) << (bits - 1))
    }

    pub fn sign(&mut self, x: BigInt) -> BigInt {
        if self.next() & 1 == 0 {
            -x
        } else {
            x
        }
    }

    pub fn uniform(&mut self, low: &BigInt, high: &BigInt) -> BigInt {
        let span = high - low + 1u8;
        // The extra 64 bits make the modulo bias negligible.
        low + self.below(span.bits() as usize + 64) % span
    }
}

/// Mix the identity of an instance into its seed so that adding a family,
/// width or dimension leaves all the other instances unchanged.
pub fn seed(set: u64, family: &str, bits: usize, dimensions: usize, case: usize) -> u64 {
    let mut state = Random(set);
    for part in family
        .bytes()
        .map(u64::from)
        .chain([bits as u64, dimensions as u64, case as u64])
    {
        state.0 ^= part.wrapping_mul(0x100000001b3);
        state.0 = state.next();
    }
    state.next()
}

// Rotate through open, one-sided and bounded domains. The minimizer lies
// inside, a random distance of up to `bits` bits from each finite endpoint.
fn domain(rng: &mut Random, center: &[BigInt], bits: &[usize], case: usize) -> Vec<Bound> {
    center
        .iter()
        .zip(bits)
        .map(|(c, &bits)| {
            let (lo, hi) = (c - rng.below(bits), c + rng.below(bits));
            match (case % 3, rng.next() & 1) {
                (0, _) => (None, None),
                (1, 0) => (Some(lo), None),
                (1, _) => (None, Some(hi)),
                _ => (Some(lo), Some(hi)),
            }
        })
        .collect()
}

fn square(x: &BigInt) -> BigInt {
    x * x
}

// The period is a power of two, and BigInt uses two's complement here.
fn remainder(x: &BigInt, period: &BigInt) -> BigInt {
    x & &(period - 1u8)
}

fn clamp(x: BigInt, (lo, hi): &Bound) -> BigInt {
    let x = lo.iter().fold(x, |x, l| x.max(l.clone()));
    hi.iter().fold(x, |x, h| x.min(h.clone()))
}

// Rows of small integers with a nonzero determinant.
fn rotation(rng: &mut Random, d: usize) -> Vec<Vec<i64>> {
    loop {
        let rows: Vec<Vec<i64>> = (0..d)
            .map(|_| (0..d).map(|_| rng.within(-3, 3)).collect())
            .collect();
        let mut m: Vec<Vec<f64>> = rows
            .iter()
            .map(|r| r.iter().map(|&x| x as f64).collect())
            .collect();
        let mut smallest = f64::INFINITY;
        for k in 0..d {
            let pivot = (k..d)
                .max_by(|&a, &b| m[a][k].abs().total_cmp(&m[b][k].abs()))
                .unwrap();
            m.swap(k, pivot);
            smallest = smallest.min(m[k][k].abs());
            if m[k][k] == 0. {
                break;
            }
            for i in k + 1..d {
                let f = m[i][k] / m[k][k];
                for j in k..d {
                    m[i][j] -= f * m[k][j];
                }
            }
        }
        if smallest > 1e-6 {
            return rows;
        }
    }
}

pub fn instance(set: u64, family: &str, bits: usize, d: usize, case: usize) -> Instance {
    let mut rng = Random(seed(set, family, bits, d, case));
    let rng = &mut rng;
    // The floor is unrelated to the distance from the start.
    let width = [0, bits / 2, bits, 2 * bits][rng.within(0, 3) as usize];
    let magnitude = rng.below(width.max(1));
    let floor = if width == 0 {
        BigInt::zero()
    } else {
        rng.sign(magnitude)
    };
    let mut center: Vec<BigInt> = (0..d)
        .map(|_| {
            let x = rng.exactly(bits);
            rng.sign(x)
        })
        .collect();
    let mut widths = vec![bits; d];
    let weights: Vec<BigInt> = (0..d).map(|_| rng.weight(100)).collect();
    let one = BigInt::from(1u8);
    let mut optimum = Some(floor.clone());

    // A separable objective in the displacement from its center.
    let separable = |center: &[BigInt], term: Box<dyn Fn(usize, BigInt) -> BigInt>| {
        let (center, floor) = (center.to_vec(), floor.clone());
        Box::new(move |x: &[BigInt]| {
            let mut sum = floor.clone();
            for (j, (x, c)) in x.iter().zip(&center).enumerate() {
                sum += term(j, x - c);
            }
            sum
        }) as Objective
    };

    let objective: Objective = match family {
        "quadratic" => separable(&center, Box::new(move |j, v| square(&v) * &weights[j])),
        "distance" => separable(&center, Box::new(move |j, v| v.abs() * &weights[j])),
        "quartic" => separable(
            &center,
            Box::new(move |j, v| square(&square(&v)) * &weights[j]),
        ),
        "asymmetric" => {
            let sides: Vec<_> = (0..d)
                .map(|_| (rng.weight(1000), rng.weight(1000)))
                .collect();
            separable(
                &center,
                Box::new(move |j, v| {
                    let (l, r) = &sides[j];
                    if v.is_negative() {
                        -v * l
                    } else {
                        v * r
                    }
                }),
            )
        }
        "steps" => {
            // Even cases have very narrow steps, odd ones about 16 to a side.
            let step = &one << if case % 2 == 0 { bits / 2 } else { bits - 4 };
            separable(&center, Box::new(move |j, v| v.abs() / &step * &weights[j]))
        }
        "penalty" => {
            // A cliff near the minimum, plus forbidden bands at regular intervals.
            let cliff = -(&one << (bits - 3));
            let period = &one << (bits - 5);
            let scale = &one << bits;
            separable(
                &center,
                Box::new(move |j, v| {
                    let phase = remainder(&(&v + (&period >> 1)), &period);
                    let mut cost = v.abs();
                    if v < cliff {
                        cost += &scale;
                    }
                    if phase < &period >> 2 {
                        cost += &scale >> 2;
                    }
                    cost * &weights[j]
                }),
            )
        }
        "needle" => {
            let radius = if bits > 10 {
                &one << (bits - 10)
            } else {
                BigInt::zero()
            };
            let (center, plateau) = (center.clone(), &one << bits);
            let floor = floor.clone();
            Box::new(move |x| {
                let far = x.iter().zip(&center).map(|(x, c)| (x - c).abs()).max();
                let far = far.unwrap();
                &floor + if far <= radius { &far } else { &plateau }
            })
        }
        "kinks" => {
            let axes: Vec<Vec<(BigInt, BigInt)>> = (0..d)
                .map(|_| {
                    (0..5)
                        .map(|_| {
                            let x = rng.exactly(bits);
                            (rng.sign(x), rng.weight(100))
                        })
                        .collect()
                })
                .collect();
            let cost = |axis: &[(BigInt, BigInt)], x: &BigInt| -> BigInt {
                axis.iter().map(|(c, w)| (x - c).abs() * w).sum()
            };
            let mut best = floor.clone();
            for (c, axis) in center.iter_mut().zip(&axes) {
                let low = axis.iter().map(|(x, _)| (cost(axis, x), x)).min().unwrap();
                best += low.0;
                c.clone_from(low.1);
            }
            optimum = Some(best);
            let floor = floor.clone();
            Box::new(move |x| {
                let terms = x.iter().zip(&axes).map(|(x, axis)| cost(axis, x));
                &floor + terms.sum::<BigInt>()
            })
        }
        "rotated" | "rounded" | "ripples" => {
            let rows = rotation(rng, d);
            // Curvatures from 1 to 8192, before the effect of the skewed rows.
            let scales: Vec<BigInt> = (0..d).map(|k| &one << (13 * k / (d - 1).max(1))).collect();
            let (center, floor) = (center.clone(), floor.clone());
            // Integer division hides changes smaller than the divisor. A ripple adds
            // a remainder that differs between neighbors and is zero at the center.
            let divisor = match family {
                "rounded" => rng.within(4, bits as i64 + 8) as usize,
                _ => 1,
            };
            let divisor = rng.exactly(divisor);
            let period = &one
                << match family {
                    "ripples" => rng.within(2, bits as i64),
                    _ => 0,
                };
            let tilt = rng.below(bits) * 2u8 + 1u8;
            Box::new(move |x| {
                let v: Vec<BigInt> = x.iter().zip(&center).map(|(x, c)| x - c).collect();
                let mut sum = BigInt::zero();
                for (row, scale) in rows.iter().zip(&scales) {
                    let dot: BigInt = row.iter().zip(&v).map(|(r, v)| v * r).sum();
                    sum += square(&dot) * scale;
                }
                let ripple = remainder(&(v.iter().sum::<BigInt>() * &tilt), &period);
                &floor + sum / &divisor + ripple
            })
        }
        "crossed" => {
            let other: Vec<BigInt> = (0..d).map(|_| rng.weight(100)).collect();
            let (center, floor) = (center.clone(), floor.clone());
            Box::new(move |x| {
                let v: Vec<BigInt> = x.iter().zip(&center).map(|(x, c)| x - c).collect();
                let mut sum = floor.clone();
                for j in 0..d - 1 {
                    sum += (&v[j] + &v[j + 1]).abs() * &weights[j];
                    sum += (&v[j] - &v[j + 1]).abs() * &other[j];
                }
                sum
            })
        }
        "valley" => {
            // Rosenbrock's function in units of 2^bits, multiplied by 2^(4 bits).
            let (center, floor) = (center.clone(), floor.clone());
            Box::new(move |x| {
                let v: Vec<BigInt> = x.iter().zip(&center).map(|(x, c)| x - c).collect();
                let mut sum = floor.clone();
                for j in 0..d - 1 {
                    let bend = (&v[j + 1] << bits) - square(&v[j]);
                    sum += square(&bend) * 100u8 + (square(&v[j]) << (2 * bits));
                }
                sum
            })
        }
        "parabola" => {
            // Unscaled Rosenbrock pairs. The second coordinate has twice the bits.
            for j in (1..d).step_by(2) {
                center[j] = square(&center[j - 1]);
                widths[j] = 2 * bits;
            }
            let (center, floor) = (center.clone(), floor.clone());
            Box::new(move |x| {
                let mut sum = floor.clone();
                for j in (0..d).step_by(2) {
                    sum += square(&(&x[j] - &center[j]));
                    if j + 1 < d {
                        sum += square(&(&x[j + 1] - square(&x[j]))) * 100u8;
                    }
                }
                sum
            })
        }
        "waves" => {
            // A bowl plus a triangle wave with about eight separate wells per axis.
            let period = &one << (bits / 2);
            let half: BigInt = &period >> 1;
            let phases: Vec<BigInt> = (0..d).map(|_| rng.below(bits / 2)).collect();
            let term = |j: usize, v: &BigInt| {
                let phase = remainder(&(v + &phases[j]), &period);
                let height = (&period - &phase).min(phase);
                (square(v) + height * &period * 8u8) * &weights[j]
            };
            let bounds = domain(rng, &center, &widths, case);
            let mut best = floor.clone();
            for (j, (c, b)) in center.iter().zip(&bounds).enumerate() {
                // The slopes balance only within four periods of the center. On
                // each linear piece of the wave, the minimum is at an endpoint
                // or at the vertex of the bowl plus that slope.
                let turns = (-10..=12).map(|k| &half * k - &phases[j]);
                let vertices = [&period * -4, &period * 4];
                let low = turns
                    .chain(vertices)
                    .map(|v| term(j, &(clamp(c + v, b) - c)))
                    .min();
                best += low.unwrap();
            }
            let floor = floor.clone();
            return Instance {
                bounds,
                optimum: Some(best),
                objective: Box::new(move |x| {
                    let mut sum = floor.clone();
                    for (j, (x, c)) in x.iter().zip(&center).enumerate() {
                        let v = x - c;
                        let phase = remainder(&(&v + &phases[j]), &period);
                        let height = (&period - &phase).min(phase);
                        sum += (square(&v) + height * &period * 8u8) * &weights[j];
                    }
                    sum
                }),
            };
        }
        "unbounded" => {
            let slopes: Vec<BigInt> = weights.into_iter().map(|w| rng.sign(w)).collect();
            let bounds = slopes
                .iter()
                .zip(&center)
                .map(|(s, c)| match (case % 2, s.is_negative()) {
                    (0, _) => (None, None),
                    (_, true) => (Some(c.clone()), None),
                    (_, false) => (None, Some(c.clone())),
                })
                .collect();
            return Instance {
                bounds,
                optimum: None,
                objective: Box::new(move |x| {
                    &floor + x.iter().zip(&slopes).map(|(x, s)| x * s).sum::<BigInt>()
                }),
            };
        }
        _ => unreachable!("unknown family"),
    };
    Instance {
        bounds: domain(rng, &center, &widths, case),
        optimum,
        objective,
    }
}
