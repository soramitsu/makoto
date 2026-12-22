//! Difficult landscapes with the hidden optimum at a random input. Costs use
//! only IEEE + - * / sqrt and floor, so they repeat across hosts. The solver
//! receives bounds and costs, never the family, the instance or the center.
use super::Random;
use makoto_learn::minimize::minimize;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::Instant;

const CAP: usize = 1024;

struct Set {
    name: &'static str,
    families: &'static [&'static str],
    spaces: &'static [&'static str],
    axes: &'static [usize],
    instances: u64,
    seed: u64,
}

// The first set guided the design of the region search.
const TUNING: Set = Set {
    name: "tuning",
    families: &[
        "sphere", "valley", "ridge", "wells", "ripple", "rripple", "bend", "decoy", "steps",
        "cliff", "sparse", "pairs", "abs", "needle",
    ],
    spaces: &["u32", "odd", "pin"],
    axes: &[2, 4, 6, 8, 12, 24, 48, 96],
    instances: 3,
    seed: 7_000_000,
};

// Written before the first change to the solver. Its first run led to one
// repair for small boxes, so the fresh set below is the final check.
const UNSEEN: Set = Set {
    name: "unseen",
    families: &[
        "chebyshev",
        "ladder",
        "lunar",
        "groove",
        "checker",
        "product",
        "saddle",
        "lock",
        "ring",
        "hash",
    ],
    spaces: &["u8", "u16", "u32", "u64", "u128", "odd", "pin"],
    axes: &[2, 3, 5, 8, 10, 16, 32, 64, 128],
    instances: 3,
    seed: 90_000_000,
};

// Both families of formulas with new centers on signed integers of mixed
// width. Added after the unseen set had been run.
const SIGNED: [Set; 2] = [
    Set {
        name: "signed",
        spaces: &["signed"],
        axes: &[3, 7, 14, 28, 56],
        instances: 4,
        seed: 123_000_000,
        ..TUNING
    },
    Set {
        name: "signed",
        spaces: &["signed"],
        axes: &[3, 7, 14, 28, 56],
        instances: 4,
        seed: 123_000_000,
        ..UNSEEN
    },
];

// Written before that repair was chosen and run once after it. It shares no
// formula or seed with the other sets.
const FRESH: Set = Set {
    name: "fresh",
    families: &[
        "balance", "moguls", "shelf", "craters", "cusp", "fence", "weave", "braid",
    ],
    spaces: &["u8", "u32", "u128", "odd", "pin", "signed"],
    axes: &[2, 3, 4, 6, 9, 13, 20, 40, 100],
    instances: 3,
    seed: 311_000_000,
};

impl Random {
    fn unit(&mut self) -> f64 {
        (self.next() >> 11) as f64 / (1u64 << 53) as f64
    }

    fn below(&mut self, max: u128) -> u128 {
        let v = u128::from(self.next()) | u128::from(self.next()) << 64;
        if max == u128::MAX {
            v
        } else {
            v % (max + 1)
        }
    }

    fn direction(&mut self, d: usize) -> Vec<f64> {
        let v: Vec<_> = (0..d)
            .map(|_| self.unit() + self.unit() + self.unit() - 1.5)
            .collect();
        let norm = v.iter().map(|a| a * a).sum::<f64>().sqrt();
        v.into_iter().map(|a| a / norm).collect()
    }
}

// The count d excludes pinned axes.
fn bounds(space: &str, d: usize, rng: &mut Random) -> Vec<u128> {
    let cycle = |bits: &[u32]| (0..d).map(|j| mask(bits[j % bits.len()])).collect();
    match space {
        "u8" => cycle(&[8]),
        "u16" => cycle(&[16]),
        "u32" => cycle(&[32]),
        "u64" => cycle(&[64]),
        "u128" => cycle(&[128]),
        "signed" => cycle(&[8, 16, 32, 64, 128]),
        // Irregular maxima from 4 to 127 bits.
        "odd" => (0..d)
            .map(|_| {
                let top = 1u128 << (3 + rng.next() % 124);
                top + rng.below(top - 1)
            })
            .collect(),
        "pin" => (0..d)
            .flat_map(|j| {
                let max = [1000, mask(32), 1 << 53, mask(64)][j % 4];
                std::iter::once(max).chain((j % 3 == 0).then_some(0))
            })
            .collect(),
        _ => unreachable!("space {space}"),
    }
}

fn mask(bits: u32) -> u128 {
    u128::MAX >> (128 - bits)
}

// The signed value behind an ordered offset from its type minimum.
fn signed(offset: u128, max: u128) -> i128 {
    offset.wrapping_sub(max / 2 + 1) as i128
}

struct Problem {
    maxes: Vec<u128>,
    center: Vec<u128>,
    signed: bool,
    score: Box<dyn Fn(Vec<f64>) -> f64>,
}

impl Problem {
    fn new(set: &Set, family: &str, space: &str, d: usize, instance: u64) -> Self {
        let seed = set.seed + instance * if set.name == "tuning" { 1009 } else { 7919 } + d as u64;
        let mut rng = Random(if set.name == "tuning" {
            seed
        } else {
            seed ^ 0x5e_ed0f_f5e7
        });
        let maxes = bounds(space, d, &mut rng);
        let center = maxes.iter().map(|&m| rng.below(m)).collect();
        Self {
            maxes,
            center,
            signed: space == "signed",
            score: score(family, d, &mut rng),
        }
    }

    // Signed errors over the movable axes, as fractions of each span.
    fn errors(&self, x: &[u128]) -> Vec<f64> {
        x.iter()
            .zip(&self.center)
            .zip(&self.maxes)
            .filter(|(_, &max)| max != 0)
            .map(|((&x, &c), &max)| {
                let (distance, below) = if self.signed {
                    let (x, c) = (signed(x, max), signed(c, max));
                    (x.abs_diff(c), x < c)
                } else {
                    (x.abs_diff(c), x < c)
                };
                let e = distance as f64 / max as f64;
                if below {
                    -e
                } else {
                    e
                }
            })
            .collect()
    }

    fn cost(&self, x: &[u128]) -> u128 {
        ((self.score)(self.errors(x)) * (1u128 << 90) as f64) as u128
    }
}

// Smooth, zero at integers and one halfway between them.
fn wave(t: f64) -> f64 {
    let u = t - t.floor();
    let p = 4. * u * (1. - u);
    p * p
}

// Piecewise linear, zero at integers and one halfway between them.
fn tent(t: f64) -> f64 {
    let u = t - t.floor();
    2. * u.min(1. - u)
}

fn square(a: f64) -> f64 {
    a * a
}

fn norm2(z: &[f64]) -> f64 {
    z.iter().map(|a| a * a).sum()
}

// Reflect across the plane normal to v. Two reflections rotate every axis.
fn reflect(z: &mut [f64], v: &[f64]) {
    let dot: f64 = z.iter().zip(v).map(|(a, b)| a * b).sum();
    for (a, b) in z.iter_mut().zip(v) {
        *a -= 2. * dot * b;
    }
}

fn score(family: &str, d: usize, rng: &mut Random) -> Box<dyn Fn(Vec<f64>) -> f64> {
    let (u, w) = (rng.direction(d), rng.direction(d));
    let n = d as f64;
    match family {
        "sphere" => Box::new(|z| norm2(&z)),
        "abs" => Box::new(|z| {
            (0..)
                .zip(&z)
                .map(|(j, a)| a.abs() * f64::from(1 + j % 5))
                .sum()
        }),
        // A rotated quadratic with curvatures from 1 to 1000.
        "valley" => Box::new(move |mut z| {
            reflect(&mut z, &u);
            reflect(&mut z, &w);
            (0..)
                .zip(&z)
                .map(|(j, a)| {
                    let t = f64::from(j) / (n - 1.).max(1.);
                    a * a * (1. + 999. * (t * t * t))
                })
                .sum()
        }),
        // Neighboring axes must move together.
        "ridge" => Box::new(|z| {
            let bends: f64 = z.windows(2).map(|p| (p[0] - p[1]).abs()).sum();
            z.iter().map(|a| a.abs()).sum::<f64>() + 8. * bends
        }),
        // Four wells of different depth on every axis.
        "wells" => Box::new(|z| {
            z.iter()
                .map(|a| {
                    let p = a - a.floor();
                    (0..4)
                        .map(|i| {
                            let d = (p - f64::from(i) / 4.).abs();
                            d.min(1. - d) + f64::from(i) / 128.
                        })
                        .fold(1., f64::min)
                })
                .sum()
        }),
        // A bowl with ripples along each axis, or along rotated ones.
        "ripple" => Box::new(|z| z.iter().map(|a| a * a + 0.05 * wave(5. * a)).sum()),
        "rripple" => Box::new(move |mut z| {
            reflect(&mut z, &u);
            z.iter().map(|a| a * a + 0.05 * wave(5. * a)).sum()
        }),
        // Rosenbrock's curved valley.
        "bend" => Box::new(|z| {
            z.windows(2)
                .map(|p| {
                    let (a, b) = (1. + 2. * p[0], 1. + 2. * p[1]);
                    100. * (b - a * a) * (b - a * a) + (a - 1.) * (a - 1.)
                })
                .sum()
        }),
        // A broad basin away from the optimum and a narrower one around it.
        "decoy" => Box::new(move |z| {
            let near = norm2(&z) * 6. / n;
            let far: f64 = z
                .iter()
                .zip(&u)
                .map(|(a, v)| square(a - 0.6 * v.signum()))
                .sum();
            near.min(0.08 + far / n)
        }),
        // Flat terraces around a rotated bowl.
        "steps" => Box::new(move |mut z| {
            reflect(&mut z, &u);
            z.iter().map(|a| square((8. * a.abs()).floor())).sum()
        }),
        // One side of a random plane through the optimum pays a jump.
        "cliff" => Box::new(move |z| {
            let side: f64 = z.iter().zip(&u).map(|(a, b)| a * b).sum();
            let toll = if side < 0. { 0.25 * n } else { 0. };
            z.iter().map(|a| a.abs()).sum::<f64>() + toll
        }),
        // At most three axes matter, and they interact.
        "sparse" => Box::new(move |z| {
            let active = (0..d.min(3)).map(|q| z[(q * 7 + 1) % d]);
            active
                .clone()
                .map(|a| a * a + 0.03 * wave(4. * a))
                .sum::<f64>()
                + 4. * square(active.sum())
        }),
        // Interacting pairs at random positions.
        "pairs" => {
            let mut order: Vec<_> = (0..d).collect();
            for i in (1..d).rev() {
                order.swap(i, rng.next() as usize % (i + 1));
            }
            Box::new(move |z| {
                order
                    .chunks(2)
                    .map(|p| match *p {
                        [a, b] => {
                            let (a, b) = (z[a], z[b]);
                            (a + b).abs() * 6. + (a - b).abs() * 0.5 + 0.1 * wave(3. * (a - b))
                        }
                        [a, ..] => z[a].abs(),
                        [] => 0.,
                    })
                    .sum()
            })
        }
        // Control: one input is better than every other.
        "needle" => Box::new(|z| f64::from(z.iter().any(|&a| a != 0.))),
        // Only the worst axis counts, so most single-axis changes do nothing.
        "chebyshev" => Box::new(|z| z.iter().fold(0f64, |a, b| a.max(b.abs()))),
        // Wells whose spacing varies by axis.
        "ladder" => Box::new(|z| {
            (0..)
                .zip(&z)
                .map(|(j, a)| {
                    let k = 2. + f64::from(j % 4) + 0.37 * f64::from(j % 3);
                    0.6 * a.abs() + 0.25 * tent(k * a)
                })
                .sum()
        }),
        // Two rippled funnels. The wider one is wrong.
        "lunar" => Box::new(move |z| {
            let ripples: f64 = z.iter().map(|a| 0.04 * tent(6. * a)).sum();
            let near = norm2(&z) * 4.;
            let far: f64 = z
                .iter()
                .zip(&w)
                .map(|(a, v)| square(a - 0.5 * v.signum()))
                .sum();
            ripples + near.min(far * 0.8 + 0.06 * n)
        }),
        // A bent narrow groove in a reflected frame.
        "groove" => Box::new(move |mut z| {
            reflect(&mut z, &u);
            let h = z[0];
            z[1..]
                .iter()
                .map(|a| 5. * (a - 0.5 * h * h).abs())
                .sum::<f64>()
                + h.abs()
        }),
        // The parity of coarse cells adds a toll to a bowl.
        "checker" => Box::new(move |z| {
            let parity: i64 = z.iter().map(|a| (a * 6. + 0.5).floor() as i64).sum();
            let toll = if parity.rem_euclid(2) == 1 {
                0.03 * n
            } else {
                0.
            };
            norm2(&z) + toll
        }),
        // Far from the optimum a product of ridges is nearly flat.
        "product" => Box::new(move |z| {
            1. - z
                .iter()
                .map(|a| 1. / (1. + 6. * a * a / n.sqrt()))
                .product::<f64>()
        }),
        // A quartic with weak and coupled directions in a rotated frame.
        "saddle" => Box::new(move |mut z| {
            reflect(&mut z, &w);
            reflect(&mut z, &u);
            let sum: f64 = z.iter().sum();
            (0..)
                .zip(&z)
                .map(|(j, a)| {
                    let k = 1. + f64::from(j % 6) * 8.;
                    k * a * a + 30. * a * a * a * a
                })
                .sum::<f64>()
                + 10. * sum * sum
        }),
        // An axis counts only once all earlier ones are close.
        "lock" => Box::new(|z| {
            let open = z.iter().take_while(|a| a.abs() < 0.12).count();
            if open == z.len() {
                z.iter().map(|a| a.abs()).sum::<f64>() / z.len() as f64
            } else {
                (z.len() - open) as f64 + z[open].abs()
            }
        }),
        // A thin spherical shell through the optimum, tilted toward it.
        "ring" => Box::new(move |z| {
            let r: f64 = z.iter().zip(&u).map(|(a, b)| square(a - 0.4 * b)).sum();
            6. * (r.sqrt() - 0.4).abs() + norm2(&z).sqrt()
        }),
        // Control: every input has an unrelated random cost.
        "hash" => {
            let salt = rng.next();
            Box::new(move |z| {
                if z.iter().all(|&a| a == 0.) {
                    return 0.;
                }
                let mut state = Random(salt);
                let mut sum = 0;
                for a in &z {
                    state.0 ^= a.to_bits();
                    sum ^= state.next();
                }
                0.5 + (sum >> 12) as f64 / (1u64 << 52) as f64
            })
        }
        // A weighted sum has to vanish before the separate errors matter.
        "balance" => Box::new(move |z| {
            let sum: f64 = z.iter().zip(&u).map(|(a, b)| a * b).sum();
            12. * sum.abs() + z.iter().map(|a| a.abs()).sum::<f64>() / n
        }),
        // Shallow bumps formed by a product over every axis.
        "moguls" => Box::new(|z| {
            let bumps: f64 = z.iter().map(|a| 1. - 0.7 * wave(4. * a)).product();
            2. * norm2(&z) + 0.4 * (1. - bumps)
        }),
        // Terraces set by the two worst axes, with a slight slope.
        "shelf" => Box::new(|z| {
            let (mut top, mut next) = (0f64, 0f64);
            for a in z.iter().map(|a| a.abs()) {
                if a > top {
                    (top, next) = (a, top);
                } else {
                    next = next.max(a);
                }
            }
            (7. * top).floor() + 0.5 * (7. * next).floor() + 0.1 * (top + next)
        }),
        // Seven bowls of random position, width and depth. One reaches zero.
        "craters" => {
            let others: Vec<_> = (0..6)
                .map(|_| {
                    let at: Vec<_> = (0..d).map(|_| 1.6 * rng.unit() - 0.8).collect();
                    (at, 0.5 + 3. * rng.unit(), 0.02 + 0.1 * rng.unit())
                })
                .collect();
            Box::new(move |z| {
                others
                    .iter()
                    .map(|(at, steep, floor)| {
                        let r: f64 = z.iter().zip(at).map(|(a, b)| square(a - b)).sum();
                        steep * r / n + floor
                    })
                    .fold(2. * norm2(&z) / n, f64::min)
            })
        }
        // Steep near the optimum and flat far from it, in a rotated frame.
        "cusp" => Box::new(move |mut z| {
            reflect(&mut z, &w);
            z.iter().map(|a| a.abs().sqrt()).sum()
        }),
        // Neighbors that are too far apart on one side break a rule.
        "fence" => Box::new(|z| {
            let broken = z.windows(2).filter(|p| p[0] - p[1] > 0.15).count();
            z.iter().map(|a| a.abs()).sum::<f64>() + 0.5 * broken as f64
        }),
        // Each axis has its target set by the product of two others.
        "weave" => Box::new(move |z| {
            (0..d)
                .map(|j| square(z[j] + 2. * z[(j + 1) % d] * z[(j + 2) % d]))
                .sum::<f64>()
                + 0.02 * norm2(&z)
        }),
        // Periodic valleys along the sums of neighboring axes.
        "braid" => Box::new(|z| {
            let sums: f64 = z.windows(2).map(|p| tent(3. * (p[0] + p[1]))).sum();
            0.3 * sums + z.iter().map(|a| a.abs()).sum::<f64>()
        }),
        _ => unreachable!("family {family}"),
    }
}

// The first call at each target and every improvement of the best cost.
fn summary(costs: &[u128]) -> String {
    let initial = costs[0];
    let first = |divisor| {
        costs
            .iter()
            .position(|&v| v <= initial / divisor)
            .map_or(String::new(), |i| (i + 1).to_string())
    };
    let mut best = u128::MAX;
    let mut curve = Vec::new();
    for (i, &v) in costs.iter().enumerate() {
        if v < best {
            best = v;
            curve.push(format!("{}:{:.3e}", i + 1, v as f64 / initial as f64));
        }
    }
    let [half, tenth, hundredth] = [2, 10, 100].map(first);
    format!(
        "{},{initial},{best},{half},{tenth},{hundredth},{}",
        costs.len(),
        curve.join(" ")
    )
}

fn trials(set: &Set, family: &str, space: &str, d: usize, instance: u64) -> String {
    let problem = Problem::new(set, family, space, d, instance);
    let run = minimize(&problem.maxes, CAP, None, |x| Ok(problem.cost(x))).unwrap();
    let adaptive: Vec<_> = run.model.observations().iter().map(|p| p.value).collect();
    if adaptive[0] == 0 {
        return String::new();
    }
    // Same charged midpoint, then uniform sampling with replacement.
    let mut rng = Random(!(set.seed + instance) ^ (d as u64) << 32);
    let mut x = run.model.observations()[0].input.clone();
    let random: Vec<_> = (0..CAP)
        .map(|_| {
            let cost = problem.cost(&x);
            x = problem.maxes.iter().map(|&m| rng.below(m)).collect();
            cost
        })
        .collect();
    [("Makoto", adaptive), ("Random", random)]
        .map(|(solver, costs)| {
            format!(
                "{},{family},{space},{d},{},{solver},{}\n",
                set.name,
                instance + 1,
                summary(&costs)
            )
        })
        .concat()
}

type Case<'a> = (&'a Set, &'static str, &'static str, usize, u64);

fn cases<'a>(sets: impl IntoIterator<Item = &'a Set>) -> Vec<Case<'a>> {
    let mut cases = Vec::new();
    for set in sets {
        for family in set.families {
            for &d in set.axes {
                for space in set.spaces {
                    cases.extend((0..set.instances).map(|i| (set, *family, *space, d, i)));
                }
            }
        }
    }
    cases
}

// Wall time from the call to its return at a tenth of the first cost, or at
// the cap. Alternate runs of two builds to compare solver versions.
pub(super) fn times() {
    println!("set,family,space,axes,instance,calls,ns");
    for (set, family, space, d, instance) in cases([&UNSEEN, &SIGNED[0], &SIGNED[1], &FRESH]) {
        let problem = Problem::new(set, family, space, d, instance);
        let middle: Vec<_> = problem.maxes.iter().map(|m| m.div_ceil(2)).collect();
        let target = problem.cost(&middle) / 10;
        let start = Instant::now();
        let run = minimize(&problem.maxes, CAP, Some(target), |x| Ok(problem.cost(x))).unwrap();
        let elapsed = start.elapsed().as_nanos();
        println!(
            "{},{family},{space},{d},{},{},{elapsed}",
            set.name,
            instance + 1,
            run.evaluations
        );
    }
}

pub(super) fn run() {
    let cases = cases([&TUNING, &UNSEEN, &SIGNED[0], &SIGNED[1], &FRESH]);
    let next = AtomicUsize::new(0);
    let rows = Mutex::new(vec![String::new(); cases.len()]);
    let workers = std::thread::available_parallelism().map_or(1, |n| n.get().min(8));
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                let Some(&(set, family, space, d, instance)) = cases.get(i) else {
                    break;
                };
                let text = trials(set, family, space, d, instance);
                rows.lock().unwrap()[i] = text;
            });
        }
    });
    println!("set,family,space,axes,instance,solver,calls,initial,best,n50,n90,n99,curve");
    print!("{}", rows.into_inner().unwrap().concat());
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn signed_offsets_cover_each_type_in_order() {
        for (max, low, high) in [
            (mask(8), i8::MIN as i128, i8::MAX as i128),
            (mask(64), i64::MIN as i128, i64::MAX as i128),
            (mask(128), i128::MIN, i128::MAX),
        ] {
            assert_eq!((signed(0, max), signed(max, max)), (low, high));
            assert_eq!(signed(max / 2 + 1, max), 0);
        }
    }

    #[test]
    fn a_signed_problem_measures_the_same_costs_as_its_offsets() {
        let mut problem = Problem::new(&SIGNED[0], "ripple", "signed", 7, 0);
        let run = |p: &Problem| minimize(&p.maxes, 200, None, |x| Ok(p.cost(x))).unwrap();
        let direct = run(&problem);
        problem.signed = false;
        assert_eq!(direct, run(&problem));
    }

    #[test]
    fn every_problem_has_a_hidden_zero_and_a_costly_start() {
        for set in [&TUNING, &UNSEEN, &SIGNED[0], &SIGNED[1], &FRESH] {
            for family in set.families {
                for space in set.spaces {
                    let p = Problem::new(set, family, space, 5, 1);
                    let middle: Vec<_> = p.maxes.iter().map(|m| m.div_ceil(2)).collect();
                    let first = p.cost(&middle);
                    // The shell's radius can round by one part in 2^52.
                    assert!(p.cost(&p.center) <= first >> 40, "{family} {space}");
                    assert!(first > 0, "{family} {space}");
                }
            }
        }
    }

    #[test]
    fn a_summary_counts_the_first_inclusive_hit() {
        assert_eq!(
            summary(&[100, 120, 50, 60, 1]),
            "5,100,1,3,5,5,1:1.000e0 3:5.000e-1 5:1.000e-2"
        );
    }
}
