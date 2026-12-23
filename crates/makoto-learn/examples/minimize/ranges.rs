//! First hits at fixed fractions of the midpoint cost. All optima are zero.
use super::{wells, Random, CASES};
use makoto_learn::minimize::{minimize, Stop};
use std::collections::HashSet;

const CAP: usize = 256;
const TARGETS: [(u32, u128); 3] = [(50, 2), (90, 10), (99, 100)];

fn mask(bits: u32) -> u128 {
    u128::MAX >> (128 - bits)
}

// Project the same two words per movable axis at every resolution. A pinned
// coordinate consumes no randomness. Every nonzero maximum is a low-bit mask.
fn draw(rng: &mut Random, bounds: &[u128]) -> Vec<u128> {
    bounds
        .iter()
        .map(|&max| {
            if max == 0 {
                0
            } else {
                rng.point([u128::MAX])[0] >> max.leading_zeros()
            }
        })
        .collect()
}

fn study(family: &str, bits: &str, bounds: &[u128], score: impl Fn(&[u128], &[u128]) -> u128) {
    let midpoint: Vec<_> = bounds.iter().map(|m| m.div_ceil(2)).collect();
    let mut shifts = Random(42);
    for instance in 1..=CASES {
        let center = draw(&mut shifts, bounds);
        let cost = |x: &[u128]| {
            assert_eq!(x.len(), bounds.len());
            assert!(x.iter().zip(bounds).all(|(v, max)| v <= max));
            score(x, &center)
        };
        assert_eq!(cost(&center), 0);
        let initial = cost(&midpoint);
        assert!(
            initial > 0,
            "zero midpoint gap at {family}/{bits}/{instance}"
        );

        // Independent control outside the charged runs. The ceiling may
        // change when the search returns, never which points it measures.
        let full = minimize(bounds, CAP, None, |x| Ok(cost(x))).unwrap();
        let trace = full.model.observations();
        assert_eq!(trace[0].input, midpoint);
        let mut seen = HashSet::with_capacity(trace.len());
        assert!(trace.iter().all(|o| seen.insert(&o.input)));
        for (target, divisor) in TARGETS {
            let ceiling = initial / divisor;
            let mut calls = 0;
            let run = minimize(bounds, CAP, Some(ceiling), |x| {
                calls += 1;
                Ok(cost(x))
            })
            .unwrap();
            let hit = trace.iter().position(|o| o.value <= ceiling);
            assert_eq!(calls, hit.map_or(CAP, |i| i + 1));
            assert_eq!(run.evaluations, calls);
            assert_eq!(
                run.stop,
                if hit.is_some() {
                    Stop::Target
                } else {
                    Stop::Budget
                }
            );
            assert_eq!(run.model.observations(), &trace[..calls]);
            let best = trace[..calls].iter().min_by_key(|o| o.value).unwrap();
            assert_eq!(run.input, best.input);
            assert_eq!(run.value, best.value);

            // Same charged midpoint, then uniform sampling with replacement.
            // Reset for each ceiling so an early hit never shifts later trials.
            let mut rng = Random(0x6d616b6f746f ^ instance as u64);
            let mut random_best = initial;
            let mut random_calls = 1;
            while random_calls < CAP && random_best > ceiling {
                random_best = random_best.min(cost(&draw(&mut rng, bounds)));
                random_calls += 1;
            }
            for (solver, calls, best) in [
                ("Makoto", calls, run.value),
                ("Random", random_calls, random_best),
            ] {
                let first = if best <= ceiling {
                    calls.to_string()
                } else {
                    String::new()
                };
                println!("{family},{bits},{instance},{solver},{target},{initial},{ceiling},{CAP},{calls},{first},{best}");
            }
        }
    }
}

// Round an exact integer distance down to units of 2^-120 of the axis width.
// This leaves room to sum eight distances and seven weighted contrasts.
fn units(distance: u128, max: u128) -> u128 {
    (distance << max.leading_zeros()) >> 8
}

fn blocks(bits: &str, bounds: &[u128]) {
    // The mixed box also has a pinned ninth axis, checked by the callback.
    let axes = &bounds[..8];
    study("ridge8", bits, bounds, |x, c| {
        let errors: [i128; 8] = std::array::from_fn(|j| {
            let d = units(x[j].abs_diff(c[j]), axes[j]) as i128;
            if x[j] < c[j] {
                -d
            } else {
                d
            }
        });
        let distance: u128 = errors.iter().map(|e| e.unsigned_abs()).sum();
        let bends: u128 = errors.windows(2).map(|p| p[0].abs_diff(p[1])).sum();
        distance + 8 * bends
    });
    study("terraces8", bits, bounds, |x, c| {
        (0..8)
            .map(|j| units(x[j].abs_diff(c[j]), axes[j]) >> 116)
            .sum()
    });
    study("wells8", bits, bounds, |x, c| {
        (0..8)
            .map(|j| units(wells(x[j], c[j], axes[j]), axes[j]))
            .sum()
    });
}

pub(super) fn run() {
    println!("family,bits,instance,solver,target_pct,initial,at_most,budget,calls,first_hit,best");
    for bits in [8, 16, 32, 48, 64, 128] {
        let max = mask(bits);
        let label = bits.to_string();
        study("distance", &label, &[max], |x, c| x[0].abs_diff(c[0]));
        study("wells", &label, &[max], |x, c| wells(x[0], c[0], max));
        study("needle", &label, &[max], |x, c| u128::from(x[0] != c[0]));
        blocks(&label, &[max; 8]);
    }
    let mut mixed = [8, 16, 32, 48, 64, 65, 96, 128].map(mask).to_vec();
    mixed.push(0);
    blocks("mixed", &mixed);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn widths_share_draws_even_after_a_pinned_axis() {
        let mut full = Random(42);
        let mut mixed = Random(42);
        for _ in 0..CASES {
            let x = draw(&mut full, &[u128::MAX; 3]);
            assert_eq!(
                draw(&mut mixed, &[mask(8), 0, mask(64), mask(128)]),
                [x[0] >> 120, 0, x[1] >> 64, x[2]]
            );
        }
    }

    #[test]
    fn full_width_wrap_and_scaling_preserve_integer_distances() {
        let m = u128::MAX;
        assert_eq!(wells(m, m, m), 0);
        assert_eq!(wells(m, 0, m), 1);
        assert_eq!(wells(0, m, m), 1);
        assert_eq!(wells(1 << 126, 0, m), 1 << 121);
        assert_eq!(units(m, m), (1 << 120) - 1);
        assert_eq!(units(1 << 127, m), units(128, mask(8)));
    }
}
