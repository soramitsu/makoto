//! Run with `cargo run --release --locked -p makoto-learn --example minimize`.
//! Both policies see the same hidden shifts. Times include search and the
//! cheap Rust objective, excluding compilation and the checks after each run.
//! Append `-- --ranges` for deterministic first-hit trials across widths,
//! or `-- --landscapes` for difficult objectives in up to 128 dimensions.
use makoto_learn::minimize::minimize;
use std::hint::black_box;
use std::time::{Duration, Instant};

#[path = "minimize/landscapes.rs"]
mod landscapes;
#[path = "minimize/ranges.rs"]
mod ranges;

const CASES: usize = 64;
const BUDGET: usize = 64;
const U32_MAX: u128 = u32::MAX as u128;

// SplitMix64. All domains here have power-of-two widths, so masking is exact.
struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }

    fn point<const N: usize>(&mut self, bounds: [u128; N]) -> [u128; N] {
        bounds.map(|max| {
            let mut x = u128::from(self.next());
            if max > u64::MAX as u128 {
                x |= u128::from(self.next()) << 64;
            }
            x & max
        })
    }
}

#[derive(Default)]
struct Stats {
    hits: [usize; 4],
    calls: usize,
    times: Vec<Duration>,
}

impl Stats {
    fn record(&mut self, calls: usize, hit: bool, time: Duration) {
        assert!((1..=BUDGET).contains(&calls));
        // A miss consumes the entire allowance in the mean.
        assert!(hit || calls == BUDGET);
        for (count, cap) in self.hits.iter_mut().zip([8, 16, 32, BUDGET]) {
            *count += usize::from(hit && calls <= cap);
        }
        self.calls += calls;
        self.times.push(time);
    }

    fn report(mut self, family: &str, policy: &str, threshold: u128) {
        self.times.sort_unstable();
        let median = (self.times[CASES / 2 - 1] + self.times[CASES / 2]) / 2;
        let [h8, h16, h32, h64] = self.hits;
        println!(
            "{family},{policy},{threshold},{CASES},{h8},{h16},{h32},{h64},{:.2},{}",
            self.calls as f64 / CASES as f64,
            median.as_nanos()
        );
    }
}

fn compare<const N: usize>(
    family: &str,
    bounds: [u128; N],
    threshold: u128,
    score: impl Fn(&[u128], &[u128; N]) -> u128,
) {
    let mut shifts = Random(42);
    let mut adaptive = Stats::default();
    let mut random = Stats::default();
    for case in 0..=CASES {
        // Warm up both policies on case zero. Independent streams keep the
        // remaining instances unchanged when either policy stops early.
        let center = shifts.point(bounds);
        let mut rng = Random(0x6d616b6f746f ^ case as u64);
        let evaluate = |x: &[u128]| score(black_box(x), &center);

        let mut calls = 0;
        let mut best = u128::MAX;
        let start = Instant::now();
        let run = minimize(&bounds, BUDGET, Some(threshold), |x| {
            let value = evaluate(x);
            calls += 1;
            best = best.min(value);
            Ok(value)
        })
        .unwrap();
        let elapsed = start.elapsed();
        assert_eq!(run.evaluations, calls);
        assert_eq!(run.value, best);
        assert_eq!(run.value, evaluate(&run.input));
        if case > 0 {
            adaptive.record(calls, best <= threshold, elapsed);
        }

        let mut calls = 0;
        let mut best = u128::MAX;
        let start = Instant::now();
        while calls < BUDGET && best > threshold {
            best = best.min(evaluate(&rng.point(bounds)));
            calls += 1;
        }
        let elapsed = start.elapsed();
        if case > 0 {
            random.record(calls, best <= threshold, elapsed);
        }
    }
    adaptive.report(family, "adaptive", threshold);
    random.report(family, "random", threshold);
}

// Four equally spaced wells on a power-of-two ring. Mask the negative
// distance to wrap without ever representing the circumference 2^128.
fn wells(x: u128, center: u128, max: u128) -> u128 {
    let phase = x.wrapping_sub(center) & max;
    let quarter = max / 4 + 1;
    (0..4)
        .map(|i| {
            let d = phase.abs_diff(i * quarter);
            d.min(d.wrapping_neg() & max) + i * (quarter / 32)
        })
        .min()
        .unwrap()
}

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    match args.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        [] => {}
        ["--ranges"] => return ranges::run(),
        ["--landscapes"] => return landscapes::run(),
        ["--landscapes", "--times"] => return landscapes::times(),
        _ => {
            eprintln!("usage: minimize [--ranges | --landscapes [--times]]");
            std::process::exit(2);
        }
    }
    println!("family,policy,at_most,cases,hits_8,hits_16,hits_32,hits_64,mean_calls,median_ns");
    compare("distance128", [u128::MAX], 1 << 108, |x, c| {
        x[0].abs_diff(c[0])
    });
    compare("l1_3d", [U32_MAX; 3], 1 << 27, |x, c| {
        x.iter().zip(c).map(|(a, b)| a.abs_diff(*b)).sum()
    });
    // A rotated ellipse with radii 2^27 and 2^26. The wider radius matches
    // the L1 tolerance above. Each signed difference fits in 33 bits.
    compare("rotated_2d", [U32_MAX; 2], 1 << 55, |x, c| {
        let dx = x[0] as i128 - c[0] as i128;
        let dy = x[1] as i128 - c[1] as i128;
        (dx + dy).unsigned_abs().pow(2) + 4 * (dx - dy).unsigned_abs().pow(2)
    });
    // Only the deepest well reaches this threshold.
    compare("wells", [U32_MAX], 1 << 23, |x, c| {
        wells(x[0], c[0], U32_MAX)
    });
    compare("needle", [U32_MAX], 0, |x, c| u128::from(x[0] != c[0]));
}
