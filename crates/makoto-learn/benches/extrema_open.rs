//! Matched read budgets on fixed scientific recordings. Only the policy
//! and the projection of each requested record are inside the timer.
use makoto_learn::extrema::{
    series::{Goal, Plan, Strategy, Value},
    Claim, Direction,
};
use std::{hint::black_box, time::Instant};

#[path = "../examples/extrema/open_data.rs"]
mod open_data;

const TRIALS: usize = if cfg!(debug_assertions) { 3 } else { 101 };

fn compare<R, V: Value + Into<f64>>(
    name: &str,
    unit: &str,
    rows: &[R],
    project: impl Fn(&R) -> V + Copy,
) {
    // Independent oracle. All fixture scores (i16, u16, f64) convert exactly
    // to f64. Search sees the original records and the native score type.
    let mut sorted: Vec<f64> = rows.iter().map(|row| project(row).into()).collect();
    sorted.sort_unstable_by(f64::total_cmp);
    let len = rows.len();
    let span = sorted[len - 1] - sorted[0];
    let tail = len.div_ceil(100);

    for direction in [Direction::Min, Direction::Max] {
        let (truth, cutoff) = match direction {
            Direction::Min => (sorted[0], sorted[tail - 1]),
            Direction::Max => (sorted[len - 1], sorted[len - tail]),
        };
        let run = |method: &str, budget, strategy, goal| {
            let trials = if strategy == Strategy::Sequential {
                1
            } else {
                TRIALS
            };
            let mut plan = Plan::new(direction, budget, goal);
            plan.strategy = strategy;
            let mut elapsed = Vec::new();
            let mut gaps = Vec::new();
            let mut exact = 0;
            let mut hits = 0;
            let mut calls = 0;
            for seed in 0..trials {
                plan.seed = Some(seed as u64);
                let start = Instant::now();
                let report = black_box(plan.search_by(black_box(rows), project)).unwrap();
                elapsed.push(start.elapsed());

                let value = report.best.value.into();
                assert!(report.calls <= budget);
                assert_eq!(value, project(&rows[report.best.index]).into());
                if report.calls == len {
                    assert_eq!(report.claim, Claim::Deterministic { gap: 0 });
                    assert_eq!(value, truth);
                } else {
                    assert!(!matches!(report.claim, Claim::Deterministic { .. }));
                }
                let hit = match direction {
                    Direction::Min => value <= cutoff,
                    Direction::Max => value >= cutoff,
                };
                gaps.push((truth - value).abs());
                exact += usize::from(value == truth);
                hits += usize::from(hit);
                calls += report.calls;
            }
            elapsed.sort_unstable();
            gaps.sort_unstable_by(f64::total_cmp);
            let ns = elapsed[trials / 2].as_nanos();
            let gap = gaps.iter().sum::<f64>() / trials as f64;
            let p90 = gaps[(9 * trials).div_ceil(10) - 1];
            let relative = if span == 0.0 { 0.0 } else { 100.0 * gap / span };
            let pct = |n: usize| 100.0 * n as f64 / trials as f64;
            println!(
                "{name},{unit},{direction:?},{len},{truth},{budget},{method},{trials},{},{gap:.9},{p90:.9},{relative:.5},{:.2},{:.2},{ns}",
                calls / trials, pct(exact), pct(hits)
            );
        };
        run("scan", len, Strategy::Sequential, Goal::Best);
        for budget in [64, 256, 512] {
            run("prefix", budget, Strategy::Sequential, Goal::Best);
            run("uniform", budget, Strategy::Uniform, Goal::Best);
            run("stratified", budget, Strategy::Stratified, Goal::Best);
            run(
                "refined",
                budget,
                Strategy::Refined {
                    uniform_budget: budget * 3 / 4,
                },
                Goal::Best,
            );
        }
        // A different stopping objective. The actual cost is shown separately.
        run(
            "rank",
            512,
            Strategy::Uniform,
            Goal::Rank {
                fraction: 0.01,
                confidence: 0.95,
            },
        );
    }
}

fn main() {
    eprintln!("{}", open_data::CREDIT);
    println!("series,unit,direction,len,optimum,budget,method,trials,calls,mean_gap,p90_gap,mean_gap_pct_span,exact_pct,rank_hit_pct,median_ns");
    compare("kepler_flux", "e-/s", &open_data::kepler(), |r| r.1);

    let quake = open_data::parkfield();
    for (i, name) in ["parkfield_north", "parkfield_east", "parkfield_up"]
        .into_iter()
        .enumerate()
    {
        compare(name, "cm/s^2", &quake, |r| r.1[i]);
    }
    compare("parkfield_norm", "cm/s^2", &quake, |(_, [n, e, u])| {
        (n * n + e * e + u * u).sqrt()
    });

    let eeg = open_data::eeg();
    for (i, name) in ["eeg_c3", "eeg_cz", "eeg_c4"].into_iter().enumerate() {
        compare(name, "uV", &eeg, |r| r.1[i]);
    }
    compare("eeg_spread", "uV", &eeg, |(_, channels)| {
        channels
            .iter()
            .max()
            .unwrap()
            .abs_diff(*channels.iter().min().unwrap())
    });
}
