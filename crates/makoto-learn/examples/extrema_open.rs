//! Native-unit extrema followed by a separate chronological threshold test.
use makoto_learn::extrema::{
    series::{fit_threshold, Goal, Plan, Strategy, Value},
    Direction,
};
use std::fmt::Display;

#[path = "extrema/open_data.rs"]
mod open_data;

fn examine<T: Display, R, V: Value + Display>(
    name: &str,
    rows: &[(T, R)],
    direction: Direction,
    project: impl Fn(&R) -> V,
) -> Result<(), String> {
    let value = |row: &(T, R)| project(&row.1);
    let mut scan = Plan::new(direction, rows.len(), Goal::Best);
    scan.strategy = Strategy::Sequential;
    let full = scan.search_by(rows, value)?;
    println!(
        "{name} {direction:?}  {} at {} (row {})",
        full.best.value, full.best.record.0, full.best.index
    );

    // Fit on the first fifth only. Neither the full scan nor the future
    // samples influence the threshold or the order of the test probes.
    let (past, future) = rows.split_at(rows.len() / 5);
    let training: Vec<_> = past.iter().map(value).collect();
    let budget = 256;
    let cutoff = fit_threshold(direction, &training, budget, 0.95)?;
    let mut plan = Plan::new(direction, budget, Goal::Threshold(cutoff));
    println!(
        "  Training threshold {cutoff} over {} rows, testing {} later rows",
        past.len(),
        future.len()
    );
    for strategy in [
        Strategy::Uniform,
        Strategy::Stratified,
        Strategy::Refined {
            uniform_budget: 192,
        },
    ] {
        plan.strategy = strategy;
        let mut hits = 0;
        let mut calls = 0;
        for seed in 0..101 {
            plan.seed = Some(seed);
            let report = plan.search_by(future, value)?;
            hits += usize::from(report.threshold_hit.unwrap());
            calls += report.calls;
        }
        println!(
            "  {strategy:?}  {hits}/101 hits, {:.1} mean reads",
            calls as f64 / 101.0
        );
    }
    Ok(())
}

fn main() -> Result<(), String> {
    eprintln!("{}", open_data::CREDIT);
    examine(
        "Kepler flux (electrons/s, BKJD)",
        &open_data::kepler(),
        Direction::Min,
        |&flux| flux,
    )?;
    examine(
        "Parkfield acceleration norm (cm/s², seconds)",
        &open_data::parkfield(),
        Direction::Max,
        |[n, e, u]| (n * n + e * e + u * u).sqrt(),
    )?;
    examine(
        "EEG C3 (µV, sample)",
        &open_data::eeg(),
        Direction::Max,
        |channels| channels[0],
    )
}
