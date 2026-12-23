//! Check pilot correlation lengths on stationary AR(1) traces.
//! Each budget uses the same signals. Pass --paired or --sparse-pairs
//! to spend part of the pilot on partners of uniformly sampled anchors.
//! --uniform-lags applies the same estimator to a uniform pilot.
//! Run with cargo run --release -p makoto-learn --example extrema_pilot_lengths.
#[path = "extrema/pilot_options.rs"]
mod pilot_options;

use makoto_learn::extrema::{
    series::multiscale::pilot::{Group, Predictors, SwitchModel},
    Direction,
};

const LEN: usize = 8192;
const TRIALS: usize = 256;

// Unit-variance Gaussian innovations from a deterministic simulation stream.
// The search draws have a separate seed and never use this generator.
fn trace(length: f64, mut state: u64) -> Vec<f64> {
    let mut uniform = || {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        ((state >> 32) as f64 + 0.5) / (1u64 << 32) as f64
    };
    let mut normal = || (-2. * uniform().ln()).sqrt() * (std::f64::consts::TAU * uniform()).cos();
    // At separation h the population correlation is rho^h = exp(-h/length).
    let rho = (-1. / length).exp();
    let noise = (1. - rho * rho).sqrt();
    let mut x = normal();
    (0..LEN)
        .map(|_| {
            x = rho * x + noise * normal();
            x
        })
        .collect()
}

fn main() -> Result<(), String> {
    let sampling = pilot_options::sampling()?;
    println!("true_rows,budget,pilot_reads,trials,estimated,median_rows,within_factor_two_pct");
    for budget in [64usize, 256, 512] {
        // Fit on two separate traces. The correlation estimate precedes
        // stride selection and does not use the fitted weights.
        let train = |length, seed| {
            Group::measure_with(
                Direction::Max,
                budget,
                &[&trace(length, seed)],
                &[501, 502],
                sampling,
            )
        };
        let a = train(32., 10001)?;
        let b = train(256., 10002)?;
        let model = SwitchModel::fit(&[&[&a, &b]], Predictors::Correlation)?;
        for length in [4., 32., 256., 1024.] {
            let mut estimates = Vec::new();
            for trial in 0..TRIALS {
                let signal = trace(length, trial as u64 + 1);
                let (decision, report) =
                    model.search(LEN, Some(trial as u64), true, |i| Ok(((), signal[i])))?;
                assert_eq!(report.calls, budget);
                assert_eq!(report.uniform_calls, sampling.anchors(budget / 4));
                if let Some(rows) = decision.length {
                    estimates.push(rows);
                }
            }
            estimates.sort_by(f64::total_cmp);
            let n = estimates.len();
            let median = if n == 0 {
                String::new()
            } else {
                format!("{:.3}", (estimates[(n - 1) / 2] + estimates[n / 2]) / 2.)
            };
            let close = estimates
                .iter()
                .filter(|&&x| (length / 2. ..=length * 2.).contains(&x))
                .count();
            println!(
                "{length},{budget},{},{TRIALS},{n},{median},{:.2}",
                budget / 4,
                100. * close as f64 / TRIALS as f64
            );
        }
    }
    Ok(())
}
