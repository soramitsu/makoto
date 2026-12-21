use super::series::{Goal, Plan, Strategy};
use super::{validate_probability, Observation, Policy, Report, Target, MAX_COUNT};
use crate::minimize::word;
use std::collections::HashMap;

/// Sufficient uniform calls for a best-of-sample result in the desired
/// fraction with the requested confidence. Both parameters are in (0, 1].
/// At least ceil(fraction * len) positions qualify, so the miss probability
/// after B draws without replacement is at most (1 - fraction)^B.
/// Scanning the entire recording always suffices.
pub fn rank_budget(len: usize, fraction: f64, confidence: f64) -> Result<usize, String> {
    if len == 0 {
        return Err("rank search needs a nonempty recording".into());
    }
    validate_probability(fraction)?;
    validate_probability(confidence)?;
    if confidence <= fraction {
        return Ok(1);
    }
    if confidence == 1.0 {
        return Ok(len);
    }
    let draws = (-confidence).ln_1p() / (-fraction).ln_1p();
    let cap = (draws.ceil() as usize).clamp(1, len);
    // The logarithm ratio can round down to the preceding integer.
    Ok(
        if cap < len && rank_confidence(fraction, cap) < confidence {
            cap + 1
        } else {
            cap
        },
    )
}

pub(super) fn rank_confidence(fraction: f64, draws: usize) -> f64 {
    // Preserve the exact one-draw boundary. For longer runs a positive
    // miss probability can round away, so keep the bound below certainty.
    if draws == 1 {
        return fraction;
    }
    (-((-fraction).ln_1p() * draws as f64).exp_m1()).min(1.0_f64.next_down())
}

// Reject the excess 2^64 mod n words before reducing modulo n.
pub(super) fn below(n: usize, state: &mut u64) -> usize {
    let n = n as u64;
    let skip = n.wrapping_neg() % n;
    loop {
        let x = word(state) as u64;
        if x >= skip {
            return (x % n) as usize;
        }
    }
}

// Lazy Fisher-Yates. Only displaced slots in the unqueried prefix need
// storage. Pop the last slot and move its value to the sampled slot.
pub(super) fn times(len: usize, mut state: u64) -> impl Iterator<Item = usize> {
    let mut slots = HashMap::new();
    (0..len).rev().map(move |last| {
        let j = below(last + 1, &mut state);
        let tail = slots.remove(&last).unwrap_or(last);
        if j == last {
            tail
        } else {
            slots.insert(j, tail).unwrap_or(j)
        }
    })
}

pub(super) fn search(
    len: usize,
    policy: Policy,
    uniform_budget: Option<usize>,
    mut read: impl FnMut(usize) -> Result<u16, String>,
) -> Result<Report, String> {
    let goal = match policy.target {
        Target::Best => Goal::Best,
        Target::Threshold(t) => Goal::Threshold(t),
        Target::Rank {
            fraction,
            confidence,
        } => Goal::Rank {
            fraction,
            confidence,
        },
        Target::Bounded { .. } => unreachable!("bounded search uses intervals"),
    };
    let mut plan = Plan::new(policy.direction, policy.budget, goal);
    plan.seed = policy.seed;
    if let Some(uniform_budget) = uniform_budget {
        plan.strategy = Strategy::Refined { uniform_budget };
    }
    let report = plan.run(len, Some(policy.direction.score(MAX_COUNT)), |i| {
        Ok(((), read(i)?))
    })?;
    Ok(Report {
        best: Observation {
            time: report.best.index,
            count: report.best.value,
        },
        calls: report.calls,
        uniform_calls: report.uniform_calls,
        stop: report.stop,
        threshold_hit: report.threshold_hit,
        claim: report.claim,
        seed: report.seed,
    })
}
