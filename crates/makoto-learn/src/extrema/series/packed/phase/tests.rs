use super::*;
use crate::extrema::{series::packed::Model, Claim, Direction, StopReason};

const PEAKS: [usize; KEEP] = [9, 17, 21, 37, 511, 512, 700, 1023];

fn plan(direction: Direction) -> TunedPlan {
    let endpoint = if direction == Direction::Max { 255 } else { 0 };
    let row: Vec<Reading> = (0..2 * PERIOD + 18)
        .map(|t| {
            if PEAKS.contains(&(t % PERIOD)) {
                [endpoint; 32]
            } else {
                [128; 32]
            }
        })
        .collect();
    Model::fit_for_budget(direction, &[&row, &row[..PERIOD]], 33).unwrap()
}

#[test]
fn phases_require_enough_support_and_include_only_valid_partial_cycle_times() {
    let mut codes = [127; PERIOD];
    for i in PEAKS {
        assert!(Phases::fit(&[&codes]).is_none());
        codes[i] = 128;
    }
    let phases = Phases::fit(&[&codes]).unwrap();
    assert_eq!(phases.preferred, PEAKS);
    let mut times: Vec<_> = phases.times(PERIOD + 18, 42).take(KEEP + 2).collect();
    times.sort_unstable();
    assert_eq!(times[..KEEP], PEAKS);
    assert_eq!(times[KEEP..], [PERIOD + 9, PERIOD + 17]);
}

#[test]
fn mixed_pilot_replays_and_keeps_first_full_width_winner_in_both_directions() {
    for direction in [Direction::Max, Direction::Min] {
        let plan = plan(direction);
        assert_eq!(plan.phases.as_ref().unwrap().preferred, PEAKS);
        // Short rows also force fallback after zero or one phase starts.
        for len in [1, 8, 13, 34, 3 * PERIOD + 18, usize::MAX] {
            let cap = len.min(plan.budget());
            let pilot = plan.pilot_calls(len);
            let prefix = plan.phased_uniform_calls(len);
            assert_eq!(prefix, pilot.div_ceil(2));
            let run = |seed| {
                let mut times = Vec::new();
                let result = plan
                    .search_phased(len, seed, |t| {
                        assert!(t < len && !times.contains(&t));
                        times.push(t);
                        let mut value = [255; 32];
                        if times.len() < cap.saturating_sub(1) {
                            value[31] = 254;
                        }
                        Ok(if direction == Direction::Max {
                            value
                        } else {
                            value.map(|b| !b)
                        })
                    })
                    .unwrap();
                (result, times)
            };
            let (result, times) = run(None);
            assert_eq!(
                (times.len(), result.calls, result.uniform_calls),
                (cap, cap, prefix)
            );
            assert!(uniform::times(len, result.seed.unwrap())
                .take(prefix)
                .eq(times[..prefix].iter().copied()));
            if len >= 3 * PERIOD {
                assert!(times[prefix..pilot]
                    .iter()
                    .all(|t| PEAKS.contains(&(t % PERIOD))));
            }
            assert_eq!(result.best.index, times[cap.saturating_sub(2)]);
            assert_eq!(
                result.best.value,
                if direction == Direction::Max {
                    [255; 32]
                } else {
                    [0; 32]
                }
            );
            let expected = if cap == len {
                (StopReason::Exhausted, Claim::Deterministic { gap: 0 })
            } else {
                (StopReason::BudgetReached, Claim::Empirical)
            };
            assert_eq!((result.stop, result.claim), expected);
            assert_eq!(run(result.seed), (result, times));
        }
    }
}

#[test]
fn learned_phases_follow_an_aligned_motif_and_replay_when_inverted() {
    // Every candidate period is a multiple of this motif.
    let peak = |t: usize| [9, 30, 53, 99].contains(&(t % 128));
    let row: Vec<Reading> = (0..4096)
        .map(|t| if peak(t) { [255; 32] } else { [128; 32] })
        .collect();
    let inverse: Vec<_> = row.iter().map(|x| x.map(|b| !b)).collect();
    let high = Model::fit_for_budget(Direction::Max, &[&row, &row[..2048]], 33).unwrap();
    let low = Model::fit_for_budget(Direction::Min, &[&inverse, &inverse[..2048]], 33).unwrap();
    let (period, keep, score) = high.phase_settings();
    assert!(period > 0 && keep > 0 && score > 0.);
    assert_eq!(low.phase_settings(), high.phase_settings());
    for len in [1, 8, 13, 34, 9 * period + 18, usize::MAX] {
        let cap = len.min(high.budget());
        let pilot = high.pilot_calls(len);
        let prefix = high.learned_uniform_calls(len);
        assert_eq!(low.learned_uniform_calls(len), prefix);
        let run = |plan: &TunedPlan, reverse: bool, seed| {
            let mut times = Vec::new();
            let result = plan
                .search_learned_phases(len, seed, |t| {
                    assert!(t < len && !times.contains(&t));
                    times.push(t);
                    // Inside one saturated bin, the motif wins by one bit.
                    let mut x = [255; 32];
                    x[31] = if peak(t) { 255 } else { 254 };
                    Ok(if reverse { x.map(|b| !b) } else { x })
                })
                .unwrap();
            assert_eq!(
                (times.len(), result.calls, result.uniform_calls),
                (cap, cap, prefix)
            );
            (result, times)
        };
        let trial = run(&high, false, Some(42));
        assert_eq!(run(&high, false, trial.0.seed), trial);
        let (a, times) = trial;
        let (b, inverted) = run(&low, true, a.seed);
        assert_eq!(times, inverted);
        assert!(uniform::times(len, a.seed.unwrap())
            .take(prefix)
            .eq(times[..prefix].iter().copied()));
        if len >= 9 * period {
            assert!(prefix < pilot);
            assert!(times[prefix..pilot].iter().copied().all(peak));
        }
        let first = times.iter().copied().find(|&t| peak(t)).unwrap_or(times[0]);
        assert_eq!((a.best.index, b.best.index), (first, first));
        assert_eq!(a.best.value[31], if peak(first) { 255 } else { 254 });
        assert_eq!(a.best.value.map(|x| !x), b.best.value);
    }
}

#[test]
fn flat_recording_reverts_to_the_same_tuned_search() {
    let row = [[255; 32]; 128];
    let plan = Model::fit_for_budget(Direction::Max, &[&row, &row], 23).unwrap();
    assert_eq!(plan.phased_uniform_calls(128), plan.pilot_calls(128));
    assert_eq!(plan.phase_settings(), (0, 0, 0.));
    assert_eq!(plan.learned_uniform_calls(128), plan.pilot_calls(128));
    let mut baseline = Vec::new();
    let mut phased = Vec::new();
    let mut learned = Vec::new();
    let a = plan
        .search(128, Some(11), |t| {
            baseline.push(t);
            Ok(row[t])
        })
        .unwrap();
    let b = plan
        .search_phased(128, Some(11), |t| {
            phased.push(t);
            Ok(row[t])
        })
        .unwrap();
    let c = plan
        .search_learned_phases(128, Some(11), |t| {
            learned.push(t);
            Ok(row[t])
        })
        .unwrap();
    assert_eq!((&a, &baseline), (&b, &phased));
    assert_eq!((a, baseline), (c, learned));
}

#[test]
fn each_stage_propagates_the_first_failed_read() {
    let plan = plan(Direction::Max);
    assert!(plan
        .search_phased(0, None, |_| panic!("unexpected read"))
        .is_err());
    assert!(plan
        .search_learned_phases(0, None, |_| panic!("unexpected read"))
        .is_err());
    let n = 3 * PERIOD;
    for (learned, prefix) in [
        (false, plan.phased_uniform_calls(n)),
        (true, plan.learned_uniform_calls(n)),
    ] {
        for fail in [1, prefix + 1, plan.pilot_calls(n) + 1] {
            let mut calls = 0;
            let read = |_| {
                calls += 1;
                if calls == fail {
                    Err("failed read".into())
                } else {
                    Ok([128; 32])
                }
            };
            let result = if learned {
                plan.search_learned_phases(n, Some(13), read)
            } else {
                plan.search_phased(n, Some(13), read)
            };
            assert_eq!(result.unwrap_err(), "failed read");
            assert_eq!(calls, fail);
        }
    }
}

#[test]
fn validation_changes_period_count_and_split_when_the_signal_supports_it() {
    // Eight equally frequent peaks per 2048 steps. The first four are
    // closer to the endpoint, making them more valuable for a long search.
    let mut row = vec![[0; 32]; 8192];
    for cycle in row.chunks_mut(2048) {
        for (i, reading) in cycle.iter_mut().take(8).enumerate() {
            reading[0] = 255;
            if i < 4 {
                *reading = [255; 32];
            }
        }
    }
    let training = &[&row[..], &row[..]];
    let batch = Model::fit_for_budgets(Direction::Max, training, &[1024, 2]).unwrap();
    for (plan, count) in batch.iter().zip([4, 8]) {
        let (period, keep, _) = plan.phase_settings();
        assert_eq!((period, keep), (2048, count));
        let single = Model::fit_for_budget(Direction::Max, training, plan.budget()).unwrap();
        assert_eq!(plan.phase_settings(), single.phase_settings());
        assert_eq!(
            plan.learned_uniform_calls(row.len()),
            single.learned_uniform_calls(row.len())
        );
    }
    assert!(batch[0].learned_uniform_calls(row.len()) < batch[0].phased_uniform_calls(row.len()));
}
