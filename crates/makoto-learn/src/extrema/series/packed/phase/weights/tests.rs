use super::*;
use crate::extrema::{series::packed::Model, Direction};

const PEAKS: [usize; 8] = [9, 17, 21, 37, 511, 512, 700, 1003];

fn fit(direction: Direction, sparse: bool, budgets: &[usize]) -> Vec<TunedPlan> {
    let rows = [false, true].map(|second| {
        (0..3 * 1024)
            .map(|t| {
                let phase = t % 1024;
                // The two readings flanking the 11-bit threshold have
                // identical floating-point gaps but different prefixes.
                let mut x: Reading = [255; 32];
                x[1] = 0xdf;
                if !PEAKS.contains(&phase) {
                    x = [128; 32];
                } else if !sparse || !second {
                    match phase {
                        700 => x = [255; 32],
                        1003 => {
                            x[1] = 0xe0;
                            x[2..].fill(0);
                        }
                        511 if !second => x = [255; 32],
                        _ => (),
                    }
                }
                if direction == Direction::Min {
                    x.map(|b| !b)
                } else {
                    x
                }
            })
            .collect::<Vec<_>>()
    });
    Model::fit_for_budgets(direction, &[&rows[0], &rows[1]], budgets).unwrap()
}

#[test]
fn persistent_peaks_beat_one_recording_spikes_and_depend_on_budget() {
    let plans = fit(Direction::Max, false, &[64, 512]);
    let ratio = |plan: &TunedPlan| {
        let w = plan.phase_weights();
        assert!(w.iter().map(|&(p, _)| p).eq(PEAKS));
        assert!(w.iter().all(|&(_, mass)| mass > 0.));
        assert!((w.iter().map(|x| x.1).sum::<f64>() - 1.).abs() < 1e-12);
        let weight = |p| w.iter().find(|x| x.0 == p).unwrap().1;
        assert!(weight(700) > weight(1003));
        assert!(weight(1003) > weight(511) && weight(1003) > weight(9));
        weight(700) / weight(1003)
    };
    assert!(ratio(&plans[1]) > ratio(&plans[0]));
}

#[test]
fn partial_cycles_weight_each_remaining_time_then_fall_back() {
    let mut phases = Phases::new(7, &[1, 5], 8, 1.);
    phases.weights = vec![(1, 0.75), (5, 0.25)];
    let mut hits = 0;
    for seed in 0..2048 {
        let mut times = phases.weighted_times(9, seed);
        let mut selected = [(); 3].map(|_| times.next().unwrap());
        hits += usize::from(selected[0] != 5);
        selected.sort_unstable();
        assert_eq!(selected, [1, 5, 8]);
        let mut rest: Vec<_> = times.collect();
        rest.sort_unstable();
        assert!(rest.into_iter().eq(0..9));
    }
    // Phase 1 occurs twice, so its initial probability is 6/7.
    assert!((hits as f64 / 2048. - 6. / 7.).abs() < 0.04);
}

#[test]
fn weighted_search_replays_in_both_directions_and_obeys_the_cap() {
    let high = fit(Direction::Max, false, &[64]).remove(0);
    let low = fit(Direction::Min, false, &[64]).remove(0);
    assert_eq!(high.phase_weights(), low.phase_weights());
    for len in [1, 8, 10, 67, 8192 + 10, usize::MAX] {
        let cap = len.min(high.budget());
        let prefix = high.learned_uniform_calls(len);
        let run = |plan: &TunedPlan, reverse: bool, seed| {
            let mut times = Vec::new();
            let report = plan
                .search_weighted_phases(len, seed, |t| {
                    assert!(t < len && !times.contains(&t));
                    times.push(t);
                    let mut x = [255; 32];
                    x[31] = t as u8;
                    Ok(if reverse { x.map(|b| !b) } else { x })
                })
                .unwrap();
            assert_eq!(
                (times.len(), report.calls, report.uniform_calls),
                (cap, cap, prefix)
            );
            (report, times)
        };
        let trial = run(&high, false, Some(41));
        assert_eq!(run(&high, false, trial.0.seed), trial);
        let (a, times) = trial;
        let (b, inverted) = run(&low, true, a.seed);
        assert_eq!(times, inverted);
        assert_eq!(a.best.index, b.best.index);
        assert_eq!(a.best.value.map(|v| !v), b.best.value);
        assert_eq!(
            a.best.value[31],
            times.iter().map(|&t| t as u8).max().unwrap()
        );
        let mut equal = Vec::new();
        high.search_learned_phases(len, a.seed, |t| {
            equal.push(t);
            Ok([0; 32])
        })
        .unwrap();
        assert_eq!(times[..prefix], equal[..prefix]);
        if len >= 8192 {
            let pilot = high.pilot_calls(len);
            assert_ne!(times[prefix..pilot], equal[prefix..pilot]);
            assert!(times[prefix..pilot]
                .iter()
                .all(|t| PEAKS.contains(&(t % 1024))));
        }
    }
}

#[test]
fn missing_deep_tail_on_one_row_replays_equal_phases_exactly() {
    let plan = fit(Direction::Max, true, &[64]).remove(0);
    assert_eq!(plan.phase_weights().len(), PEAKS.len());
    assert!(plan.phase_weights().iter().all(|x| x.1 == 0.125));
    let run = |weighted| {
        let mut times = Vec::new();
        let read = |t| {
            times.push(t);
            Ok([128; 32])
        };
        let report = if weighted {
            plan.search_weighted_phases(8192, Some(13), read)
        } else {
            plan.search_learned_phases(8192, Some(13), read)
        }
        .unwrap();
        (report, times)
    };
    assert_eq!(run(true), run(false));
}

#[test]
fn weighted_search_stops_at_the_first_failed_read() {
    let plan = fit(Direction::Max, false, &[64]).remove(0);
    assert!(plan
        .search_weighted_phases(0, None, |_| panic!("unexpected read"))
        .is_err());
    let n = 8192;
    for fail in [
        1,
        plan.learned_uniform_calls(n) + 1,
        plan.pilot_calls(n) + 1,
    ] {
        let mut calls = 0;
        let result = plan.search_weighted_phases(n, Some(13), |_| {
            calls += 1;
            if calls == fail {
                Err("failed".into())
            } else {
                Ok([128; 32])
            }
        });
        assert_eq!(result.unwrap_err(), "failed");
        assert_eq!(calls, fail);
    }
}
