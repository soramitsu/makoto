use super::*;
use crate::extrema::{Claim, Direction::*, StopReason};

const STRATEGIES: [Strategy; 6] = [
    Strategy::Region,
    Strategy::Lag,
    Strategy::Combined,
    Strategy::Tiebreak,
    Strategy::Weighted,
    Strategy::HalfLag,
];

fn orient(direction: Direction, x: Reading) -> Reading {
    match direction {
        Max => x,
        Min => x.map(|b| !b),
    }
}

#[test]
fn feature_is_monotone_at_every_bin_edge_and_saturates() {
    let mut start = 0u32;
    for code in 0u16..=255 {
        // Sixteen equal intervals per octave of remaining headroom.
        let width = 1u32 << (27 - code / 16);
        for prefix in [start, start + width - 1] {
            let mut x = [0; 32];
            x[..4].copy_from_slice(&prefix.to_be_bytes());
            assert_eq!(feature(Max, &x), code);
            assert_eq!(feature(Min, &orient(Min, x)), code);
        }
        start += width;
    }
    assert_eq!(feature(Max, &[0xff; 32]), 255);
    assert_eq!(feature(Min, &[0; 32]), 255);
}

#[test]
fn saturated_probes_use_the_last_bit_then_keep_the_first_exact_tie() {
    // The lowest value has the most active bits. All three share code 255.
    let mut low = [0xff; 32];
    low[2] = 0x7f;
    let mut runner_up = [0; 32];
    runner_up[..3].copy_from_slice(&[0xff, 0xff, 0x80]);
    let mut winner = runner_up;
    winner[31] = 1;
    for direction in [Max, Min] {
        let model = Model::fit(direction, &[&[low], &[winner]]).unwrap();
        for strategy in STRATEGIES {
            let mut times = Vec::new();
            let report = model
                .search(strategy, 100, 8, Some(19), |t| {
                    times.push(t);
                    Ok(orient(
                        direction,
                        match times.len() {
                            1..=5 => low,
                            6 => runner_up,
                            _ => winner,
                        },
                    ))
                })
                .unwrap();
            assert_eq!((times.len(), report.calls), (8, 8));
            assert_eq!(report.best.index, times[6]);
            assert_eq!(report.best.value, orient(direction, winner));
            assert_eq!(report.claim, Claim::Empirical);
        }
    }
}

#[test]
fn distinct_calls_share_one_budget_and_replay_seed() {
    for direction in [Max, Min] {
        let model = Model::fit(direction, &[&[[0; 32]], &[[0xff; 32]]]).unwrap();
        for strategy in STRATEGIES {
            for (len, budget) in [(1, 1), (17, 3), (17, 11), (17, 20), (usize::MAX, 8)] {
                let run = |seed| {
                    let mut times = Vec::new();
                    let report = model
                        .search(strategy, len, budget, seed, |i| {
                            assert!(i < len && !times.contains(&i));
                            times.push(i);
                            Ok(orient(direction, [0xff; 32]))
                        })
                        .unwrap();
                    (report, times)
                };
                let (report, times) = run(None);
                let cap = budget.min(len);
                let uniform = match strategy {
                    Strategy::Lag | Strategy::Tiebreak => cap - cap / 4,
                    Strategy::Weighted | Strategy::HalfLag => cap - cap / 2,
                    _ => 0,
                };
                assert_eq!(
                    (times.len(), report.calls, report.uniform_calls),
                    (cap, cap, uniform)
                );
                assert_eq!(report.best.index, times[0]);
                if cap == len {
                    assert_eq!(report.stop, StopReason::Exhausted);
                    assert_eq!(report.claim, Claim::Deterministic { gap: 0 });
                } else {
                    assert_eq!(report.stop, StopReason::BudgetReached);
                    assert_eq!(report.claim, Claim::Empirical);
                }
                assert!(report.seed.is_some());
                let pilot = crate::extrema::uniform::times(len, report.seed.unwrap()).take(uniform);
                assert!(pilot.eq(times[..uniform].iter().copied()));
                assert_eq!(run(report.seed), (report, times));
            }
        }
    }
}

fn marker_model(direction: Direction, extra_miss: bool) -> Model {
    let reading = |byte| orient(direction, [byte; 32]);
    let mut row = vec![reading(0x80); 3200];
    // All 32 tail events are in the first four sections. Their spacing
    // makes +8 the only lag that leads from either marker to a tail event.
    for i in 0..32 {
        let source = 10 + 19 * i;
        row[source + 8] = reading(0xff);
        if i < 5 {
            row[source] = reading(0x10);
        } else if i < 9 {
            row[source] = reading(0x40);
        }
    }
    row[1000] = reading(0x60); // Every lag from this marker is a miss.
    if extra_miss {
        row[2000] = reading(0x40);
    }
    Model::fit(direction, &[&row, &row]).unwrap()
}

#[test]
fn positive_lag_lift_gets_a_quarter_bonus_at_the_source_only() {
    for direction in [Max, Min] {
        for extra_miss in [false, true] {
            let model = marker_model(direction, extra_miss);
            // Seed 10 starts outside, then inside. Both proposed targets
            // lie outside, so a target-based bonus cannot reverse the order.
            let preferred = |t| model.sections().prefers(t, 256);
            assert_eq!(
                [202, 59, 210, 67].map(preferred),
                [false, true, false, false]
            );
            let run = |strategy| {
                let mut times = Vec::new();
                model
                    .search(strategy, 256, 4, Some(10), |t| {
                        times.push(t);
                        let byte = match t {
                            202 => 0x10,
                            59 => 0x40,
                            _ => 0x60,
                        };
                        Ok(orient(direction, [byte; 32]))
                    })
                    .unwrap();
                times
            };
            assert_eq!(run(Strategy::HalfLag), [202, 59, 210, 67]);
            // Lift is (hits - 0.01 * n) / (4096 + n). The ratio between
            // the 5/5 marker and the 4/4 marker is just below 1.25.
            // One extra miss (4/5) puts the ratio just above 1.25.
            let expected = if extra_miss { [210, 67] } else { [67, 210] };
            assert_eq!(run(Strategy::Weighted), [202, 59, expected[0], expected[1]]);
        }
    }
}

#[test]
fn negative_lag_lift_keeps_measurement_order_across_sections() {
    let model = marker_model(Max, false);
    assert!(model.sections().prefers(54, 256));
    assert!(!model.sections().prefers(137, 256));
    for strategy in [Strategy::HalfLag, Strategy::Weighted] {
        let mut times = Vec::new();
        model
            .search(strategy, 256, 4, Some(8), |t| {
                times.push(t);
                Ok([0x60; 32])
            })
            .unwrap();
        // Multiplying negative scores at preferred sources would push
        // the first observation behind the second one.
        assert_eq!(times[..3], [54, 137, 53]);
    }
}

#[test]
fn a_regional_marker_predicts_two_successive_lag_probes() {
    for direction in [Max, Min] {
        let reading = |byte| orient(direction, [byte; 32]);
        let mut row = [reading(0x80); 200];
        // The two highest values are in the top 1%. Only the first of
        // those is reachable in one allowed offset from the marker.
        row[3] = reading(0x10);
        row[11] = reading(0xf0);
        row[27] = reading(0xff);
        let model = Model::fit(direction, &[&row, &row.repeat(5)]).unwrap();
        let len = 10_000;
        let seed = Some(1234);
        let mut expected = Vec::new();
        model
            .region()
            .search(len, 6, seed, |t| {
                expected.push(t);
                Ok(0)
            })
            .unwrap();
        let source = *expected
            .iter()
            .find(|&&t| {
                t + 24 < len && !expected.contains(&(t + 8)) && !expected.contains(&(t + 24))
            })
            .unwrap();
        expected.extend([source + 8, source + 24]);
        let mut actual = Vec::new();
        let result = model
            .search(Strategy::Combined, len, 8, seed, |t| {
                actual.push(t);
                Ok(match t.checked_sub(source) {
                    Some(0) => row[3],
                    Some(8) => row[11],
                    Some(24) => row[27],
                    _ => reading(0x50),
                })
            })
            .unwrap();
        assert_eq!(actual, expected);
        assert_eq!(
            (result.best.index, result.best.value),
            (source + 24, row[27])
        );
    }
}

#[test]
fn invalid_inputs_and_failed_probes_never_spend_an_extra_call() {
    let row = [[0; 32]; 10];
    assert!(Model::fit(Max, &[]).is_err());
    assert!(Model::fit(Max, &[&row]).is_err());
    assert!(Model::fit(Max, &[&row, &[]]).is_err());
    let model = Model::fit(Max, &[&row, &row]).unwrap();
    for strategy in STRATEGIES {
        for (len, budget) in [(0, 8), (20, 0)] {
            assert!(model
                .search(strategy, len, budget, None, |_| panic!("unexpected read"))
                .is_err());
        }
        for fail in [1, 7] {
            let mut calls = 0;
            let result = model.search(strategy, 20, 8, Some(2), |_| {
                calls += 1;
                if calls == fail {
                    Err("device".into())
                } else {
                    Ok([0; 32])
                }
            });
            assert_eq!(result.unwrap_err(), "device");
            assert_eq!(calls, fail);
        }
    }
}
