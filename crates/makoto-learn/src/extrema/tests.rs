use super::{Direction::*, *};
use std::collections::HashSet;

fn run(policy: Policy, row: &[u16]) -> (Report, Vec<usize>) {
    let mut times = Vec::new();
    let report = policy
        .search(row.len(), |t| {
            times.push(t);
            Ok(row[t])
        })
        .unwrap();
    assert_eq!(report.calls, times.len());
    assert!(report.calls <= policy.budget);
    assert_eq!(times.iter().collect::<HashSet<_>>().len(), times.len());
    let &time = times
        .iter()
        .min_by_key(|&&t| match policy.direction {
            Max => MAX_COUNT - row[t],
            Min => row[t],
        })
        .unwrap();
    assert_eq!(
        report.best,
        Observation {
            time,
            count: row[time]
        }
    );
    (report, times)
}

#[test]
fn best_is_the_first_measured_extremum_at_every_cap() {
    let rows: &[&[u16]] = &[
        &[128],
        &[5; 9],
        &[170, 128, 128, 128, 128, 128, 85],
        &[90, 90, 90, 129, 150, 150, 150, 120, 150, 150, 90, 90],
    ];
    for direction in [Min, Max] {
        for &row in rows {
            for seed in [0, 1, 293, u64::MAX] {
                let mut plan = Policy::new(direction, usize::MAX, Target::Best);
                plan.seed = Some(seed);
                let (full, order) = run(plan, row);
                assert_eq!(full.calls, row.len());
                assert_eq!(full.stop, StopReason::Exhausted);
                assert_eq!(full.claim, Claim::Deterministic { gap: 0 });
                for cap in 1..row.len() {
                    let (report, times) = run(
                        Policy {
                            budget: cap,
                            ..plan
                        },
                        row,
                    );
                    assert_eq!(times, order[..cap]);
                    assert_eq!(report.stop, StopReason::BudgetReached);
                    assert_eq!(report.uniform_calls, cap);
                    assert_eq!(report.threshold_hit, None);
                    assert_eq!(report.claim, Claim::Empirical);
                }
            }
        }
    }
}

#[test]
fn a_fresh_search_can_be_replayed_and_stops_on_the_first_inclusive_hit() {
    for direction in [Max, Min] {
        let mut policy = Policy::new(direction, 8, Target::Best);
        let mut row = [128; 9];
        let (first, order) = run(policy, &row);
        policy.seed = first.seed;
        assert!(policy.seed.is_some());
        assert_eq!(run(policy, &row), (first, order.clone()));

        let threshold = if direction == Max { 150 } else { 106 };
        row[order[2]] = threshold;
        row[order[3]] = direction.score(MAX_COUNT);
        policy.target = Target::Threshold(threshold);
        let (hit, times) = run(policy, &row);
        assert_eq!(times, order[..3]);
        assert_eq!(hit.threshold_hit, Some(true));
        assert_eq!(hit.stop, StopReason::ThresholdReached);
        assert_eq!(hit.claim, Claim::Empirical);
        let (miss, _) = run(
            Policy {
                budget: 2,
                ..policy
            },
            &row,
        );
        assert_eq!(miss.threshold_hit, Some(false));
        assert_eq!(miss.stop, StopReason::BudgetReached);
        let (limit, _) = run(
            Policy {
                target: Target::Best,
                ..policy
            },
            &row,
        );
        assert_eq!(limit.calls, 4);
        assert_eq!(limit.stop, StopReason::PhysicalLimit);
        assert_eq!(limit.claim, Claim::Deterministic { gap: 0 });
    }
}

#[test]
fn reports_threshold_status_even_when_the_optimum_is_certified() {
    let policy = Policy::new(Max, 8, Target::Threshold(150));
    for (row, expected, stop) in [
        (&[256, 256][..], true, StopReason::PhysicalLimit),
        (&[100][..], false, StopReason::Exhausted),
        (&[150][..], true, StopReason::Exhausted),
    ] {
        let (report, _) = run(policy, row);
        assert_eq!(report.threshold_hit, Some(expected));
        assert_eq!(report.stop, stop);
        assert_eq!(report.claim, Claim::Deterministic { gap: 0 });
    }
}

#[test]
fn rank_budget_is_conservative_and_respects_short_rows_and_caps() {
    assert_eq!(rank_budget(1_000_000, 0.01, 0.95), Ok(299));
    assert_eq!(rank_budget(1_000_000, 0.001, 0.95), Ok(2995));
    assert_eq!(rank_budget(1_000_000, 0.01, 1.0 - 0.05 / 3.0), Ok(408));
    assert_eq!(rank_budget(17, 0.01, 0.95), Ok(17));
    assert_eq!(rank_budget(17, 1.0, 1.0), Ok(1));
    assert_eq!(rank_budget(17, 0.01, 1.0), Ok(17));
    assert_eq!(rank_budget(17, f64::MIN_POSITIVE, 0.9), Ok(17));

    for direction in [Min, Max] {
        let target = Target::Rank {
            fraction: 0.01,
            confidence: 0.95,
        };
        let plan = Policy::new(direction, 1024, target);
        let row = [128; 4096];
        for cap in [64, 299, 1024] {
            let (r, _) = run(
                Policy {
                    budget: cap,
                    ..plan
                },
                &row,
            );
            assert_eq!(r.uniform_calls, cap.min(299));
            let Claim::Sampling {
                fraction,
                confidence,
            } = r.claim
            else {
                panic!()
            };
            assert_eq!(fraction, 0.01);
            assert!((confidence - (1.0 - 0.99f64.powi(r.calls as i32))).abs() < 1e-14);
            assert_eq!(confidence >= 0.95, cap >= 299);
            assert_eq!(
                r.stop,
                if cap < 299 {
                    StopReason::BudgetReached
                } else {
                    StopReason::RankBudget
                }
            );
        }
        let (short, _) = run(plan, &row[..20]);
        assert_eq!(short.claim, Claim::Deterministic { gap: 0 });
        let (limit, _) = run(plan, &[direction.score(MAX_COUNT); 512]);
        assert_eq!(limit.calls, 1);
        assert_eq!(limit.stop, StopReason::PhysicalLimit);
        assert_eq!(limit.claim, Claim::Deterministic { gap: 0 });
    }
}

#[test]
fn a_single_draw_preserves_the_requested_rank_probability() {
    let target = Target::Rank {
        fraction: 0.25,
        confidence: 0.25,
    };
    let (report, _) = run(Policy::new(Max, 10, target), &[128; 100]);
    assert_eq!(report.calls, 1);
    assert_eq!(report.stop, StopReason::RankBudget);
    assert_eq!(
        report.claim,
        Claim::Sampling {
            fraction: 0.25,
            confidence: 0.25
        }
    );
    assert_eq!(rank_budget(100, 0.25, 0.25_f64.next_up()), Ok(2));
}

#[test]
fn high_rank_confidence_does_not_round_to_certainty() {
    let target = Target::Rank {
        fraction: 0.5,
        confidence: 1.0,
    };
    let (report, _) = run(Policy::new(Max, 100, target), &[128; 1000]);
    assert_eq!(report.stop, StopReason::BudgetReached);
    assert!(matches!(report.claim, Claim::Sampling { confidence, .. } if confidence < 1.0));
}

#[test]
fn sparse_sampling_never_allocates_from_length_or_cap() {
    let mut policy = Policy::new(Max, usize::MAX, Target::Threshold(150));
    policy.seed = Some(0);
    let mut seen = HashSet::new();
    let result = policy
        .search(usize::MAX, |t| {
            assert!(t < usize::MAX && seen.insert(t));
            Ok(if seen.len() == 1024 { 150 } else { 149 })
        })
        .unwrap();
    assert_eq!(result.calls, 1024);
    assert_eq!(result.best.count, 150);
}

#[test]
fn calibration_is_portable_and_a_miss_on_a_new_row_is_possible() {
    for direction in [Min, Max] {
        let mut row = [0; 257];
        row[125] = 5;
        let rule = calibrate(direction, &[row], 2, 0.95).unwrap();
        let policy = rule.policy();
        assert_eq!(policy, Policy::new(direction, 2, Target::Threshold(125)));
        let (hit, _) = run(policy, &[125; 8]);
        assert_eq!(hit.calls, 1);
        let (miss, _) = run(policy, &[direction.score(10); 8]);
        assert_eq!(miss.calls, 2);
        assert_eq!(miss.threshold_hit, Some(false));
        assert_eq!(miss.claim, Claim::Empirical);
    }
}

#[test]
fn bounded_search_has_no_uniform_probes() {
    let target = Target::Bounded {
        max_change: 1,
        gap: 1,
    };
    for direction in [Min, Max] {
        let policy = Policy::new(direction, 20, target);
        let (report, _) = run(policy, &[122, 123, 124, 125, 126, 127, 128]);
        assert_eq!(report.uniform_calls, 0);
        assert_eq!(report.seed, None);
        assert_eq!(report.stop, StopReason::GapCertified);
        assert!(matches!(report.claim, Claim::Deterministic { gap: 0..=1 }));
    }
}

#[test]
fn invalid_inputs_fail_before_reading_and_read_failures_abort() {
    let invalid = |len, cap, target| {
        let policy = Policy::new(Max, cap, target);
        assert!(policy.search(len, |_| panic!("unexpected read")).is_err());
    };
    invalid(0, 1, Target::Best);
    invalid(1, 0, Target::Best);
    invalid(1, 1, Target::Threshold(257));
    invalid(
        1,
        1,
        Target::Bounded {
            max_change: 257,
            gap: 0,
        },
    );
    invalid(
        1,
        1,
        Target::Bounded {
            max_change: 0,
            gap: 257,
        },
    );
    assert!(rank_budget(0, 1.0, 1.0).is_err());
    for bad in [0.0, -1.0, 1.01, f64::NAN, f64::INFINITY] {
        invalid(
            10,
            10,
            Target::Rank {
                fraction: bad,
                confidence: 0.9,
            },
        );
        invalid(
            10,
            10,
            Target::Rank {
                fraction: 0.1,
                confidence: bad,
            },
        );
    }
    for target in [
        Target::Best,
        Target::Bounded {
            max_change: 1,
            gap: 0,
        },
    ] {
        let policy = Policy::new(Min, 10, target);
        let mut calls = 0;
        assert!(policy
            .search(10, |_| {
                calls += 1;
                Ok(257)
            })
            .is_err());
        assert_eq!(calls, 1);
        let failed = policy.search(10, |_| Err("device offline".into()));
        assert_eq!(failed.unwrap_err(), "device offline");
    }
}

#[test]
fn histogram_reads_in_order_and_rejects_invalid_recordings() {
    let mut samples = [256, 0, 128, 256].into_iter().enumerate();
    let bins = histogram(samples.len(), |t| {
        let (index, count) = samples.next().unwrap();
        assert_eq!(t, index);
        Ok(count)
    })
    .unwrap();
    assert_eq!(bins.iter().sum::<usize>(), 4);
    assert_eq!((bins[0], bins[128], bins[256]), (1, 1, 2));
    assert!(histogram(0, |_| unreachable!()).is_err());
    assert!(histogram(1, |_| Ok(257)).is_err());
    assert_eq!(
        histogram(2, |_| Err("offline".into())).unwrap_err(),
        "offline"
    );
}

#[path = "refinement_tests.rs"]
mod refinement;
