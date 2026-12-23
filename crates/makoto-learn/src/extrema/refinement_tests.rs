use super::*;

fn refined(policy: Policy, uniform: usize, row: &[u16]) -> (Report, Vec<usize>) {
    let mut times = Vec::new();
    let report = policy
        .search_refined(row.len(), uniform, |t| {
            times.push(t);
            Ok(row[t])
        })
        .unwrap();
    assert_eq!(report.calls, times.len());
    assert!(report.calls <= policy.budget);
    assert_eq!(times.iter().collect::<HashSet<_>>().len(), times.len());
    let winner = times
        .iter()
        .min_by_key(|&&t| MAX_COUNT - policy.direction.score(row[t]))
        .unwrap();
    assert_eq!(
        report.best,
        Observation {
            time: *winner,
            count: row[*winner]
        }
    );
    (report, times)
}

#[test]
fn same_seed_preserves_the_uniform_prefix_then_follows_the_best_open_edge() {
    let row = [100, 101, 103, 100, 99, 99, 103, 100, 103];
    for direction in [Min, Max] {
        for seed in [0, 11, u64::MAX] {
            let mut policy = Policy::new(direction, usize::MAX, Target::Best);
            policy.seed = Some(seed);
            let (baseline, order) = run(policy, &row);
            for uniform in 1..=row.len() {
                let (report, trace) = refined(policy, uniform, &row);
                assert_eq!(&trace[..uniform], &order[..uniform]);
                assert_eq!(report.uniform_calls, uniform);
                assert_eq!(report.stop, StopReason::Exhausted);
                assert_eq!(report.claim, baseline.claim);
                for i in uniform..row.len() {
                    let seen = &trace[..i];
                    let mut parents = seen.to_vec();
                    parents.sort_by_key(|&t| MAX_COUNT - direction.score(row[t]));
                    let next = parents
                        .into_iter()
                        .flat_map(|t| t.saturating_sub(1)..=(t + 1).min(row.len() - 1))
                        .find(|t| !seen.contains(t));
                    assert_eq!(next, Some(trace[i]));
                }
                for budget in 1..row.len() {
                    let (capped, prefix) = refined(Policy { budget, ..policy }, uniform, &row);
                    assert_eq!(prefix, trace[..budget]);
                    assert_eq!(capped.uniform_calls, budget.min(uniform));
                    assert_eq!(capped.stop, StopReason::BudgetReached);
                    assert_eq!(capped.claim, Claim::Empirical);
                }
            }
        }
    }
}

#[test]
fn only_uniform_calls_contribute_to_rank_confidence() {
    let row = [128; 1000];
    let mut policy = Policy::new(
        Max,
        400,
        Target::Rank {
            fraction: 0.01,
            confidence: 0.95,
        },
    );
    for uniform in [10, 299, 400] {
        let (report, trace) = refined(policy, uniform, &row);
        policy.seed = report.seed;
        assert_eq!(refined(policy, uniform, &row), (report, trace.clone()));
        let (baseline, prefix) = run(
            Policy {
                budget: uniform,
                ..policy
            },
            &row,
        );
        assert_eq!(prefix, trace[..report.uniform_calls]);
        assert_eq!(report.claim, baseline.claim);
        assert_eq!(report.best, baseline.best);
        assert_eq!(report.calls, 400);
        assert_eq!(report.uniform_calls, uniform.min(299));
        assert_eq!(report.stop, StopReason::BudgetReached);
    }
}

#[test]
fn inclusive_threshold_and_physical_limit_apply_during_both_phases() {
    for direction in [Max, Min] {
        let mut policy = Policy::new(direction, 10, Target::Threshold(direction.score(150)));
        policy.seed = Some(22);
        let mut row = [128; 20];
        let (miss, trace) = refined(policy, 4, &row);
        assert_eq!(miss.threshold_hit, Some(false));
        for i in [0, 3, 4, 9] {
            for (score, stop) in [
                (150, StopReason::ThresholdReached),
                (256, StopReason::PhysicalLimit),
            ] {
                row[trace[i]] = direction.score(score);
                let (hit, times) = refined(policy, 4, &row);
                assert_eq!(times, trace[..=i]);
                assert_eq!(hit.uniform_calls, 4.min(i + 1));
                assert_eq!(hit.stop, stop);
                assert_eq!(hit.threshold_hit, Some(true));
                if score == 256 {
                    assert_eq!(hit.claim, Claim::Deterministic { gap: 0 });
                }
                row[trace[i]] = 128;
            }
        }
    }
}

#[test]
fn invalid_refinement_and_late_read_errors_abort_without_extra_calls() {
    for (uniform, target) in [
        (0, Target::Best),
        (
            1,
            Target::Bounded {
                max_change: 1,
                gap: 0,
            },
        ),
        (1, Target::Threshold(257)),
    ] {
        let policy = Policy::new(Min, 10, target);
        assert!(policy
            .search_refined(10, uniform, |_| unreachable!())
            .is_err());
    }

    let policy = Policy::new(Min, usize::MAX, Target::Best);
    for bad in [Ok(257), Err("offline".to_string())] {
        let mut calls = 0;
        let error = policy
            .search_refined(usize::MAX, 2, |_| {
                calls += 1;
                if calls == 5 {
                    bad.clone()
                } else {
                    Ok(120)
                }
            })
            .unwrap_err();
        assert_eq!(calls, 5);
        assert!(error == "offline" || error.contains("257"));
    }
}
