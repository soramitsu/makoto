use crate::extrema::{Claim, CombinedModel, Direction, Observation, StopReason};
use std::collections::HashSet;

fn markers(direction: Direction) -> [u16; 200] {
    // The first marker predicts a tail reading at +8. Only that reading
    // predicts the winner at +16, since +24 is outside the lag family.
    let mut row = [128; 200];
    row[3] = direction.score(80);
    row[11] = direction.score(190);
    row[27] = direction.score(200);
    row
}

#[test]
fn regional_pilot_can_trigger_two_successive_learned_offsets() {
    for direction in [Direction::Max, Direction::Min] {
        let row = markers(direction);
        let model = CombinedModel::fit(direction, &[&row, &row.repeat(5)]).unwrap();
        let mut expected = Vec::new();
        let seed = Some(1234);
        let len = 10_000;
        model
            .region()
            .search(len, 6, seed, |t| {
                expected.push(t);
                Ok(128)
            })
            .unwrap();
        let source = expected[0];
        let target = source + 24;
        assert!(target < len && !expected.contains(&(source + 8)) && !expected.contains(&target));
        expected.extend([source + 8, target]);
        let mut observed = Vec::new();
        let result = model
            .search(len, 8, seed, |t| {
                observed.push(t);
                Ok(match t.checked_sub(source) {
                    Some(0) => row[3],
                    Some(8) => row[11],
                    Some(24) => row[27],
                    _ => 124, // Unseen bin, so this reading has no learned lift.
                })
            })
            .unwrap();
        assert_eq!(observed, expected);
        assert_eq!(
            result.best,
            Observation {
                time: target,
                count: row[27]
            }
        );
        assert_eq!((result.calls, result.uniform_calls), (8, 0));
        assert_eq!(result.claim, Claim::Empirical);
    }
}

#[test]
fn tiebreak_keeps_uniform_pilot_then_prefers_the_target_region() {
    let row = markers(Direction::Max);
    let model = CombinedModel::fit(Direction::Max, &[&row, &row.repeat(5)]).unwrap();
    let seed = Some(3);
    let len = 10_000;
    // All three pilot observations are the same marker. The first +8
    // proposal wins in LagModel, but only the last +8 is preferred.
    let mut plain = Vec::new();
    model
        .lag()
        .search(len, 4, seed, |t| {
            plain.push(t);
            Ok(row[3])
        })
        .unwrap();
    assert_eq!(plain[3], plain[0] + 8);
    assert_eq!(
        plain[..3]
            .iter()
            .map(|&t| model.region().prefers(t + 8, len))
            .collect::<Vec<_>>(),
        [false, false, true]
    );
    let mut guided = Vec::new();
    let report = model
        .search_tiebreak(len, 4, seed, |t| {
            guided.push(t);
            Ok(row[3])
        })
        .unwrap();
    assert_eq!(&guided[..3], &plain[..3]);
    assert_eq!(guided[3], plain[2] + 8);
    assert_eq!((report.calls, report.uniform_calls), (4, 3));
}

#[test]
fn one_budget_and_replay_seed_cover_both_phases() {
    let model = CombinedModel::fit(Direction::Max, &[&[128; 100], &[128; 120]]).unwrap();
    for (len, budget) in [(19, 3), (19, 11), (19, 18), (19, 30), (usize::MAX, 11)] {
        let mut seen = HashSet::new();
        let mut times = Vec::new();
        let result = model
            .search(len, budget, None, |t| {
                assert!(t < len && seen.insert(t));
                times.push(t);
                Ok(128)
            })
            .unwrap();
        assert_eq!(times.len(), len.min(budget));
        assert_eq!((result.calls, result.uniform_calls), (times.len(), 0));
        assert_eq!(result.best.time, times[0]);
        if budget >= len {
            assert_eq!(result.stop, StopReason::Exhausted);
            assert_eq!(result.claim, Claim::Deterministic { gap: 0 });
        } else {
            assert_eq!(result.stop, StopReason::BudgetReached);
            assert_eq!(result.claim, Claim::Empirical);
        }
        assert!(result.seed.is_some());
        let mut replay = Vec::new();
        let again = model
            .search(len, budget, result.seed, |t| {
                replay.push(t);
                Ok(128)
            })
            .unwrap();
        assert_eq!(replay, times);
        assert_eq!(again, result);
    }
}

#[test]
fn errors_and_physical_limits_stop_at_the_phase_boundary() {
    assert!(CombinedModel::fit(Direction::Min, &[&[128]]).is_err());
    assert!(CombinedModel::fit(Direction::Min, &[&[128], &[257]]).is_err());
    let model = CombinedModel::fit(Direction::Min, &[&[128], &[129]]).unwrap();
    assert!(model.search(0, 8, None, |_| panic!()).is_err());
    assert!(model.search(20, 0, None, |_| panic!()).is_err());
    // Last regional draw, then first lag draw.
    for stop in [6, 7] {
        for value in [Ok(0), Ok(257), Err("device".to_owned())] {
            let mut calls = 0;
            let result = model.search(20, 8, Some(42), |_| {
                calls += 1;
                if calls == stop {
                    value.clone()
                } else {
                    Ok(128)
                }
            });
            assert_eq!(calls, stop);
            match value {
                Ok(0) => {
                    let report = result.unwrap();
                    assert_eq!((report.calls, report.uniform_calls), (stop, 0));
                    assert_eq!(report.stop, StopReason::PhysicalLimit);
                    assert_eq!(report.claim, Claim::Deterministic { gap: 0 });
                    assert_eq!(report.best.count, 0);
                }
                Ok(_) => assert!(result.is_err()),
                Err(error) => assert_eq!(result.unwrap_err(), error),
            }
        }
    }
}
