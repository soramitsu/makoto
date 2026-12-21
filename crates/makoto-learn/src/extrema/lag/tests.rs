use super::*;

#[test]
fn a_low_scoring_marker_predicts_an_extreme_eight_ticks_later() {
    for direction in [Direction::Max, Direction::Min] {
        let marker = direction.score(80);
        let extreme = direction.score(200);
        let mut training = vec![128; 100];
        training[3] = marker;
        training[11] = extreme;
        let model = LagModel::fit(direction, &[&training, &training.repeat(20)]).unwrap();
        let mut pilot = Policy::new(direction, 3, Target::Best);
        pilot.seed = Some(1234);
        let mut times = Vec::new();
        pilot
            .search(10000, |t| {
                times.push(t);
                Ok(128)
            })
            .unwrap();
        let source = times[0];
        let target = source + 8;
        assert!(target < 10000 && !times.contains(&target));
        let mut observed = Vec::new();
        let best = model
            .search(10000, 4, Some(1234), |t| {
                observed.push(t);
                Ok(if t == source {
                    marker
                } else if t == target {
                    extreme
                } else {
                    128
                })
            })
            .unwrap();
        times.push(target);
        assert_eq!(observed, times);
        assert_eq!(
            best.best,
            Observation {
                time: target,
                count: extreme
            }
        );
        assert_eq!(best.uniform_calls, 3);
    }
}

#[test]
fn no_duplicate_or_hidden_calls_even_near_exhaustion() {
    for direction in [Direction::Max, Direction::Min] {
        let model = LagModel::fit(direction, &[&[128; 100]]).unwrap();
        for len in 1..40 {
            for cap in [1, 7, 21, 40] {
                let mut seen = HashSet::new();
                let mut best = None;
                let result = model
                    .search(len, cap, Some(7), |t| {
                        assert!(t < len && seen.insert(t));
                        let count = 100 + (t % 5) as u16;
                        if best.is_none_or(|(_, c)| direction.score(c) < direction.score(count)) {
                            best = Some((t, count));
                        }
                        Ok(count)
                    })
                    .unwrap();
                assert_eq!(seen.len(), cap.min(len));
                assert_eq!(Some((result.best.time, result.best.count)), best);
                assert_eq!(result.calls, seen.len());
                assert_eq!(result.uniform_calls, seen.len() - seen.len() / 4);
                if cap >= len {
                    assert_eq!(result.claim, Claim::Deterministic { gap: 0 });
                } else {
                    assert_eq!(result.claim, Claim::Empirical);
                }
            }
        }
    }
}

#[test]
fn invalid_inputs_and_physical_limit_are_handled_in_both_phases() {
    assert!(LagModel::fit(Direction::Min, &[]).is_err());
    assert!(LagModel::fit(Direction::Max, &[&[]]).is_err());
    assert!(LagModel::fit(Direction::Max, &[&[257]]).is_err());
    let model = LagModel::fit(Direction::Max, &[&[100; 20]]).unwrap();
    assert!(model.search(0, 8, None, |_| panic!()).is_err());
    assert!(model.search(10, 0, None, |_| panic!()).is_err());
    for stop in [1, 7] {
        for value in [Ok(256), Ok(257), Err("device".to_owned())] {
            let mut calls = 0;
            let result = model.search(20, 8, None, |_| {
                calls += 1;
                if calls == stop {
                    value.clone()
                } else {
                    Ok(128)
                }
            });
            assert_eq!(calls, stop);
            if value == Ok(256) {
                let r = result.unwrap();
                assert_eq!(r.calls, stop);
                assert_eq!(r.uniform_calls, stop.min(6));
                assert_eq!(r.stop, StopReason::PhysicalLimit);
                assert_eq!(r.claim, Claim::Deterministic { gap: 0 });
            } else {
                assert!(result.is_err());
            }
        }
    }
    assert_eq!(
        model
            .search(usize::MAX, usize::MAX, None, |_| Ok(256))
            .unwrap()
            .calls,
        1
    );
}
