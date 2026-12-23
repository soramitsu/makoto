use super::*;
use crate::extrema::{series::multiscale::RowModel, Claim, Direction::*, StopReason};
use std::collections::HashSet;

const MODES: [Mode; 3] = [Mode::Local, Mode::Coverage, Mode::Even];

#[test]
fn exact_budgets_even_at_boundaries_and_exhaustion() {
    for mode in MODES {
        for (budget, len) in [(1, 1), (2, 7), (12, 5), (19, 19), (33, 37), (64, 4097)] {
            for stride in [1, 16, 1024, 1 << (usize::BITS - 1)] {
                let search = Search::new(Min, budget, stride, mode).unwrap();
                let mut visits = Vec::new();
                let (steps, report) = search
                    .search(len, Some(25), |i| {
                        visits.push(i);
                        Ok((i, i as f64))
                    })
                    .unwrap();
                let cap = budget.min(len);
                let pilot = cap.div_ceil(4);
                assert_eq!((report.calls, report.uniform_calls), (cap, pilot));
                assert_eq!(visits.len(), cap);
                assert_eq!(visits.iter().collect::<HashSet<_>>().len(), cap);
                assert!(visits.iter().all(|&i| i < len));
                assert_eq!(
                    visits[..pilot],
                    uniform::times(len, 25).take(pilot).collect::<Vec<_>>()
                );
                assert_eq!(report.best.record, *visits.iter().min().unwrap());
                if budget >= len {
                    assert_eq!(report.stop, StopReason::Exhausted);
                    assert_eq!(report.best.value, 0.);
                } else {
                    assert_eq!(report.claim, Claim::Empirical);
                }
                assert!(steps.iter().all(|s| (pilot..cap).contains(&s.calls)
                    && s.next.is_power_of_two()
                    && s.next < s.current));
                assert!(steps
                    .windows(2)
                    .all(|w| w[0].calls <= w[1].calls && w[0].next == w[1].current));
                if let Some(last) = steps.last() {
                    assert_eq!(last.next, 1);
                }
            }
        }
    }
}

#[test]
fn refinement_values_change_the_decision_and_later_values_cannot() {
    // Exactly the same uniform prefix in all runs. Only the eight
    // observations taken at the initial coarse stride vary. Make them
    // worse than the pilot, keeping the priority order unchanged.
    let run = |coarse: f64, future: f64| {
        let mut indices = Vec::new();
        let (stages, _) = Search::new(Max, 64, 1024, Mode::Local)
            .unwrap()
            .search(8192, Some(1), |i| {
                let value = match indices.len() {
                    0..16 => 0.,
                    16..24 => coarse,
                    _ => future,
                };
                indices.push(i);
                Ok(((), value))
            })
            .unwrap();
        (indices, stages)
    };
    let (flat, baseline) = run(0., 0.);
    let (changed, actual) = run(-1., 0.);
    let (altered, later) = run(-1., 100.);
    assert_eq!(flat[..24], changed[..24]);
    assert_eq!(baseline[0].length, None);
    assert_eq!(baseline[0].next, 256);
    assert_eq!(actual[0].calls, 24);
    assert!(actual[0].length.is_some());
    assert_ne!(actual[0].next, baseline[0].next);
    assert_ne!(changed[24], flat[24]);
    assert_eq!(actual[0], later[0]);
    assert_eq!(changed[..25], altered[..25]);
}

#[test]
fn flat_projection_replays_fixed_with_exact_native_order() {
    for direction in [Min, Max] {
        let value = |i: usize| u128::MAX - i as u128;
        let mut online = Vec::new();
        let (steps, report) = Search::new(direction, 107, 256, Mode::Local)
            .unwrap()
            .search_by(
                2000,
                Some(15),
                |i| {
                    online.push(i);
                    Ok((i.to_string(), value(i)))
                },
                |v| v as f64,
            )
            .unwrap();
        let mut fixed = Vec::new();
        let control = RowModel::fixed_stride(direction, 107, 256)
            .unwrap()
            .search(2000, Some(15), |i| {
                fixed.push(i);
                Ok((i.to_string(), value(i)))
            })
            .unwrap();
        assert!(steps
            .iter()
            .all(|s| s.length.is_none() && s.next == s.nominal));
        assert_eq!(report, control);
        assert_eq!(online, fixed);
    }
}

#[test]
fn coverage_splits_widest_gaps_then_returns_to_the_winner() {
    let mut points = [(7, 0.), (3, 1.)];
    let mut gaps = Gaps::new(&mut points, 11);
    assert_eq!([gaps.split(), gaps.split(), gaps.split()], [1, 5, 9]);
    let run = |mode| {
        let mut visited = Vec::new();
        let (steps, _) = Search::new(Max, 64, 1024, mode)
            .unwrap()
            .search(8192, Some(5), |i| {
                visited.push(i);
                Ok(((), 1.))
            })
            .unwrap();
        (steps, visited)
    };
    let (steps, visited) = run(Mode::Coverage);
    let (control, even) = run(Mode::Even);
    assert_eq!(visited, even);
    assert!(control.is_empty());
    assert_eq!(
        steps.iter().map(|s| s.calls).collect::<Vec<_>>(),
        [24, 32, 40, 48, 56]
    );
    // Strides 1024 and 256 split gaps. Stride 64 visits neighbors.
    assert_eq!(visited[32], visited[0] - 64);
}

#[test]
fn window_uses_the_nearest_observations_and_actual_row_distances() {
    let mut x: Vec<_> = (0..60).map(|i| (i, (i as f64 / 3.).sin())).collect();
    let length = local_length(&mut x, 0).unwrap();
    assert!(length > 1.);
    for (i, v) in &mut x {
        if *i >= 24 {
            *v = f64::MAX;
        }
    }
    assert_eq!(local_length(&mut x, 0), Some(length));
    for (i, v) in &mut x {
        *i *= 4;
        *v = -*v;
    }
    assert_eq!(local_length(&mut x, 0), Some(4. * length));
    assert_eq!(local_length(&mut x[..7], 0), None);
}

#[test]
fn invalid_searches_and_failed_observations_stop_immediately() {
    assert!(Search::new(Max, 0, 16, Mode::Coverage).is_err());
    assert!(Search::new(Max, 64, 3, Mode::Coverage).is_err());
    let search = Search::new(Max, 64, 1024, Mode::Local).unwrap();
    assert!(search.search::<()>(0, None, |_| panic!()).is_err());
    let mut reads = 0;
    let failure = search.search(8192, Some(30), |_| {
        reads += 1;
        if reads == 27 {
            return Err("read failed".into());
        }
        Ok(((), 0.))
    });
    assert_eq!(failure.unwrap_err(), "read failed");
    assert_eq!(reads, 27);
    assert!(search
        .search_by(8192, None, |_| Ok(((), 5)), |_| f64::NAN)
        .is_err());
}

#[test]
fn empty_stages_cannot_adapt_from_the_pilot_alone() {
    let (steps, _) = Search::new(Max, 32, 8192, Mode::Local)
        .unwrap()
        .search(512, Some(15), |i| Ok(((), i as f64)))
        .unwrap();
    assert_eq!(steps[0].calls, 8);
    let mut start = 8;
    for step in steps {
        if step.calls == start {
            assert_eq!(step.length, None);
            assert_eq!(step.next, step.nominal);
        }
        start = step.calls;
    }
}
