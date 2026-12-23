use super::*;
use crate::extrema::{Claim, Direction::*, StopReason};
use std::collections::HashSet;

#[test]
fn every_stride_reaches_exhaustion_even_in_short_or_disconnected_rows() {
    for direction in [Min, Max] {
        for len in [1, 2, 6, 15, 32, 37] {
            for hz in [1, 50, 200, u32::MAX] {
                for budget in [1, 3, 9, 16, 38] {
                    let model = Model::fixed(direction, budget).unwrap();
                    let mut visited = HashSet::new();
                    let report = model
                        .search(len, hz, Some(55), |i| {
                            assert!(i < len && visited.insert(i));
                            Ok((i, u128::MAX - i as u128))
                        })
                        .unwrap();
                    let cap = budget.min(len);
                    assert_eq!(
                        (visited.len(), report.calls, report.uniform_calls),
                        (cap, cap, cap.div_ceil(4))
                    );
                    let winner = match direction {
                        Max => visited.iter().min(),
                        Min => visited.iter().max(),
                    }
                    .unwrap();
                    assert_eq!(report.best.record, *winner);
                    assert_eq!(report.best.index, *winner);
                    if cap == len {
                        assert_eq!(report.stop, StopReason::Exhausted);
                        assert_eq!(report.claim, Claim::Deterministic { gap: 0 });
                    } else {
                        assert_eq!(report.stop, StopReason::BudgetReached);
                        assert_eq!(report.claim, Claim::Empirical);
                    }
                }
            }
        }
    }
}

#[test]
fn time_stride_scales_with_rate_and_returns_to_the_best_observation() {
    let model = Model::fixed(Max, 16).unwrap();
    let trace = |hz, seed| {
        let mut times = Vec::new();
        model
            .search(4096, hz, Some(seed), |i| {
                times.push(i);
                Ok(((), usize::MAX - times.len()))
            })
            .unwrap();
        times
    };
    // Arrange for a known first, winning pilot with a clear neighborhood.
    let seed = (0..100)
        .find(|&seed| {
            let t = trace(200, seed);
            t[0] > 32 && t[0] < 4064 && t[1..4].iter().all(|&j| t[0].abs_diff(j) > 32)
        })
        .unwrap();
    let fast = trace(200, seed);
    let slow = trace(50, seed);
    assert_eq!(&fast[..4], &slow[..4]);
    assert_eq!(&fast[4..6], &[fast[0] - 16, fast[0] + 16]);
    assert_eq!(fast[8], fast[0] - 4);
    assert_eq!(fast[12], fast[0] - 1);
    assert_eq!(slow[4], slow[0] - 4);
    assert_eq!(slow[10], slow[0] - 1);
    assert_eq!(fast, trace(200, seed));
}

#[test]
fn tuning_has_equal_group_weights_and_can_select_a_new_stride() {
    let a = [0., 2., 6., 1., 10., 3., 1., 2., 9., 0., 0., 1.];
    let b = [0., 1., 0., 2., 3., 0., 0., 2., 4., 1., 0., 1.];
    let measure =
        |traces: &[(u32, &[f64])]| TrainingGroup::measure(Max, 6, traces, &[0, 1, 2, 3]).unwrap();
    let first = measure(&[(200, &a)]);
    let second = measure(&[(50, &b)]);
    let repeated = measure(&[(50, &b), (50, &b)]);
    assert_eq!(second.losses, repeated.losses);
    assert_eq!(
        Model::fit(&[&first, &second]),
        Model::fit(&[&first, &repeated])
    );
    // Exercise selection independently of the random draws in measure().
    let mut scores = first;
    scores.losses.fill(0.8);
    scores.losses[1] = 0.2;
    scores.losses[PILOTS.len() + 2] = 0.05;
    assert_eq!(
        Model::fit_refined(&[&scores]).unwrap(),
        Model::candidate(Max, 6, 1)
    );
    assert_eq!(
        Model::fit(&[&scores]).unwrap(),
        Model::candidate(Max, 6, PILOTS.len() + 2)
    );
    assert_eq!(Model::fit(&[&scores]).unwrap().direction, Max);
}

#[test]
fn constant_data_falls_back_to_original_refinement_and_extreme_ranges_are_finite() {
    let group = TrainingGroup::measure(Min, 8, &[(50, &[1.; 32])], &[0]).unwrap();
    let model = Model::fit(&[&group]).unwrap();
    assert_eq!((model.pilot_eighths(), model.start_ms()), (6, 0));
    let mut plan = Plan::new(Min, 8, Goal::Best);
    plan.strategy = Strategy::Refined { uniform_budget: 6 };
    plan.seed = Some(42);
    let expected = plan.search(32, |i| Ok((i, i))).unwrap();
    assert_eq!(
        model.search(32, 200, Some(42), |i| Ok((i, i))).unwrap(),
        expected
    );
    let group = TrainingGroup::measure(Max, 2, &[(50, &[-f64::MAX, 0., f64::MAX])], &[7]).unwrap();
    assert!(group.losses.iter().all(|v| (0.0..=1.0).contains(v)));
}

#[test]
fn invalid_training_and_search_inputs_fail() {
    let values: &[(u32, &[f64])] = &[(10, &[0., 1.])];
    for invalid in [
        &[(0, &[1.][..])][..],
        &[(1, &[][..])],
        &[(1, &[f64::NAN][..])],
        &[],
    ] {
        assert!(TrainingGroup::measure(Min, 1, invalid, &[42]).is_err());
    }
    assert!(TrainingGroup::measure(Min, 0, values, &[42]).is_err());
    assert!(TrainingGroup::measure(Min, 1, values, &[]).is_err());
    let fit = |d, b| TrainingGroup::measure(d, b, values, &[1]).unwrap();
    assert!(Model::fit(&[]).is_err());
    assert!(Model::fit(&[&fit(Min, 1), &fit(Max, 1)]).is_err());
    assert!(Model::fit(&[&fit(Min, 1), &fit(Min, 2)]).is_err());
    assert!(Model::fixed(Max, 0).is_err());
    let model = Model::fixed(Max, 2).unwrap();
    for (len, hz) in [(0, 50), (5, 0)] {
        assert!(model
            .search::<(), i16>(len, hz, None, |_| panic!("unexpected read"))
            .is_err());
    }
    assert!(model
        .search(5, 50, None, |_| Ok(((), f64::INFINITY)))
        .is_err());
    assert_eq!(
        model
            .search::<(), u8>(5, 50, None, |_| Err("read failed".into()))
            .unwrap_err(),
        "read failed"
    );
}

#[test]
fn row_grid_and_time_grid_cannot_be_mixed() {
    let x = [1.0, 3.0, 5.0, 2.0];
    let rows = TrainingGroup::measure_rows(Max, 2, &[&x], &[1]).unwrap();
    let time = TrainingGroup::measure(Max, 2, &[(160, &x)], &[1]).unwrap();
    assert!(Model::fit(&[&rows]).is_err());
    assert!(RowModel::fit(&[&time]).is_err());
    assert!(Model::fit_refined(&[&time, &rows]).is_err());
    assert!(RowModel::fit_refined(&[&rows, &time]).is_err());
    assert!(TrainingGroup::measure_rows(Max, 2, &[], &[1]).is_err());
    assert!(TrainingGroup::measure_rows(Max, 2, &[&[f64::NAN]], &[1]).is_err());
}

#[test]
fn row_search_reproduces_training_losses_and_preserves_selected_records() {
    let values: Vec<_> = (0..233).map(|i| ((i * i + 5 * i) % 97) as f64).collect();
    let seeds = [27, 28, 29];
    for direction in [Min, Max] {
        let group = TrainingGroup::measure_rows(direction, 31, &[&values], &seeds).unwrap();
        let low = values.iter().copied().fold(f64::INFINITY, f64::min);
        let high = values.iter().copied().fold(f64::NEG_INFINITY, f64::max);
        let optimum = match direction {
            Min => low,
            Max => high,
        };
        let model = RowModel::fit(&[&group]).unwrap();
        let mut total = 0.0;
        for seed in seeds {
            let mut seen = HashSet::new();
            let result = model
                .search(values.len(), Some(seed), |i| {
                    assert!(seen.insert(i));
                    // Timestamps are metadata and need not be equally spaced.
                    Ok((i * i, values[i]))
                })
                .unwrap();
            assert_eq!(seen.len(), 31);
            assert_eq!(result.best.record, result.best.index.pow(2));
            assert_eq!(result.best.value, values[result.best.index]);
            total += (result.best.value - optimum).abs() / (high - low);
        }
        assert_eq!(
            total / seeds.len() as f64,
            group.losses.iter().copied().fold(f64::INFINITY, f64::min)
        );
        assert_eq!(RowModel::fit_refined(&[&group]).unwrap().start_rows(), 1);
    }
}

#[test]
fn wider_grids_preserve_the_original_losses_and_fit_nested_limits() {
    let x: Vec<_> = (0..5000).map(|i| (i * 17 % 149) as f64).collect();
    let original = TrainingGroup::measure_rows(Max, 32, &[&x], &[7, 8]).unwrap();
    let mut wide = TrainingGroup::measure_rows_up_to(Max, 32, &[&x], &[7, 8], 2048).unwrap();
    assert_eq!(original.losses, wide.losses[..original.losses.len()]);
    assert_eq!(
        RowModel::fit(&[&original]),
        RowModel::fit_up_to(&[&wide], 64)
    );
    assert!(RowModel::fit(&[&original, &wide]).is_err());
    assert!(TrainingGroup::mean(&[&original, &wide]).is_err());
    assert!(RowModel::fit_up_to(&[&wide], 4096).is_err());
    for stride in [0, 3, 127] {
        assert!(RowModel::fixed_stride(Max, 32, stride).is_err());
        assert!(RowModel::fit_up_to(&[&wide], stride).is_err());
        assert!(TrainingGroup::measure_rows_up_to(Max, 32, &[&x], &[7], stride).is_err());
    }

    // Force the widest candidate to win only when it is eligible.
    wide.losses.fill(1.0);
    wide.losses[7 * PILOTS.len() + 1] = 0.5;
    wide.losses[11 * PILOTS.len() + 2] = 0.25;
    let fit = |limit| RowModel::fit_up_to(&[&wide], limit).unwrap();
    assert_eq!(fit(64).start_rows(), 1);
    assert_eq!(fit(1024).start_rows(), 128);
    assert_eq!(fit(2048), RowModel::fixed_stride(Max, 32, 2048).unwrap());
    assert_eq!(fit(2048), RowModel::fit(&[&wide]).unwrap());
}

#[test]
fn large_starting_strides_reach_adjacent_rows_without_repeated_reads() {
    for stride in [128, 2048, 1 << (usize::BITS - 1)] {
        let model = RowModel::fixed_stride(Min, 64, stride).unwrap();
        assert_eq!(model.start_rows(), stride);
        for len in [23, 10_000] {
            let mut seen = HashSet::new();
            let report = model
                .search(len, Some(13), |i| {
                    assert!(i < len && seen.insert(i));
                    Ok(((), i))
                })
                .unwrap();
            assert_eq!(seen.len(), len.min(64));
            assert_eq!(report.uniform_calls, len.min(64).div_ceil(4));
            assert_eq!(report.best.value, *seen.iter().min().unwrap());
            if len <= 64 {
                assert_eq!(report.stop, StopReason::Exhausted);
            }
        }
    }
}

#[test]
fn equivalent_rows_and_time_strides_have_the_same_probe_order() {
    let x: Vec<_> = (0..700).map(|i| ((i * 83) % 47) as f64).collect();
    // At 200 Hz the time candidates map exactly to 1, 2, 4, ..., 64 rows.
    let rows = TrainingGroup::measure_rows(Min, 64, &[&x], &[0, 1]).unwrap();
    let time = TrainingGroup::measure(Min, 64, &[(200, &x)], &[0, 1]).unwrap();
    assert_eq!(rows.losses, time.losses);
    let row_model = RowModel::fixed(Min, 64).unwrap();
    assert_eq!((row_model.pilot_eighths(), row_model.start_rows()), (2, 16));
    let mut row_times = Vec::new();
    let a = row_model
        .search(x.len(), Some(12), |i| {
            row_times.push(i);
            Ok(((), x[i]))
        })
        .unwrap();
    let mut time_indices = Vec::new();
    let b = Model::fixed(Min, 64)
        .unwrap()
        .search(x.len(), 200, Some(12), |i| {
            time_indices.push(i);
            Ok(((), x[i]))
        })
        .unwrap();
    assert_eq!(a, b);
    assert_eq!(row_times, time_indices);
}

#[test]
fn equal_domain_weights_can_change_the_winning_schedule() {
    // Three groups prefer a 1-row stride. A single group in a second
    // domain prefers 2 rows strongly enough to win with equal domain weights.
    let mut a = TrainingGroup::measure_rows(Max, 8, &[&[0.; 10]], &[1]).unwrap();
    a.losses.fill(1.0);
    a.losses[0] = 0.0;
    a.losses[PILOTS.len()] = 0.25;
    let mut b = a.clone();
    b.losses[0] = 0.5;
    b.losses[PILOTS.len()] = 0.0;
    let pooled = RowModel::fit(&[&a, &a, &a, &b]).unwrap();
    let stars = TrainingGroup::mean(&[&a, &a, &a]).unwrap();
    let events = TrainingGroup::mean(&[&b]).unwrap();
    let balanced = RowModel::fit(&[&stars, &events]).unwrap();
    assert_eq!(pooled.start_rows(), 1);
    assert_eq!(balanced.start_rows(), 2);
    let avg = TrainingGroup::mean(&[&stars, &events]).unwrap();
    assert_eq!(avg.losses[0], 0.25);
    assert_eq!(avg.losses[PILOTS.len()], 0.125);
}

#[test]
fn averaging_rejects_mixed_training_objectives() {
    let rows = |d, b| TrainingGroup::measure_rows(d, b, &[&[1.0, 2.0]], &[1]).unwrap();
    let time = TrainingGroup::measure(Min, 1, &[(160, &[1.0, 2.0])], &[1]).unwrap();
    assert!(TrainingGroup::mean(&[]).is_err());
    assert!(TrainingGroup::mean(&[&rows(Min, 1), &time]).is_err());
    assert!(TrainingGroup::mean(&[&rows(Min, 1), &rows(Max, 1)]).is_err());
    assert!(TrainingGroup::mean(&[&rows(Min, 1), &rows(Min, 2)]).is_err());
    let timed = TrainingGroup::mean(&[&time]).unwrap();
    assert_eq!(Model::fit(&[&timed]), Model::fit(&[&time]));
}
