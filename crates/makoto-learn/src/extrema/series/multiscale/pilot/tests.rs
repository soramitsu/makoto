use super::super::RowModel;
use super::*;
use crate::extrema::{Direction::*, StopReason};
use std::collections::HashSet;

fn wave() -> Vec<f64> {
    (0..4096)
        .map(|i| ((i * 11 % 173) as f64 - 90.).abs())
        .collect()
}

#[test]
fn different_prefixes_change_stride_before_any_refinement_read() {
    // Two equally weighted training examples with opposite costs. The
    // winner/runner-up gap is the only varying feature.
    let mut g = Group::empty(Max, 16);
    g.x[0] = 0.5;
    g.xx[0][0] = 0.5;
    g.y.fill(1.);
    g.y[0] = 0.5;
    g.y[1] = 0.5;
    g.xy[0].fill(0.5);
    g.xy[0][1] = 0.;
    let model = Model::fit(&[&g]).unwrap();
    assert_eq!(model.static_stride(), 16);
    assert!((model.slopes[0][0] - 1.0 / 3.0).abs() < 1e-12);
    let choose = |samples: [f64; 4], unseen: f64| {
        let mut i = 0;
        let (stride, _) = model
            .search(4096, Some(9), |_| {
                let v = samples.get(i).copied().unwrap_or(unseen);
                i += 1;
                Ok(((), v))
            })
            .unwrap();
        stride
    };
    assert_eq!(choose([1., 1., 0., 0.], 1000.), 16);
    assert_eq!(choose([1., 0., 0., 0.], 1000.), 32);
    assert_eq!(choose([1., 0., 0., 0.], -1000.), 32);
}

#[test]
fn selected_stride_replays_the_entire_fixed_search_including_the_prefix() {
    let x = wave();
    for direction in [Min, Max] {
        for budget in [1, 2, 9, 64, 107] {
            let g = Group::measure(direction, budget, &[&x], &[29, 30]).unwrap();
            let model = Model::fit(&[&g]).unwrap();
            for len in [1, 5, x.len()] {
                let mut visited = Vec::new();
                let (stride, report) = model
                    .search(len, Some(4), |i| {
                        visited.push(i);
                        Ok((i + 1, x[i]))
                    })
                    .unwrap();
                assert_eq!(report.uniform_calls, budget.min(len).div_ceil(4));
                assert_eq!(report.calls, budget.min(len));
                assert_eq!(visited.iter().collect::<HashSet<_>>().len(), report.calls);
                if len <= budget {
                    assert_eq!(report.stop, StopReason::Exhausted);
                }
                let mut fixed = Vec::new();
                let replay = RowModel::fixed_stride(direction, budget, stride)
                    .unwrap()
                    .search(len, report.seed, |i| {
                        fixed.push(i);
                        Ok((i + 1, x[i]))
                    })
                    .unwrap();
                assert_eq!(fixed, visited);
                assert_eq!(report, replay);
            }
        }
    }
}

#[test]
fn pilot_projection_preserves_native_order_and_only_sees_uniform_values() {
    let g = Group::measure(Max, 32, &[&wave()], &[3, 4]).unwrap();
    let model = Model::fit(&[&g]).unwrap();
    let mut projections = 0;
    let mut best = 0;
    let (_, report) = model
        .search_by(
            4096,
            Some(10),
            |i| {
                best = best.max(i);
                Ok((i.to_string(), u128::MAX - 4096 + i as u128))
            },
            |v| {
                projections += 1;
                v as f64 // The projected values all tie.
            },
        )
        .unwrap();
    assert_eq!(projections, 8);
    assert_eq!(report.best.index, best);
    assert_eq!(report.best.record, best.to_string());
    assert_eq!(report.best.value, u128::MAX - 4096 + best as u128);
}

#[test]
fn matched_losses_and_equal_domain_weights() {
    let x = wave();
    for sampling in [Sampling::Uniform, Sampling::Paired, Sampling::Sparse] {
        check_losses(&x, sampling);
    }
}

fn check_losses(x: &[f64], sampling: Sampling) {
    let seeds = [1, 2, 3, 4];
    let group = Group::measure_with(Max, 64, &[x], &seeds, sampling).unwrap();
    let doubled = Group::measure_with(Max, 64, &[x, x], &seeds, sampling).unwrap();
    for (s, stride) in STRIDES.iter().enumerate() {
        let loss = seeds
            .iter()
            .map(|&seed| {
                let report = sampling
                    .search_fixed(Max, 64, *stride, x.len(), Some(seed), |i| Ok(((), x[i])))
                    .unwrap();
                (90. - report.best.value) / 90.
            })
            .sum::<f64>()
            / seeds.len() as f64;
        assert!((loss - group.y[s]).abs() < 1e-12);
        assert!((loss - doubled.y[s]).abs() < 1e-12);
    }
    let constant = Group::measure_with(Max, 64, &[&[1.; 100]], &seeds, sampling).unwrap();
    let domain = Group::mean(&[&group, &group, &group]).unwrap();
    let pooled = Model::fit(&[&domain, &constant]).unwrap();
    for (loss, original) in pooled.intercept.iter().zip(group.y) {
        assert!((loss - original / 2.).abs() < 1e-12);
    }
}

#[test]
fn features_tolerate_extreme_units_and_follow_the_target_direction() {
    let prefix = [(0, 0.), (2, 4.), (6, 1.), (7, -2.)];
    let features = |p: &mut [(usize, f64)], len, direction| {
        describe(p, len, direction, Predictors::Basic, Sampling::Uniform).0
    };
    let expected = features(&mut prefix.clone(), 8, Max);
    assert_eq!(
        expected,
        features(&mut prefix.map(|(i, v)| (i, 16. - v * 2.)), 8, Min)
    );
    let values = [-f64::MAX, f64::MAX, 0., 1., 2., 0., -1., -2.];
    assert!(features(&mut [(0, values[0]), (1, values[1])], 8, Min)
        .iter()
        .all(|v| v.is_finite()));
    let g = Group::measure(Min, 5, &[&values], &[1, 2, 3]).unwrap();
    assert!(Model::fit(&[&g])
        .unwrap()
        .slopes
        .iter()
        .flatten()
        .all(|x| x.is_finite()));
}

#[test]
fn invalid_settings_and_failed_reads_are_rejected() {
    let x = &[1., 2., 3.];
    assert!(Group::measure(Max, 0, &[x], &[1]).is_err());
    assert!(Group::measure(Max, 2, &[x], &[]).is_err());
    assert!(Group::measure(Max, 2, &[], &[1]).is_err());
    assert!(Group::measure(Max, 2, &[&[]], &[1]).is_err());
    assert!(Group::measure(Max, 2, &[&[f64::NAN]], &[1]).is_err());
    let g = Group::measure(Max, 2, &[x], &[1]).unwrap();
    assert!(Model::fit(&[]).is_err());
    assert!(Model::fit(&[&g, &Group::empty(Min, 2)]).is_err());
    assert!(Group::mean(&[&g, &Group::empty(Max, 3)]).is_err());
    let model = Model::fit(&[&g]).unwrap();
    assert!(model
        .search::<()>(0, None, |_| panic!("unexpected read"))
        .is_err());
    assert_eq!(
        model
            .search::<()>(12, None, |_| Err("bad sensor".into()))
            .unwrap_err(),
        "bad sensor"
    );
    assert!(model.search(12, None, |_| Ok(((), f64::INFINITY))).is_err());
    let mut calls = 0;
    assert!(model
        .search_by(
            12,
            None,
            |_| {
                calls += 1;
                Ok(((), 1))
            },
            |_| f64::NAN
        )
        .is_err());
    assert_eq!(calls, 1);
}

#[test]
fn lag_estimate_uses_actual_distances_and_only_the_local_window() {
    let mut pilot: Vec<_> = (0..16).map(|i| (i, (i % 2) as f64)).collect();
    let lag = confidence::local_length(&pilot, 0).unwrap();
    // Seven adjacent pairs have semivariance 1/2, sample variance is 2/7.
    assert!((lag - (1. - (-1f64).exp()) * 4. / 7.).abs() < 1e-12);
    for p in &mut pilot[8..] {
        p.1 = 0.;
    }
    assert_eq!(confidence::local_length(&pilot, 0), Some(lag));
    assert_eq!(confidence::local_length(&pilot, 15), None);
    assert_eq!(confidence::local_length(&pilot[..7], 0), None);
    for (i, v) in &mut pilot {
        *i *= 4;
        *v = 1. - *v;
    }
    assert_eq!(confidence::local_length(&pilot, 0), Some(4. * lag));
    let smooth: Vec<_> = (0..8).map(|i| (i, i as f64 / 7.)).collect();
    assert!(confidence::local_length(&smooth, 7).unwrap() > lag);
    let irregular = [
        (0, 0.),
        (2, 0.5),
        (5, 0.),
        (9, 1.),
        (20, 0.1),
        (33, 0.),
        (44, 0.2),
        (78, 0.),
    ];
    let (_, normal) = describe(
        &mut irregular.clone(),
        80,
        Max,
        Predictors::Correlation,
        Sampling::Uniform,
    );
    let (_, reversed) = describe(
        &mut irregular.map(|(i, v)| (i, -v * 2.)),
        80,
        Min,
        Predictors::Correlation,
        Sampling::Uniform,
    );
    assert!(normal.is_some());
    assert_eq!(normal, reversed);
}

#[test]
fn jackknife_blocks_an_unstable_gain_and_keeps_a_stable_one() {
    // The static means favor 16 in both groups. Only group A has a
    // strong interaction between the winner's gap and the preferred stride.
    let mut a = Group::empty(Max, 64);
    a.x[0] = 0.5;
    a.xx[0][0] = 0.5;
    a.y.fill(1.);
    a.y[0] = 0.4;
    a.y[1] = 0.5;
    a.xy[0].fill(0.5);
    a.xy[0][0] = 0.4;
    a.xy[0][1] = 0.05;
    let mut b = a.clone();
    b.xy[0][0] = 0.2;
    b.xy[0][1] = 0.25;
    let decide = |domains: &[&[&Group]], guarded| {
        let model = SwitchModel::fit(domains, Predictors::Basic).unwrap();
        assert_eq!(model.static_stride(), 16);
        let mut count = 0;
        model
            .search(4000, Some(9), guarded, |_| {
                count += 1;
                Ok(((), if count == 1 { 1. } else { 0. }))
            })
            .unwrap()
            .0
    };
    let uncertain = decide(&[&[&a, &b]], true);
    assert_eq!((uncertain.proposed, uncertain.stride), (32, 16));
    assert!(uncertain.gain > 0. && uncertain.gain < 2. * uncertain.uncertainty);
    // Two replicates give half the absolute difference of the gains.
    // Group A's opposing slopes are ±0.4/1.5. Both are zero in B.
    assert!((uncertain.uncertainty - 0.4 / 1.5).abs() < 1e-12);
    assert_eq!(decide(&[&[&a, &b]], false).stride, 32);
    let stable = decide(&[&[&a, &a]], true);
    assert_eq!(stable.uncertainty, 0.);
    assert_eq!(stable.stride, 32);
    // A second, larger domain with zero variation has half the weight.
    let balanced = decide(&[&[&a, &b], &[&a, &a, &a]], true);
    assert!((balanced.uncertainty - uncertain.uncertainty / 2.).abs() < 1e-12);
    assert!((balanced.gain - (uncertain.gain + stable.gain) / 2.).abs() < 1e-12);
}

#[test]
fn confidence_and_length_use_the_paid_prefix_and_replay_the_selected_policy() {
    for sampling in [
        Sampling::Uniform,
        Sampling::UniformLags,
        Sampling::Paired,
        Sampling::Sparse,
    ] {
        check_replay(sampling);
    }
}

fn check_replay(sampling: Sampling) {
    let trace = wave();
    let y: Vec<_> = trace.iter().rev().copied().collect();
    for direction in [Min, Max] {
        let a = Group::measure_with(direction, 64, &[&trace], &[31, 32, 33], sampling).unwrap();
        let b = Group::measure_with(direction, 64, &[&y], &[31, 32, 33], sampling).unwrap();
        let original = Model::fit(&[&a, &b]).unwrap();
        for predictors in [Predictors::Basic, Predictors::Correlation] {
            let model = SwitchModel::fit(&[&[&a, &b]], predictors).unwrap();
            let mut indices = Vec::new();
            let (decision, report) = model
                .search(trace.len(), Some(5), true, |i| {
                    indices.push(i);
                    Ok((i, trace[i]))
                })
                .unwrap();
            assert_eq!(report.uniform_calls, sampling.anchors(16));
            assert_eq!(report.calls, 64);
            assert_eq!(indices[..16], sampling.positions(trace.len(), 16, 5));
            assert_eq!(indices.iter().collect::<HashSet<_>>().len(), 64);
            assert_eq!(
                decision.length.is_some(),
                predictors == Predictors::Correlation
            );
            let mut positions = Vec::new();
            let replay = sampling
                .search_fixed(direction, 64, decision.stride, trace.len(), Some(5), |i| {
                    positions.push(i);
                    Ok((i, trace[i]))
                })
                .unwrap();
            assert_eq!(report, replay);
            assert_eq!(indices, positions);
            let mut projections = 0;
            let (changed, _) = model
                .search_by(
                    trace.len(),
                    Some(5),
                    true,
                    |i| {
                        Ok((
                            (),
                            if indices[..16].contains(&i) {
                                trace[i] as i64
                            } else {
                                i64::MAX
                            },
                        ))
                    },
                    |v| {
                        projections += 1;
                        v as f64
                    },
                )
                .unwrap();
            assert_eq!(projections, 16);
            assert_eq!(decision, changed);
            if predictors == Predictors::Basic {
                assert_eq!(
                    decision.proposed,
                    original
                        .search(trace.len(), Some(5), |i| Ok(((), trace[i])))
                        .unwrap()
                        .0
                );
            }
        }
    }
}

#[test]
fn jackknife_needs_compatible_independent_groups_in_each_domain() {
    let a = Group::empty(Max, 8);
    let b = Group::empty(Min, 8);
    let fit = |domains: &[&[&Group]]| SwitchModel::fit(domains, Predictors::Correlation);
    assert!(fit(&[]).is_err());
    assert!(fit(&[&[&a]]).is_err());
    assert!(fit(&[&[&a, &a], &[&a]]).is_err());
    assert!(fit(&[&[&a, &a], &[&b, &b]]).is_err());
    let mut other = a.clone();
    other.sampling = Sampling::Sparse;
    assert!(Group::mean(&[&a, &other]).is_err());
    assert!(fit(&[&[&a, &a], &[&other, &other]]).is_err());
    let tiny = fit(&[&[&a, &a]]).unwrap();
    let (decision, report) = tiny.search(1, Some(0), true, |_| Ok(((), 0.))).unwrap();
    assert_eq!(report.calls, 1);
    assert_eq!(decision.length, None);
    assert_eq!(decision.stride, tiny.static_stride());
}

#[test]
fn paired_draws_preserve_anchors_and_visit_each_requested_lag() {
    let len = 1 << 20;
    for design in [Sampling::Paired, Sampling::Sparse] {
        let pilot = 128;
        let n = design.anchors(pilot);
        let draws = design.positions(len, pilot, 42);
        assert_eq!(draws[..n], Sampling::Uniform.positions(len, n, 42));
        for (k, &partner) in draws[n..].iter().enumerate() {
            assert_eq!(partner.abs_diff(draws[k]), LAGS[k % LAGS.len()]);
        }
        // Force boundary, collision and shortened-lag cases on tiny records.
        for len in 1..=32 {
            for seed in 0..8 {
                let draws = design.positions(len, len, seed);
                assert_eq!(draws, design.positions(len, len, seed));
                assert_eq!(draws.len(), len);
                assert!(draws.iter().all(|&i| i < len));
                assert_eq!(draws.iter().collect::<HashSet<_>>().len(), len);
            }
            let report = design
                .search_fixed(Min, 64, 512, len, Some(9), |i| Ok(((), i)))
                .unwrap();
            assert_eq!(report.calls, len);
            assert_eq!(report.uniform_calls, design.anchors(len.div_ceil(4)));
            assert_eq!(report.best.index, 0);
        }
        assert!(design
            .search_fixed::<(), f64>(Min, 16, 0, len, Some(2), |_| panic!())
            .is_err());
    }
}

#[test]
fn exponential_length_uses_row_distances_and_is_invariant_to_amplitude() {
    let fast: Vec<_> = (0..32).map(|i| (i, (i % 2) as f64)).collect();
    let smooth: Vec<_> = (0..32).map(|i| (i, (i as f64 / 3.).sin())).collect();
    let stretched: Vec<_> = smooth.iter().map(|&(i, v)| (4 * i, 2. - 3. * v)).collect();
    assert_eq!(sampling::estimate(&[(1, 2.), (4, 2.)]), None);
    assert_eq!(sampling::estimate(&fast), Some(1.));
    let length = sampling::estimate(&smooth).unwrap();
    assert!(length > 1.);
    assert_eq!(sampling::estimate(&stretched), Some(4. * length));
}
