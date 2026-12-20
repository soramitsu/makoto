use super::*;
use std::collections::BTreeSet;

#[test]
fn interval_clipping_matches_exhaustive_signed_centers() {
    // Includes both slope signs, zero slope, ties, nonzero origins and
    // centers on both edges. The direct test never expands a polynomial.
    let inputs = [Bounds { min: -4, max: 4 }, Bounds { min: 5, max: 12 }];
    let mut space = Space::new(&inputs);
    for (p, class) in [
        ([1, 6], 0),
        ([-3, 7], 1),
        ([0, 8], 0),
        ([3, 11], 1),
        ([-1, 5], 1),
    ] {
        space.observe(p, class);
        let actual: BTreeSet<_> = space
            .strips
            .iter()
            .flat_map(|s| (s.lo..=s.hi).map(move |y| (s.form, [s.x, y])))
            .collect();
        let mut expected = BTreeSet::new();
        for q in forms() {
            for x in -4..=4 {
                for y in 5..=12 {
                    let c = [x, y];
                    if space.classes[0].iter().all(|&a| {
                        space.classes[1]
                            .iter()
                            .all(|&b| value(q, difference(a, c)) < value(q, difference(b, c)))
                    }) {
                        expected.insert((q, c));
                    }
                }
            }
        }
        assert_eq!(actual.len(), space.count());
        assert_eq!(actual, expected);
    }
}

#[test]
fn queried_curves_replay_on_unseen_rows_and_emit_centered_products() {
    let bounds = [Bounds { min: 0, max: 31 }; 2];
    let pool: Vec<_> = (0..1024).map(|i| vec![i / 32, i % 32]).collect();
    for (q, c, t, cap) in [
        ([1, 0, 1], [15, 15], 49, 12),
        ([2, -1, 2], [12, 18], 81, 64),
        ([0, 1, 0], [9, 16], -8, 64),
    ] {
        let y = |p: &[i64]| {
            if value(q, difference([p[0], p[1]], c)) <= t {
                9
            } else {
                -3
            }
        };
        let mut seen = BTreeSet::new();
        let trace = probe(&pool, &bounds, cap, |i| {
            assert!(seen.insert(i));
            Ok(vec![y(&pool[i])])
        })
        .unwrap();
        assert!(seen.len() <= cap);
        assert_eq!(seen.len(), trace.samples.indices.len());
        assert!(trace.remaining.windows(2).all(|w| w[1] <= w[0]));
        if cap == 64 {
            assert_eq!(trace.stop, "agreement");
        }
        let rows: Vec<_> = trace
            .samples
            .indices
            .iter()
            .zip(trace.samples.labels)
            .map(|(&i, label)| Sample {
                x: pool[i].clone(),
                y: label[0],
            })
            .collect();
        let model = fit(&rows, &bounds).unwrap();
        let output = Bounds {
            min: -128,
            max: 127,
        };
        for p in &pool {
            assert_eq!(model.predict(p, output), Some(y(p)));
        }
        let expr = model
            .emit(&["a".into(), "b".into()], &bounds, output, "q")
            .unwrap();
        assert!(expr.statements.contains("let qq = "));
        if q[1] != 0 {
            assert!(expr.statements.contains("qx * qy"));
        }
        let Model::Conic(cut) = model else { panic!() };
        assert_eq!(cut.center, c);
        assert_eq!(cut.weights, q);
    }
}

#[test]
fn midpoint_prior_is_conditional_and_not_a_stopping_rule() {
    let bounds = [Bounds { min: 0, max: 31 }; 2];
    let rows: Vec<_> = (0..1024).map(|i| vec![i / 32, i % 32]).collect();
    let query = |i: usize| {
        Ok(vec![i64::from(
            (rows[i][0] - 15i64).pow(2) + (rows[i][1] - 15i64).pow(2) > 64,
        )])
    };
    let a = probe(&rows, &bounds, 12, query).unwrap();
    let b = probe(&rows, &bounds, 64, query).unwrap();
    assert_eq!(a.stop, "budget");
    assert_eq!(b.stop, "agreement");
    assert_eq!(a.samples.indices, &b.samples.indices[..12]);
    assert_eq!(a.samples.labels, &b.samples.labels[..12]);
}

#[test]
fn invalid_domains_and_outputs_fail_cleanly() {
    let b = Bounds { min: 0, max: 255 };
    let rows = vec![vec![0, 0], vec![1, 1], vec![2, 2]];
    assert!(probe(&rows, &[b], 3, |_| panic!()).is_err());
    assert!(probe(&rows, &[Bounds { min: 0, max: 256 }; 2], 3, |_| panic!()).is_err());
    assert!(probe(&rows, &[Bounds { min: 0, max: 1 }; 2], 2, |_| panic!()).is_err());
    assert!(probe(&rows, &[b; 2], 3, |i| Ok(vec![i as i64])).is_err());
    assert!(probe(&rows, &[b; 2], 2, |_| Ok(vec![1, 2])).is_err());
    let repeated = vec![vec![1, 1]; 4];
    assert!(probe(&repeated, &[b; 2], 4, |i| Ok(vec![i as i64])).is_err());
    let constant = probe(&repeated, &[b; 2], 4, |_| Ok(vec![7])).unwrap();
    assert_eq!(constant.samples.indices.len(), 4);
    assert_eq!(constant.stop, "budget");
}

#[test]
fn emitter_rejects_unsafe_square_and_partial_sums() {
    let wide = Bounds {
        min: 0,
        max: u32::MAX as i64,
    };
    for (q, c) in [
        ([1, 0, 1], [0, 0]),
        ([0, 1, 0], [0, 0]),
        ([1, 0, 1], [i64::MIN, 0]),
    ] {
        let model = Model::Conic(Cut {
            center: c,
            weights: q,
            threshold: 0,
            below: 1,
            above: 0,
        });
        assert_eq!(model.predict(&[wide.max, wide.max], wide), None);
        assert!(model
            .emit(&["a".into(), "b".into()], &[wide; 2], wide, "q")
            .is_none());
    }
    let model = Model::Conic(Cut {
        center: [0, 0],
        weights: [1, 1, -1],
        threshold: 0,
        below: 1,
        above: 0,
    });
    let m = Bounds {
        min: 0,
        max: 3_000_000_000,
    };
    assert!(model
        .emit(&["a".into(), "b".into()], &[m; 2], wide, "q")
        .is_none());
}
