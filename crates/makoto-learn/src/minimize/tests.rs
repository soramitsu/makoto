use super::*;

#[test]
fn exact_full_width_shift_and_stopping() {
    for center in [1, (1 << 75) + 13, (1 << 127) - 1, u128::MAX - 61] {
        let run = minimize(&[u128::MAX], 8, Some(0), |x| Ok(x[0].abs_diff(center))).unwrap();
        assert_eq!(run.input, [center]);
        assert_eq!((run.evaluations, run.value, run.stop), (4, 0, Stop::Target));
        assert_eq!(run.model.spans(), [u128::MAX]);
        assert_eq!(run.model.predict(&[center]), Some(0));
        assert_eq!(run.model.predict(&[center, 0]), None);
    }
    let run = minimize(&[u128::MAX], 100, Some(37), |x| {
        Ok(x[0].abs_diff((1 << 127) + 37))
    })
    .unwrap();
    assert_eq!(
        (run.stop, run.evaluations, run.value),
        (Stop::Target, 1, 37)
    );
    let run = minimize(&[u128::MAX], 100, None, |x| Ok(u128::MAX - x[0])).unwrap();
    assert_eq!((run.stop, run.evaluations), (Stop::LowerBound, 3));
}

#[test]
fn search_is_anytime_and_uses_outputs_to_select_queries() {
    let run = |n, x| {
        minimize(&[u128::MAX], n, None, |p| {
            Ok(p[0].abs_diff(x).saturating_add(1))
        })
        .unwrap()
    };
    let a = run(17, 1234);
    let b = run(4, 1234);
    let c = run(4, 5678);
    assert_eq!(&a.model.observations()[..4], b.model.observations());
    assert_eq!((a.stop, a.value, a.input[0]), (Stop::Budget, 1, 1234));
    assert_eq!(b.input[0], 1234);
    assert_eq!(c.input[0], 5678);
    assert_eq!(a, run(17, 1234));
}

#[test]
fn small_boxes_exhaust_without_duplicates_even_on_flat_objectives() {
    for a in 0..=4 {
        for b in 0..=5 {
            let mut seen = BTreeSet::new();
            let run = minimize(&[a, b, 1], 100, Some(2), |x| {
                assert!(x[0] <= a && x[1] <= b && x[2] <= 1);
                assert!(seen.insert(x.to_vec()));
                Ok(u128::MAX)
            })
            .unwrap();
            assert_eq!(run.stop, Stop::Exhausted);
            assert_eq!(run.evaluations, seen.len());
            assert_eq!(seen.len() as u128, 2 * (a + 1) * (b + 1));
            assert_eq!(run.input, run.model.observations()[0].input);
        }
    }
}

#[test]
fn cost_order_and_coordinate_distances_survive_large_offsets() {
    let rows = vec![vec![u128::MAX - 8], vec![u128::MAX], vec![u128::MAX - 1]];
    let run = minimize_pool(&rows, 2, Some(u128::MAX - 1), |i| Ok(u128::MAX - i as u128)).unwrap();
    assert_eq!(run.stop, Stop::Target);
    assert_eq!(run.index, Some(1));
    assert_eq!(run.model.predict(&rows[2]), Some(u128::MAX - 1));
    assert_eq!(run.model.predict(&rows[0]), Some(u128::MAX));
}

#[test]
fn pool_keeps_colliding_feature_rows_separate() {
    let rows = vec![vec![0, 0], vec![0, 0], vec![10, 1], vec![3, 1]];
    let mut visited = vec![];
    let run = minimize_pool(&rows, 100, Some(0), |i| {
        visited.push(i);
        Ok([999, 1, 222, 77][i])
    })
    .unwrap();
    assert_eq!(&visited[..2], [0, 2]);
    visited.sort_unstable();
    assert_eq!(visited, [0, 1, 2, 3]);
    assert_eq!(
        (run.stop, run.value, run.index),
        (Stop::Exhausted, 1, Some(1))
    );
    assert_eq!(run.model.predict(&[0, 0]), Some(999));
}

#[test]
fn interactions_and_products_wider_than_a_machine_word() {
    let run = minimize(&[u128::MAX; 3], 24, Some(0), |x| {
        Ok(x.iter()
            .zip([123, u128::MAX - 100, 1 << 127])
            .map(|(&a, b)| a.abs_diff(b) / 4)
            .sum())
    })
    .unwrap();
    assert_eq!(run.evaluations, run.model.observations().len());
    assert!(run.value < 1 << 125);
    let run = minimize(&[65_535; 2], 64, Some(10_000_000), |x| {
        let a = x[0].abs_diff(45678);
        let b = x[1].abs_diff(x[0] / 2);
        Ok(a * a + b * b)
    })
    .unwrap();
    assert_eq!(run.stop, Stop::Target);
}

#[test]
fn bad_domains_and_oracle_errors_never_produce_a_result() {
    assert!(minimize(&[], 1, None, |_| unreachable!()).is_err());
    assert!(minimize(&[1], 0, None, |_| unreachable!()).is_err());
    assert!(minimize_pool(&[], 1, None, |_| unreachable!()).is_err());
    assert!(minimize_pool(&[vec![0], vec![]], 1, None, |_| unreachable!()).is_err());
    let mut calls = 0;
    let error = minimize(&[10], 5, None, |_| {
        calls += 1;
        if calls == 2 {
            Err("bad data".into())
        } else {
            Ok(42)
        }
    })
    .unwrap_err();
    assert_eq!((error.as_str(), calls), ("bad data", 2));
}

#[test]
fn shallow_slopes_on_wide_intervals_and_pinned_fields() {
    let center = (1 << 124) + 900_000;
    let run = minimize(&[0, u128::MAX, 0], 6, Some(1), |x| {
        Ok(x[1].abs_diff(center) / 100)
    })
    .unwrap();
    assert_eq!(run.stop, Stop::Target);
    let run = minimize(&[0; 100], 64, None, |_| Ok(1)).unwrap();
    assert_eq!((run.stop, run.evaluations), (Stop::Exhausted, 1));
}
