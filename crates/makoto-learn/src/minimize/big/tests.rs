use super::*;

fn pow2(bits: usize) -> BigInt {
    BigInt::from(1u8) << bits
}

#[test]
fn exact_costs_and_locations_across_wide_boxes() {
    let offset = pow2(2048);
    let lo = -pow2(512);
    let hi = pow2(640);
    for center in [&lo + 1u8, -pow2(255) + 7u8, pow2(621) - 89u8, &hi - 1u8] {
        let bounds = [(Some(lo.clone()), Some(hi.clone()))];
        let run = minimize(&bounds, 4, Some(&offset), None, |x| {
            Ok(&offset + (&x[0] - &center).abs() * 7u8)
        })
        .unwrap();
        let winner = &run.observations[run.best];
        assert_eq!(run.stop, Stop::Target);
        assert_eq!(winner.input[0], center);
        assert_eq!(winner.value, offset);
    }
}

#[test]
fn open_intervals_extrapolate_then_check_the_suggestion() {
    let center = pow2(301) + 123u8;
    let zero = BigInt::zero();
    for (bounds, goal) in [
        ((None, None), -&center),
        ((Some(zero.clone()), None), center.clone()),
        ((None, Some(zero.clone())), -&center),
    ] {
        for square in [false, true] {
            let run = minimize(std::slice::from_ref(&bounds), 5, None, Some(&zero), |p| {
                let v = (&p[0] - &goal).abs();
                Ok(if square { &v * &v } else { v })
            })
            .unwrap();
            assert_eq!(run.stop, Stop::LowerBound);
            assert_eq!(run.observations[run.best].input[0], goal);
        }
    }
}

#[test]
fn negative_outputs_work_without_a_type_floor() {
    let c = pow2(285) + 37u8;
    let floor = -pow2(490);
    let run = |budget| {
        minimize(&[(None, None)], budget, Some(&floor), None, |p| {
            Ok(&floor + (&p[0] - &c).abs())
        })
        .unwrap()
    };
    let full = run(64);
    assert_eq!(full.stop, Stop::Target);
    assert_eq!(full.observations[full.best].input[0], c);
    assert_eq!(&full.observations[..7], run(7).observations);
    assert_eq!(run(64), full);
    let zero = minimize(&[(None, None)], 8, None, None, |p| Ok(-&p[0])).unwrap();
    assert_eq!(zero.stop, Stop::Budget);
    assert!(zero.observations[zero.best].value.is_negative());
}

#[test]
fn mixed_domains_and_pinned_fields() {
    let point = [pow2(305) + 1u8, -pow2(704), (-13).into()];
    let bounds = [
        (Some(BigInt::zero()), None),
        (Some(point[1].clone()), Some(point[1].clone())),
        (Some((-20).into()), Some(3.into())),
    ];
    let run = minimize(&bounds, 16, Some(&BigInt::zero()), None, |xs| {
        assert_eq!(xs[1], point[1]);
        assert!(!xs[0].is_negative());
        Ok((&xs[0] - &point[0]).abs() + (&xs[2] - &point[2]).abs())
    })
    .unwrap();
    assert_eq!(run.stop, Stop::Target);
    assert_eq!(run.observations[run.best].input, point);
}

#[test]
fn finite_products_exhaust_exactly_even_with_ties() {
    for w in 0..=4 {
        for h in 0..=5 {
            let x = -pow2(360);
            let y = pow2(202);
            let bounds = [
                (Some(x.clone()), Some(&x + w)),
                (Some(y.clone()), Some(&y + h)),
            ];
            let mut seen = BTreeSet::new();
            let run = minimize(&bounds, 100, None, None, |p| {
                assert!(seen.insert(p.to_vec()));
                assert!(p[0] >= x && p[0] <= &x + w);
                assert!(p[1] >= y && p[1] <= &y + h);
                Ok(BigInt::zero())
            })
            .unwrap();
            assert_eq!(run.stop, Stop::Exhausted);
            assert_eq!(run.best, 0);
            assert_eq!(seen.len(), (w + 1) * (h + 1));
        }
    }
}

#[test]
fn pool_keeps_indices_even_when_features_collide() {
    let big = pow2(2000);
    let rows = vec![
        vec![-&big],
        vec![-&big],
        vec![&big - 1u8],
        vec![big.clone()],
    ];
    let run = minimize_pool(&rows, 10, None, None, |i| Ok(&big + [2, 0, 1, 3][i])).unwrap();
    assert_eq!(run.stop, Stop::Exhausted);
    assert_eq!(run.observations.len(), 4);
    assert_eq!(run.observations[0].index, Some(0));
    assert_eq!(run.observations[1].index, Some(3));
    assert_eq!(run.observations[run.best].index, Some(1));
    assert_eq!(run.observations[run.best].value, big);
}

#[test]
fn invalid_domains_and_failed_measurements_abort() {
    assert!(minimize(&[], 2, None, None, |_| unreachable!()).is_err());
    assert!(minimize(&[(None, None)], 0, None, None, |_| unreachable!()).is_err());
    assert!(minimize(
        &[(Some(4.into()), Some(3.into()))],
        1,
        None,
        None,
        |_| unreachable!()
    )
    .is_err());
    assert!(minimize_pool(&[vec![], vec![2.into()]], 2, None, None, |_| unreachable!()).is_err());
    let err = minimize(&[(None, None)], 2, None, None, |_| Err("failed".into())).unwrap_err();
    assert_eq!(err, "failed");
}

#[test]
fn exhausted_slices_use_the_cursor_until_a_new_best_reopens_search() {
    let bounds = vec![(Some(0.into()), Some(1.into())); 48];
    let mut seen = BTreeSet::new();
    let run = minimize(&bounds, 300, None, None, |p| {
        assert!(seen.insert(p.to_vec()));
        // The initial all-ones point has no improving neighbors.
        // Cursor point 3 becomes the new incumbent.
        let value = if p[0..2].iter().all(|x| !x.is_zero()) && p[2..].iter().all(BigInt::is_zero) {
            -1
        } else {
            0
        };
        Ok(value.into())
    })
    .unwrap();
    assert_eq!(run.stop, Stop::Budget);
    assert_eq!(run.observations.len(), 300);
    assert_eq!(run.observations[run.best].value, -BigInt::from(1u8));
    // The next query must change just one bit of the new incumbent.
    // Advancing the cursor to 4 would change three bits.
    let next = &run.observations[run.best + 1].input;
    let winner = &run.observations[run.best].input;
    assert_eq!(next.iter().zip(winner).filter(|(x, y)| x != y).count(), 1);
}

#[test]
fn open_queries_can_leave_flat_coordinate_slices() {
    let axis = (Some(0.into()), None);
    let bounds = [axis.clone(), axis];
    let run = |budget| {
        minimize(&bounds, budget, Some(&BigInt::zero()), None, |p| {
            Ok(if p[0].is_positive() && p[1].is_positive() {
                0.into()
            } else {
                1.into()
            })
        })
        .unwrap()
    };
    let winner = run(32);
    assert_eq!(winner.stop, Stop::Target);
    assert_eq!(&winner.observations[..8], run(8).observations);
    assert_eq!(winner.observations[winner.best].input, [1.into(), 1.into()]);
}

#[test]
fn mixed_width_pool_compares_normalized_distances_exactly() {
    let high = pow2(131072);
    let rows = vec![
        vec![0.into(), 0.into()],
        vec![high.clone(), 0.into()],
        vec![&high + 1u8, 0.into()],
        vec![0.into(), 1.into()],
    ];
    let run = minimize_pool(&rows, 5, None, None, |_| Ok(0.into())).unwrap();
    let indices: Vec<_> = run.observations.iter().map(|o| o.index.unwrap()).collect();
    assert_eq!(indices, [0, 2, 3, 1]);
    let tiny = Distance {
        delta: 1.into(),
        scale: u64::MAX,
    };
    let half = Distance {
        delta: 1.into(),
        scale: 1,
    };
    let wide = Distance {
        delta: high,
        scale: 131073,
    };
    assert_eq!(tiny.compare(&half), Ordering::Less);
    assert_eq!(wide.compare(&half), Ordering::Equal);
    assert_eq!(half.compare(&wide), Ordering::Equal);
}
