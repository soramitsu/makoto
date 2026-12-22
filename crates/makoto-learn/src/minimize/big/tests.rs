use super::pool::Distance;
use super::*;
use std::cmp::Ordering;
use std::collections::BTreeSet;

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
    assert_eq!(&full.observations[..2], run(2).observations);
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
    let indices: BTreeSet<_> = run.observations.iter().map(|o| o.index).collect();
    assert_eq!(indices.len(), 4);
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
    assert_eq!(&winner.observations[..3], run(3).observations);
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

type Seen = BTreeSet<Vec<BigInt>>;

// Reject repeated and illegal inputs along the way.
fn checked<'a>(
    bounds: &'a [Bound],
    seen: &'a mut Seen,
    f: impl Fn(&[BigInt]) -> BigInt + 'a,
) -> impl FnMut(&[BigInt]) -> Result<BigInt, String> + 'a {
    move |x| {
        assert!(inside(bounds, x), "left the domain");
        assert!(seen.insert(x.to_vec()), "measured twice");
        Ok(f(x))
    }
}

fn mix(mut z: u64) -> u64 {
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
    z ^ (z >> 31)
}

#[test]
fn small_boxes_match_brute_force() {
    for seed in 0..60u64 {
        let d = 1 + (seed % 3) as usize;
        let sides: Vec<i64> = (0..d as u64)
            .map(|j| mix(seed * 7 + j) as i64 & 7)
            .collect();
        let bounds: Vec<Bound> = sides
            .iter()
            .map(|h| (Some((-2).into()), Some((h - 2).into())))
            .collect();
        let size: i64 = sides.iter().map(|h| h + 1).product();
        // Arbitrary values, some of them equal.
        let cost = |x: &[BigInt]| -> BigInt {
            let row = x
                .iter()
                .fold(seed, |s, x| mix(s ^ i64::try_from(x).unwrap() as u64));
            BigInt::from(row % 97) - 40
        };
        let mut low = None;
        for i in 0..size {
            let mut i = i;
            let x: Vec<BigInt> = sides
                .iter()
                .map(|h| {
                    let x = i % (h + 1) - 2;
                    i /= h + 1;
                    x.into()
                })
                .collect();
            let y: BigInt = cost(&x);
            low = Some(low.map_or(y.clone(), |l: BigInt| l.min(y)));
        }
        for budget in [size as usize, size as usize + 9] {
            let mut seen = Seen::new();
            let run = minimize(
                &bounds,
                budget,
                None,
                None,
                checked(&bounds, &mut seen, cost),
            );
            let run = run.unwrap();
            assert_eq!(run.stop, Stop::Exhausted);
            assert_eq!(run.observations.len(), size as usize);
            assert_eq!(Some(&run.observations[run.best].value), low.as_ref());
        }
    }
}

#[test]
fn unknown_floors_cost_a_few_calls_at_any_width() {
    for bits in [8usize, 64, 1024, 16384] {
        let center = pow2(bits) * 5u8 / 7u8 + 3u8;
        for floor in [BigInt::zero(), pow2(2 * bits) + 5u8, -pow2(bits / 2)] {
            let powers: &[u32] = if bits > 1024 { &[1, 2] } else { &[1, 2, 4] };
            for &power in powers {
                for sign in [1, -1] {
                    let goal: BigInt = &center * sign;
                    let mut seen = Seen::new();
                    let bounds = [(None, None)];
                    let run = minimize(
                        &bounds,
                        12,
                        None,
                        None,
                        checked(&bounds, &mut seen, |x| {
                            let v: BigInt = (&x[0] - &goal).abs();
                            v.pow(power) * 3u8 + &floor
                        }),
                    )
                    .unwrap();
                    let calls = run.best + 1;
                    assert_eq!(run.observations[run.best].value, floor);
                    assert!(calls <= 8, "{bits} bits, power {power}: {calls} calls");
                }
            }
        }
    }
}

#[test]
fn cross_terms_need_one_call_per_pair() {
    let d = 4;
    let center: Vec<BigInt> = (0..d).map(|j| pow2(300 + 9 * j) - 11u8).collect();
    let floor = pow2(900);
    let run = minimize(&vec![(None, None); d], 64, Some(&floor), None, |x| {
        let v: Vec<BigInt> = x.iter().zip(&center).map(|(x, c)| x - c).collect();
        let mut sum = floor.clone();
        for j in 0..d {
            sum += &v[j] * &v[j] * 10u8;
            for k in j + 1..d {
                sum += &v[j] * &v[k] * (j as i64 - 2 * k as i64 + 1);
            }
        }
        Ok(sum)
    })
    .unwrap();
    assert_eq!(run.stop, Stop::Target);
    // The surface has 15 coefficients.
    assert!(run.observations.len() <= 22, "{}", run.observations.len());
}

#[test]
fn sharp_ridges_need_joint_moves() {
    let (a, b) = (pow2(200) + 1u8, -pow2(150));
    let run = minimize(
        &[(None, None), (None, None)],
        40,
        Some(&BigInt::zero()),
        None,
        |x| Ok((&x[0] + &x[1] - &a).abs() * 9u8 + (&x[0] - &x[1] - &b + 1u8).abs()),
    )
    .unwrap();
    assert_eq!(run.stop, Stop::Target);
}

#[test]
fn bounds_hold_at_any_width() {
    let far = pow2(16384);
    for bounds in [
        [(Some(far.clone()), None), (None, Some(-&far))],
        [
            (Some(-&far), Some(far.clone())),
            (Some(&far - 5u8), Some(far.clone())),
        ],
    ] {
        // The minimum of this slope lies on the finite sides, if any.
        let mut seen = Seen::new();
        let run = minimize(
            &bounds,
            60,
            None,
            None,
            checked(&bounds, &mut seen, |x| &x[0] * 3u8 - &x[1]),
        )
        .unwrap();
        let best = &run.observations[run.best].input;
        assert_eq!(Some(&best[0]), bounds[0].0.as_ref());
        assert_eq!(Some(&best[1]), bounds[1].1.as_ref());
        assert_eq!(run.descent, None);
    }
}

#[test]
fn endless_descents_stop_at_the_budget_with_bounded_growth() {
    let cubic = |x: &[BigInt]| -> BigInt { &x[0] * &x[0] * &x[0] };
    let linear = |x: &[BigInt]| -> BigInt { -&x[0] - 7u8 };
    let costs: [&dyn Fn(&[BigInt]) -> BigInt; 2] = [&cubic, &linear];
    for cost in costs {
        let (mut widest, mut loudest) = (FREE_BITS, 0);
        let run = minimize(&[(None, None)], 80, None, None, |x| {
            let bits = x[0].bits();
            let free = if widest < WIDE_BITS {
                widest + widest.min(FAST_BITS)
            } else {
                widest + SLOW_BITS
            };
            let limit = free.max((loudest + FREE_BITS).min(WIDE_BITS)) + 1;
            assert!(bits <= limit, "{bits} bits after {widest}");
            let y = cost(x);
            widest = widest.max(bits);
            loudest = loudest.max(y.bits());
            Ok(y)
        })
        .unwrap();
        assert_eq!(run.stop, Stop::Budget);
        let descent = run.descent.expect("evidence");
        assert!(descent.steps >= 4);
        assert_eq!(descent.axes, [0]);
    }
    // A minimum far away is no such evidence.
    let far = pow2(9000);
    let run = minimize(
        &[(None, None)],
        80,
        None,
        None,
        |x| Ok((&x[0] - &far).abs()),
    )
    .unwrap();
    assert_eq!(run.observations[run.best].input[0], far);
    assert_eq!(run.descent, None);
}

#[test]
fn exploration_scales_keep_growing_on_open_sides() {
    let farthest = |budget| {
        let run = minimize(&[(Some(BigInt::zero()), None)], budget, None, None, |_| {
            Ok(BigInt::zero())
        })
        .unwrap();
        assert_eq!(run.stop, Stop::Budget);
        assert_eq!(run.descent, None);
        run.observations.iter().map(|o| o.input[0].bits()).max()
    };
    assert!(farthest(100) < farthest(400));
}

// A bumpy objective whose search uses every phase.
fn bumpy(x: &[BigInt]) -> BigInt {
    let mut sum = BigInt::zero();
    for (x, c) in x.iter().zip([pow2(70), -pow2(41)]) {
        let v = x - c;
        let wave: BigInt = &v & &(pow2(30) - 1u8);
        sum += ((&v * &v) >> 9) + wave * pow2(24);
    }
    sum
}

#[test]
fn a_resumed_search_continues_the_same_sequence() {
    let bounds = [(None, None), (Some(-pow2(50)), None)];
    let full = minimize(&bounds, 150, None, None, |x| Ok(bumpy(x))).unwrap();
    for n in [1, 2, 7, 33, 90, 149] {
        let prior: Vec<_> = full.observations[..n]
            .iter()
            .map(|o| (o.input.clone(), o.value.clone()))
            .collect();
        let old: Seen = prior.iter().map(|o| o.0.clone()).collect();
        let search = Search {
            bounds: &bounds,
            budget: 150 - n,
            prior,
            ..Search::default()
        };
        let run = search
            .run(|x| {
                assert!(!old.contains(x), "measured a saved input");
                Ok(bumpy(x))
            })
            .unwrap();
        assert_eq!(run.reused, n);
        assert_eq!(run.observations, full.observations);
        assert_eq!((run.best, &run.descent), (full.best, &full.descent));
    }
}

#[test]
fn a_changed_domain_still_learns_from_prior_measurements() {
    let open = [(None, None), (None, None)];
    let first = minimize(&open, 60, None, None, |x| Ok(bumpy(x))).unwrap();
    let bounds = [(Some(pow2(69)), None), (None, None)];
    let prior: Vec<_> = first
        .observations
        .iter()
        .filter(|o| inside(&bounds, &o.input))
        .map(|o| (o.input.clone(), o.value.clone()))
        .collect();
    let mut seen: Seen = prior.iter().map(|o| o.0.clone()).collect();
    let (reused, low) = (
        prior.len(),
        prior.iter().map(|o| o.1.clone()).min().unwrap(),
    );
    assert!(reused > 10 && reused < 60, "{reused}");
    let search = Search {
        bounds: &bounds,
        budget: 25,
        prior,
        ..Search::default()
    };
    let run = search.run(checked(&bounds, &mut seen, bumpy)).unwrap();
    assert_eq!(run.reused, reused);
    assert_eq!(run.observations.len(), reused + 25);
    assert!(run.observations[run.best].value <= low);
}

#[test]
fn bad_prior_measurements_are_rejected() {
    let row = |x: i64| (vec![BigInt::from(x)], BigInt::zero());
    for prior in [
        vec![row(1), row(1)],
        vec![row(-1)],
        vec![(vec![], 0.into())],
    ] {
        let search = Search {
            bounds: &[(Some(0.into()), Some(9.into()))],
            budget: 3,
            prior,
            ..Search::default()
        };
        assert!(search.run(|_| unreachable!()).is_err());
    }
}

#[test]
fn guides_suggest_but_never_decide() {
    let center = pow2(100) + 99u8;
    // A bowl with a triangle wave that leaves several wells.
    let wave = |x: &BigInt| -> BigInt {
        let v = x - &center;
        let phase: BigInt = &v & &(pow2(50) - 1u8);
        &v * &v + ((pow2(50) - &phase).min(phase) << 53)
    };
    let calls = |guide: Option<Guide>| {
        let search = Search {
            bounds: &[(None, None)],
            budget: 400,
            target: Some(&BigInt::zero()),
            guide,
            ..Search::default()
        };
        let run = search.run(|x| Ok(wave(&x[0]))).unwrap();
        assert_eq!(run.stop, Stop::Target);
        assert_eq!(run.observations[run.best].input[0], center);
        (run.observations.len(), run.guidance)
    };
    let (alone, none) = calls(None);
    assert_eq!(none, None);
    // An exact guide needs the start and one more call.
    let (exact, guidance) = calls(Some(Box::new(|x| Some(wave(&x[0]) >> 7))));
    let guidance = guidance.unwrap();
    assert!(exact < alone, "{exact} and {alone}");
    assert!(guidance.evaluations >= guidance.proposals && guidance.improvements > 0);
    // These know nothing useful, point away or apply nowhere.
    let useless: [Guide; 4] = [
        Box::new(|_| Some(7.into())),
        Box::new(|x| Some(-wave(&x[0]))),
        Box::new(|x| Some((&x[0] + pow2(3000)).abs())),
        Box::new(|_| None),
    ];
    for guide in useless {
        let (n, guidance) = calls(Some(guide));
        assert!(n <= 2 * alone + 8, "{n} and {alone}");
        assert!(guidance.unwrap().proposals <= n / 2 + 1);
    }
}

#[test]
fn a_single_feature_guides_the_choice_of_candidates() {
    let rows: Vec<Vec<BigInt>> = (0..3000u64)
        .map(|i| vec![(BigInt::from(mix(i)) << 400) + i])
        .collect();
    let center = &rows[1234][0];
    let mut seen = BTreeSet::new();
    let run = minimize_pool(&rows, 12, Some(&BigInt::zero()), None, |i| {
        assert!(seen.insert(i));
        Ok((&rows[i][0] - center).abs())
    })
    .unwrap();
    assert_eq!(run.stop, Stop::Target);
    assert_eq!(run.observations[run.best].index, Some(1234));
}

#[test]
fn a_resumed_pool_continues_the_same_sequence() {
    let rows: Vec<Vec<BigInt>> = (0..200u64)
        .map(|i| vec![mix(i).into(), (mix(i + 999) >> 20).into()])
        .collect();
    for d in [1, 2] {
        let rows: Vec<Vec<BigInt>> = rows.iter().map(|r| r[..d].to_vec()).collect();
        let cost = |i: usize| bumpy(&rows[i]);
        let guide = |on: bool| -> Option<IndexGuide> {
            on.then(|| Box::new(|i: usize| (i % 5 > 0).then(|| cost(i) >> 90)) as IndexGuide)
        };
        for guided in [false, true] {
            let run = |budget, prior: Vec<(usize, BigInt)>| {
                let old: BTreeSet<usize> = prior.iter().map(|o| o.0).collect();
                let search = Candidates {
                    rows: &rows,
                    budget,
                    prior,
                    guide: guide(guided),
                    ..Candidates::default()
                };
                let run = search.run(|i| {
                    assert!(!old.contains(&i), "measured a saved candidate");
                    Ok(cost(i))
                });
                run.unwrap()
            };
            let full = run(60, vec![]);
            assert_eq!(full.stop, Stop::Budget);
            let row = |o: &Observation| (o.index.unwrap(), o.value.clone());
            for n in [1, 13, 59] {
                let prior: Vec<_> = full.observations[..n].iter().map(row).collect();
                let resumed = run(60 - n, prior.clone());
                assert_eq!(resumed.reused, n);
                assert_eq!(resumed.observations, full.observations);
                // Another order is not a replay but loses nothing.
                let shuffled = run(60 - n, prior.into_iter().rev().collect());
                assert_eq!(shuffled.reused, n);
                assert_eq!(shuffled.observations.len(), 60);
            }
            assert_eq!(run(999, vec![]).stop, Stop::Exhausted);
        }
    }
    for prior in [vec![(0, 1.into()), (0, 1.into())], vec![(200, 1.into())]] {
        let search = Candidates {
            rows: &rows,
            budget: 1,
            prior,
            ..Candidates::default()
        };
        assert!(search.run(|_| unreachable!()).is_err());
    }
}

#[test]
fn prior_measurements_can_answer_a_new_question() {
    let prior = [(3, 9), (4, 7), (5, 2), (6, 8)].map(|(x, y)| (BigInt::from(x), BigInt::from(y)));
    let target = BigInt::from(8);
    let search = Search {
        bounds: &[(None, None)],
        budget: 5,
        target: Some(&target),
        prior: prior
            .iter()
            .map(|(x, y)| (vec![x.clone()], y.clone()))
            .collect(),
        ..Search::default()
    };
    let run = search.run(|_| unreachable!()).unwrap();
    assert_eq!((run.best, run.reused, run.stop), (2, 4, Stop::Target));
    let rows: Vec<_> = (0..9).map(|x| vec![BigInt::from(x)]).collect();
    let search = Candidates {
        rows: &rows,
        budget: 5,
        target: Some(&target),
        prior: prior
            .iter()
            .map(|(x, y)| (usize::try_from(x).unwrap(), y.clone()))
            .collect(),
        ..Candidates::default()
    };
    let run = search.run(|_| unreachable!()).unwrap();
    assert_eq!(run.observations[run.best].value, 2.into());
    assert_eq!((run.reused, run.stop), (4, Stop::Target));
}

#[test]
fn a_ridge_is_followed_when_unit_moves_and_diagonals_fail() {
    // The ridge x = 3y - 40 descends along (3, 1) only. A guide with a nearby
    // minimum puts the first good measurement right beside it.
    let center = pow2(200);
    let sum = |along: BigInt, across: BigInt| along.abs() + across.abs() * 5;
    let cost = |x: &[BigInt]| sum(&x[0] + &x[1] - &center, &x[0] - &x[1] * 3 + 40);
    for (along, across) in [(1000, 0), (1000, 40), (17, -4)] {
        let guide: Guide = Box::new(|x| {
            Some(sum(
                &x[0] + &x[1] - &center - along,
                &x[0] - &x[1] * 3 + 40 - across,
            ))
        });
        let search = Search {
            bounds: &[(None, None), (None, None)],
            budget: 64,
            target: Some(&BigInt::zero()),
            guide: Some(guide),
            ..Search::default()
        };
        let run = search.run(|x| Ok(cost(x))).unwrap();
        assert_eq!(run.stop, Stop::Target, "{along} {across}");
    }
}

#[test]
fn a_kink_between_two_coordinates_is_not_mistaken_for_independence() {
    // Next to x + y = 0 the coordinates look separate on either side of it.
    let center = pow2(200) + 12345;
    let sum = |a: BigInt, b: BigInt| a.abs() + b.abs();
    for offset in [2, 5, 13, 100, -7] {
        let guide: Guide = Box::new(|x| Some(sum(&x[0] - &center - offset, &x[0] + &x[1])));
        let search = Search {
            bounds: &[(None, None), (None, None)],
            budget: 64,
            target: Some(&BigInt::zero()),
            guide: Some(guide),
            ..Search::default()
        };
        let run = search
            .run(|x| Ok(sum(&x[0] - &center, (&x[0] + &x[1]) * 3)))
            .unwrap();
        assert_eq!(run.stop, Stop::Target, "{offset}");
    }
}

// Interacting coordinates near 2^bits. Neighbors differ by rounding or by a
// remainder, so unit steps alone say nothing about the curvature.
fn tilted(x: &[BigInt], bits: usize) -> BigInt {
    let v: Vec<BigInt> = x
        .iter()
        .enumerate()
        .map(|(j, x)| x - (pow2(bits) + 17u8) * if j % 2 == 0 { 1 } else { -1 })
        .collect();
    let sum: BigInt = v.iter().sum();
    v.iter().map(|v| v * v).sum::<BigInt>() + &sum * &sum
}

#[test]
fn rounded_costs_need_few_more_calls_than_exact_ones() {
    for bits in [200, 4096] {
        for (d, budget) in [(2, 25), (3, 35), (5, 70)] {
            for divisor in [1000.into(), pow2(30) + 7u8, pow2(bits - 20)] {
                let run = minimize(
                    &vec![(None, None); d],
                    budget,
                    None,
                    Some(&BigInt::ZERO),
                    |x| Ok(tilted(x, bits) / &divisor),
                )
                .unwrap();
                assert_eq!(run.stop, Stop::LowerBound, "{bits} {d} {}", divisor.bits());
            }
        }
    }
}

#[test]
fn a_fine_texture_does_not_hide_a_bowl() {
    let texture = pow2(40);
    let run = minimize(
        &[(None, None), (None, None)],
        40,
        Some(&texture),
        None,
        |x| {
            let odd = &x[0] * 1_000_003u32 + &x[1] * 7_919u32;
            Ok(tilted(x, 220) + (&odd * &odd) % (&texture - 87u8))
        },
    )
    .unwrap();
    assert_eq!(run.stop, Stop::Target);
}
#[test]
fn zz_trace() {
    for d in [2usize, 3, 5] {
        for (name, divisor) in [("1000", BigInt::from(1000)), ("2^30", pow2(30) + 7u8), ("2^180", pow2(180))] {
            let mut n = 0;
            let show = d == 3 && name == "1000";
            let run = minimize(&vec![(None, None); d], 256, None, Some(&BigInt::ZERO), |x| {
                n += 1;
                let y = tilted(x, 200) / &divisor;
                if show {
                    let v: Vec<_> = x.iter().enumerate().map(|(j, x)| { let v: BigInt = x - (pow2(200) + 17u8) * if j % 2 == 0 { 1 } else { -1 }; format!("{}{}", if v.is_negative() { "-" } else { "+" }, v.bits()) }).collect();
                    eprintln!("{n} {} {v:?}", y.bits());
                }
                Ok(y)
            }).unwrap();
            eprintln!("d {d} divisor {name}: {:?} after {}", run.stop, run.observations.len());
        }
    }
}
