use super::*;
use std::collections::BTreeSet;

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

#[test]
fn wide_boxes_keep_the_exact_measured_prefix_and_winner() {
    // These scores are distinct integers even when they round to the same f64.
    let cost = |x: &[u128]| {
        u128::MAX
            - x.windows(2)
                .map(|p| u128::from((p[0] ^ p[1]).count_ones()))
                .sum::<u128>()
    };
    for bounds in [
        vec![u128::MAX; 17],
        vec![1; 65],
        [0, 1, 2, 0, 7, u128::MAX - 1, 0, u128::MAX].repeat(12),
    ] {
        let mut seen = BTreeSet::new();
        let mut measured = vec![];
        let run = minimize(&bounds, 37, None, |x| {
            assert_eq!(x.len(), bounds.len());
            assert!(x.iter().zip(&bounds).all(|(a, b)| a <= b));
            assert!(seen.insert(x.to_vec()));
            let value = cost(x);
            measured.push((x.to_vec(), value));
            Ok(value)
        })
        .unwrap();
        assert_eq!(
            (run.stop, run.evaluations, measured.len()),
            (Stop::Budget, 37, 37)
        );
        assert!(seen.contains(&run.input));
        assert_eq!(run.value, cost(&run.input));
        assert_eq!(run.value, measured.iter().map(|(_, y)| *y).min().unwrap());
        assert_eq!(run.model.spans(), bounds);
        let observations = run.model.observations();
        assert_eq!(observations.len(), measured.len());
        for (o, (x, y)) in observations.iter().zip(measured) {
            assert_eq!(o.input, x);
            assert_eq!(o.value, y);
            assert_eq!(run.model.predict(&x), Some(y));
        }
        for n in [7, 19] {
            let short = minimize(&bounds, n, None, |x| Ok(cost(x))).unwrap();
            assert_eq!(short.model.observations(), &observations[..n]);
        }
    }
}

#[test]
fn wide_boxes_stop_immediately_on_a_late_hit_or_failure() {
    let bounds = [0, u128::MAX, 1, 3].repeat(8);
    // Derive a trigger from a flat run so the test does not fix the proposal order.
    let flat = minimize(&bounds, 19, None, |_| Ok(u128::MAX)).unwrap();
    let trigger = &flat.model.observations().last().unwrap().input;
    for (value, limit, stop) in [
        (u128::MAX - 1, Some(u128::MAX - 1), Stop::Target),
        (0, None, Stop::LowerBound),
    ] {
        let mut calls = 0;
        let run = minimize(&bounds, 37, limit, |x| {
            calls += 1;
            Ok(if x == trigger { value } else { u128::MAX })
        })
        .unwrap();
        assert_eq!((run.stop, run.evaluations, calls), (stop, 19, 19));
        assert_eq!(&run.input, trigger);
        assert_eq!(run.value, value);
    }
    let mut calls = 0;
    let err = minimize(&bounds, 37, None, |x| {
        calls += 1;
        if x == trigger {
            Err("measurement failed".into())
        } else {
            Ok(u128::MAX)
        }
    })
    .unwrap_err();
    assert_eq!((err.as_str(), calls), ("measurement failed", 19));
}

#[test]
fn coupled_pairs_exhaust_the_box_across_pinned_fields() {
    let mut bounds = [0; 96];
    bounds[0] = 2;
    bounds[95] = 2;
    bounds[16] = 1;
    bounds[32] = 1;
    let mut seen = BTreeSet::new();
    let run = minimize(&bounds, 40, None, |x| {
        assert_eq!(x.len(), bounds.len());
        assert!(x.iter().zip(&bounds).all(|(a, b)| a <= b));
        assert!(seen.insert(x.to_vec()));
        // At each matching pair any single-coordinate move is strictly worse.
        Ok(if x[0] == x[95] && x[16] == x[32] {
            1 + x[0].abs_diff(1) + x[16]
        } else {
            4
        })
    })
    .unwrap();
    assert_eq!(
        (run.stop, run.evaluations, seen.len()),
        (Stop::Exhausted, 36, 36)
    );
    let mut winner = [0; 96];
    winner[0] = 1;
    winner[95] = 1;
    assert_eq!(run.input, winner);
    assert_eq!(run.value, 1);
}

#[test]
fn stalled_blocks_can_cross_a_barrier_or_a_plateau_without_extra_queries() {
    // Every one-axis move of six units either climbs a ridge or stays on
    // the plateau. The only better points are in the distant wells.
    for (near_cost, distance) in [(101, 40), (100, 15)] {
        let cost = |x: &[u128]| {
            let mut moved = x.iter().map(|a| a.abs_diff(60)).filter(|&d| d > 0);
            Ok(match (moved.next(), moved.next()) {
                (None, _) => 100,
                (Some(d), None) if d == distance => 1,
                (Some(6), None) => near_cost,
                _ => 200,
            })
        };
        let bounds = [120; 20];
        let run = minimize(&bounds, 14, Some(1), cost).unwrap();
        assert_eq!((run.stop, run.value), (Stop::Target, 1));
        assert_eq!(cost(&run.input), Ok(1));
        let prefix = minimize(&bounds, 11, None, cost).unwrap();
        assert_eq!(prefix.stop, Stop::Budget);
        assert_eq!(prefix.model.observations(), &run.model.observations()[..11]);
    }
}

#[test]
fn large_local_changes_keep_probes_near_the_incumbent_after_failed_steps() {
    let run = minimize(&[120; 20], 14, None, |x| {
        Ok(if x == [60; 20] { 1 } else { 101 })
    })
    .unwrap();
    let last = &run.model.observations().last().unwrap().input;
    assert_eq!(last.iter().map(|v| v.abs_diff(60)).sum::<u128>(), 6);
}

#[test]
fn balanced_probes_recover_a_joint_direction_from_small_cost_differences() {
    // The initial local fit goes uphill in both trials. Each broad probe
    // measures how many signs disagree with the direction to the well.
    // The 40 active columns use 64 rows, leaving the other columns unused.
    let bounds = [128, 0, 128].repeat(20);
    let center = [64, 0, 64].repeat(20);
    let target = [48, 0, 80].repeat(20);
    let base = u128::MAX - 100;
    let cost = |x: &[u128]| {
        assert!(x.iter().zip(&bounds).all(|(a, b)| a <= b));
        let distance = x.iter().zip(&center).map(|(a, &b)| a.abs_diff(b));
        Ok(if x == target {
            base - 1
        } else if x == center {
            base
        } else if distance.clone().max() == Some(64) {
            base + 80
        } else if distance.clone().filter(|&d| d == 32).count() == 40 {
            base + 1
                + x.iter()
                    .zip(&target)
                    .filter(|(a, b)| a.abs_diff(**b) > 16)
                    .count() as u128
        } else if distance.sum::<u128>() == 6 {
            base + 1
        } else {
            base + 10
        })
    };
    let run = minimize(&bounds, 100, Some(base - 1), cost).unwrap();
    assert_eq!((run.stop, run.evaluations), (Stop::Target, 13 + 64 + 1));
    assert_eq!(run.input, target);
    let partial = minimize(&bounds, 44, None, cost).unwrap();
    assert_eq!(
        partial.model.observations(),
        &run.model.observations()[..44]
    );
    let rows = &run.model.observations()[13..77];
    for (j, &bound) in bounds.iter().enumerate() {
        if bound > 0 {
            assert_eq!(rows.iter().filter(|p| p.input[j] == 96).count(), 32);
            assert_eq!(rows.iter().filter(|p| p.input[j] == 32).count(), 32);
        }
    }
}

#[test]
fn uninformative_mixed_probes_return_to_local_search() {
    let mut seen = BTreeSet::new();
    let run = minimize(&[128; 63], 79, None, |x| {
        assert!(seen.insert(x.to_vec()));
        Ok(match x.iter().map(|v| v.abs_diff(64)).max().unwrap() {
            0 => 100,
            6 => 101,
            64 => 180,
            _ => 110,
        })
    })
    .unwrap();
    let points = run.model.observations();
    assert_eq!(points[13].input, [96; 63]);
    // The constant response gives a zero contrast, followed by a fresh
    // sample and then a single-axis local probe.
    assert_eq!(points[78].input.iter().filter(|&&v| v != 64).count(), 1);
    assert_eq!(run.value, 100);
}

#[test]
fn mixed_groups_cover_a_full_width_box_including_the_short_final_group() {
    let center = 1u128 << 127;
    let target = center + (1u128 << 126);
    let dims = 640;
    let mut calls = 0;
    let run = minimize(&vec![u128::MAX; dims], 1024, Some(1), |x| {
        calls += 1;
        // Local probes climb the ridge. Each group has one broad probe
        // that moves all of its coordinates into the lower well.
        let reached = x.iter().filter(|&&v| v == target).count();
        let penalty = if x.iter().all(|&v| v == 0 || v == u128::MAX) {
            dims
        } else {
            usize::from(x.iter().any(|&v| v != center && v != target))
        };
        Ok((1 + dims - reached + penalty) as u128)
    })
    .unwrap();
    assert_eq!(run.stop, Stop::Target);
    assert_eq!(run.input, vec![target; dims]);
    assert_eq!(run.evaluations, calls);
    let distinct: BTreeSet<_> = run.model.observations().iter().map(|r| &r.input).collect();
    assert_eq!(distinct.len(), calls);
}

#[test]
fn rough_search_keeps_each_measured_coordinate_improvement() {
    let max = u128::MAX;
    let run = minimize(&[max; 40], 40, Some(7), |x| {
        let ends = x.iter().filter(|&&v| v == 1 || v == max).count();
        Ok(if x == [1 << 127; 40] {
            10
        } else if (1..=3).contains(&ends) {
            10 - ends as u128
        } else {
            11
        })
    })
    .unwrap();
    assert_eq!((run.stop, run.evaluations), (Stop::Target, 16));
    for (i, point) in run.model.observations()[13..].iter().enumerate() {
        assert_eq!(point.value, 9 - i as u128);
    }
}

#[test]
fn joint_steps_follow_small_cost_differences_near_the_type_maximum() {
    let target = u128::MAX - 2_000;
    let center: Vec<u128> = [20, 80].repeat(10);
    let run = minimize(&[100; 20], 30, Some(target), |x| {
        let error = x
            .iter()
            .zip(&center)
            .map(|(a, &b)| a.abs_diff(b))
            .sum::<u128>();
        Ok(target + error)
    })
    .unwrap();
    assert_eq!(run.stop, Stop::Target);
    assert_eq!(run.input, center);
    assert_eq!(run.value, target);
}

#[test]
fn equal_distance_keys_do_not_hide_points_or_allow_repeated_queries() {
    // Eight bits give 256 points but only 65 possible weighted sums.
    let mut visited = BTreeSet::new();
    let run = minimize(&[1; 8], 257, None, |x| {
        assert!(visited.insert(x.to_vec()));
        Ok(1)
    })
    .unwrap();
    assert_eq!((run.stop, run.evaluations), (Stop::Exhausted, 256));
    assert_eq!(visited.len(), 256);
    // A collision caused by wraparound must also compare the full input.
    assert_eq!(Visited::key(&[u128::MAX, 1]), Visited::key(&[2, 0]));
}

#[test]
fn predictions_retain_rows_beyond_the_proposal_window() {
    let run = minimize(&[1000], 150, None, |x| Ok(x[0] + 1)).unwrap();
    assert_eq!(run.model.observations().len(), 150);
    for observation in run.model.observations() {
        assert_eq!(
            run.model.predict(&observation.input),
            Some(observation.value)
        );
    }
}

#[test]
fn smaller_probes_find_a_direction_when_coarse_steps_all_climb() {
    let span = 1u128 << 40;
    let center = span / 2;
    let target = center + span / 8;
    let bounds = [span, 0].repeat(40);
    let cost = |x: &[u128]| {
        assert!(x.iter().skip(1).step_by(2).all(|&v| v == 0));
        // A shallow bowl masks a deeper well along the same direction.
        let active = x.iter().step_by(2);
        if active.clone().all(|&v| v == target) {
            return Ok(1);
        }
        Ok(2 + active
            .map(|v| v.abs_diff(center + span / 160).pow(2))
            .sum::<u128>())
    };
    let run = minimize(&bounds, 100, Some(1), cost).unwrap();
    assert_eq!((run.stop, run.evaluations), (Stop::Target, 13 + 40 + 1));
    assert_eq!(run.input, [target, 0].repeat(40));
    let prefix = minimize(&bounds, 40, None, cost).unwrap();
    assert_eq!(prefix.model.observations(), &run.model.observations()[..40]);
}

#[test]
fn offset_sweep_reuses_the_corner_only_while_measuring_contrasts() {
    let bounds = [80_000; 132];
    let cost = |x: &[u128]| {
        let moved = |step| x.iter().filter(|v| v.abs_diff(40_000) == step).count();
        Ok(if moved(0) == 132 {
            10_000
        } else if moved(40_000) == 132 {
            11_000
        } else if moved(4_000) == 1 && moved(0) == 131 {
            9_990
        } else if moved(36_000) > 0 {
            11_000 + x.iter().filter(|&&v| v == 4_000).count() as u128
        } else {
            10_100
        })
    };
    let run = minimize(&bounds, 180, None, cost).unwrap();
    let points = run.model.observations();
    let rows = &points[13..13 + 128];
    let inactive = (0..132).filter(|&j| rows[0].input[j] == bounds[j]).count();
    assert_eq!(inactive, 5);
    for (j, &bound) in bounds.iter().enumerate() {
        let start = points[3].input[j];
        if rows[0].input[j] == bound {
            assert!(rows.iter().all(|row| row.input[j] == bound));
            assert_eq!(points[141].input[j], start);
        } else {
            assert_eq!(rows.iter().filter(|row| row.input[j] == 4_000).count(), 64);
            assert_eq!(points[141].input[j], start + 10_000);
        }
    }
    let distinct: BTreeSet<_> = points.iter().map(|p| &p.input).collect();
    assert_eq!(distinct.len(), points.len());
}

#[test]
fn leaving_a_stalled_sweep_preserves_the_greedy_winner_and_prefix() {
    let span = 1u128 << 40;
    let center = span / 2;
    let cost = |x: &[u128]| {
        let ends = x.iter().filter(|&&v| v == span || v == 0).count();
        Ok(if x == [center; 40] {
            10
        } else if ends == 1 {
            9
        } else {
            11
        })
    };
    let short = minimize(&[span; 40], 256, None, cost).unwrap();
    let long = minimize(&[span; 40], 300, None, cost).unwrap();
    let rows = long.model.observations();
    assert_eq!(short.model.observations(), &rows[..256]);
    assert_eq!(long.input, short.input);
    assert_eq!(long.value, 9);
    // Once the sweep stops paying, descend from a point elsewhere.
    let moved = |x: &[u128]| x.iter().filter(|&&v| v != center).count();
    assert!(rows[3..200].iter().all(|p| moved(&p.input) <= 8));
    assert_eq!(moved(&rows[256].input), 40);
    assert_eq!(
        rows.iter().map(|p| &p.input).collect::<BTreeSet<_>>().len(),
        300
    );
}

#[test]
fn wide_rough_search_slows_decay_only_after_large_variation() {
    let span = 1u128 << 40;
    for high in [false, true] {
        let run = minimize(&[span; 320], 60, None, |x| {
            let ends = x.iter().filter(|&&v| v == span || v == 0).count();
            Ok(if x == [span / 2; 320] {
                10
            } else if high && ends == 1 {
                if x.contains(&0) {
                    20
                } else {
                    30
                }
            } else {
                11
            })
        })
        .unwrap();
        let steps: Vec<_> = run.model.observations()[48..]
            .iter()
            .map(|p| p.input.iter().map(|v| v.abs_diff(span / 2)).sum::<u128>())
            .collect();
        if high {
            assert!(steps.windows(2).all(|s| s[1] < s[0]));
        } else {
            assert!(steps.iter().all(|&s| s == span / 2));
        }
    }
}

#[test]
fn repeated_fine_probe_abandons_the_incomplete_direction() {
    let bounds = [19, 0].repeat(40);
    let center = [10, 0].repeat(40);
    let changed = |x: &[u128]| x.iter().zip(&center).filter(|(v, c)| v != c).count();
    let mut visited = BTreeSet::new();
    let run = minimize(&bounds, 40, None, |x| {
        assert!(visited.insert(x.to_vec()));
        assert!(x.iter().zip(&bounds).all(|(a, b)| a <= b));
        let penalty = match changed(x) {
            0 => 0,
            1 => 10 + x.iter().zip(&center).position(|(v, c)| v != c).unwrap() % 4,
            _ => 100,
        };
        Ok(u128::MAX - 1000 + penalty as u128)
    })
    .unwrap();
    // Both radii round to one, so later groups repeat earlier probes. A
    // joint step may only follow a complete set of fresh single-axis probes.
    let axes = |x: &[u128]| -> BTreeSet<_> { (0..80).filter(|&j| x[j] != center[j]).collect() };
    let rows: Vec<_> = run.model.observations()[3..]
        .iter()
        .map(|p| axes(&p.input))
        .collect();
    let mut joint = 0;
    for (i, moved) in rows.iter().enumerate() {
        if moved.len() > 1 && rows[i - 1].len() == 1 {
            let probed: BTreeSet<_> = rows[i - 8..i].iter().flatten().copied().collect();
            assert_eq!((moved.len(), moved), (8, &probed));
            joint += 1;
        }
    }
    assert!(joint >= 2);
    assert!(rows.iter().flatten().all(|j| j % 2 == 0));
}

#[test]
fn productive_wide_sweep_keeps_the_original_step() {
    let span = 1u128 << 40;
    let run = minimize(&[span; 320], 60, None, |x| {
        let ends = x.iter().filter(|&&v| v == span || v == 0).count();
        Ok(if x == [span / 2; 320] {
            10
        } else if (1..=6).contains(&ends) {
            10 - ends as u128
        } else if ends == 7 {
            9
        } else {
            11
        })
    })
    .unwrap();
    let rows = run.model.observations();
    // Despite high variation, every post-fit trial beat the midpoint.
    assert_eq!(run.value, 4);
    assert!(rows[13..48].iter().all(|p| p.value < 10));
    assert!(rows[48..]
        .iter()
        .all(|p| p.input.iter().all(|v| v % (span / 2) == 0)));
}

#[test]
fn projected_probes_balance_full_width_axes_and_follow_the_contrast() {
    let center = 1 << 127;
    let span = u128::MAX;
    let bounds = [span, 0].repeat(320);
    let base = span - 1_000;
    let radius = (span as f64 * 0.035).round() as u128;
    let cost = |x: &[u128]| {
        assert!(x.iter().skip(1).step_by(2).all(|&v| v == 0));
        let moved = x.iter().step_by(2).filter(|&&v| v != center).count();
        Ok(if moved == 0 {
            base
        } else if moved == 1 && x.iter().step_by(2).any(|&v| v == 1 || v == span) {
            // Broad single-axis moves are rough, unlike the initial probes.
            base + if x.contains(&1) { 10 } else { 20 }
        } else if moved == 320 && x[0].abs_diff(center) == radius {
            // The balanced rows distinguish just one useful sign.
            base + if x[0] > center { 2 } else { 3 }
        } else if moved > 8 && x[0] > center && x[0] != span {
            base - 1
        } else {
            base + 1
        })
    };
    let run = minimize(&bounds, 100, Some(base - 1), cost).unwrap();
    assert_eq!((run.stop, run.evaluations), (Stop::Target, 64 + 16 + 1));
    let log = run.model.observations();
    for j in (0..bounds.len()).step_by(2) {
        let rows = &log[64..80];
        assert!(rows.iter().all(|r| r.input[j].abs_diff(center) == radius));
        assert_eq!(rows.iter().filter(|r| r.input[j] > center).count(), 8);
    }
    assert!(run.input[0] > center);
    let prefix = minimize(&bounds, 72, None, cost).unwrap();
    assert_eq!(prefix.model.observations(), &log[..72]);
    // Keep the best measurement even if the fitted center loses. The
    // second batch must still explore around that center, with a new radius.
    let walk = minimize(&bounds, 97, None, |x| {
        cost(x).map(|value| if value < base { base + 1 } else { value })
    })
    .unwrap();
    let rows = walk.model.observations();
    assert_eq!(walk.input, rows[0].input);
    assert!(rows[80].value > walk.value);
    assert_eq!(rows[80].input, run.input);
    let next_radius = (span as f64 * (0.035 / (1. + 34. / 320.))).round() as u128;
    for j in (0..bounds.len()).step_by(2) {
        let anchor = rows[80].input[j];
        let batch = &rows[81..97];
        assert!(batch
            .iter()
            .all(|r| r.input[j].abs_diff(anchor) == next_radius));
        assert_eq!(batch.iter().filter(|r| r.input[j] > anchor).count(), 8);
    }
    let mut calls = 0;
    let err = minimize(&bounds, 100, None, |x| {
        calls += 1;
        if calls == 75 {
            Err("probe failed".into())
        } else {
            cost(x)
        }
    })
    .unwrap_err();
    assert_eq!((err.as_str(), calls), ("probe failed", 75));
}

#[test]
fn flat_projection_restarts_locally_without_losing_the_winner() {
    let span = 1u128 << 40;
    let mut seen = BTreeSet::new();
    let run = minimize(&[span; 320], 100, None, |x| {
        assert!(seen.insert(x.to_vec()));
        let ends = x.iter().filter(|&&v| v == span || v == 0).count();
        Ok(if x == [span / 2; 320] {
            10
        } else if ends == 1 {
            if x.contains(&0) {
                20
            } else {
                30
            }
        } else {
            11
        })
    })
    .unwrap();
    let rows = run.model.observations();
    assert!(rows[64..80]
        .iter()
        .all(|p| p.value == 11 && p.input.iter().all(|&v| v != span / 2)));
    // No direction was fitted, so one broad fallback precedes the next group.
    let changed = |i: usize| rows[i].input.iter().filter(|&&v| v != span / 2).count();
    assert!(changed(80) > 1);
    assert_eq!(changed(81), 1);
    assert_eq!(run.input, [span / 2; 320]);
    assert_eq!(seen.len(), 100);
}

#[test]
fn productive_rough_search_postpones_the_projection() {
    let span = 1u128 << 40;
    let run = minimize(&[span; 320], 385, None, |x| {
        let ends = x.iter().filter(|&&v| v == span || v == 0).count();
        Ok(if x == [span / 2; 320] {
            100
        } else if (1..=6).contains(&ends) {
            94 - ends as u128
        } else if ends == 7 {
            93
        } else {
            101
        })
    })
    .unwrap();
    let rows = run.model.observations();
    assert_eq!(run.value, 88);
    // A duplicate coordinate step can already have triggered a random
    // fallback. Identify the first balanced row by its common radius.
    let radius = (span as f64 * 0.035).round() as u128;
    let first = rows
        .iter()
        .position(|p| p.input.iter().all(|v| v.abs_diff(span / 2) == radius));
    assert_eq!(first, Some(384));
}

#[test]
fn projection_rounded_to_the_center_does_not_charge_a_repeat() {
    let mut seen = BTreeSet::new();
    let run = minimize(&[12; 320], 70, None, |x| {
        assert!(seen.insert(x.to_vec()));
        let ends = x.iter().filter(|&&v| v == 0 || v == 12).count();
        Ok(if x == [6; 320] {
            10
        } else if ends == 1 {
            if x.contains(&0) {
                20
            } else {
                30
            }
        } else {
            11
        })
    })
    .unwrap();
    let log = run.model.observations();
    // 3.5% of twelve units rounds to zero. The first projected row
    // repeats the midpoint. Charge only the replacement measurement.
    let changed = |i: usize| log[i].input.iter().filter(|&&v| v != 6).count();
    assert!(changed(64) > 1);
    assert_eq!(changed(65), 1);
    assert_eq!(seen.len(), run.evaluations);
    assert_eq!(run.input, [6; 320]);
}

#[test]
fn repeated_small_gains_can_reopen_an_inconclusive_window() {
    let span = 1u128 << 48;
    let bounds = [span, 0].repeat(320);
    let run = |improvements: usize, budget| {
        let mut call = 0;
        minimize(&bounds, budget, None, |x| {
            call += 1;
            assert!(x.iter().skip(1).step_by(2).all(|&v| v == 0));
            Ok(match call {
                1 => 500,
                2..=13 => 510,
                14..=64 => 501,
                // Both controls have the same range, including the final
                // minimum. Only the count of strict improvements changes.
                65..=256 => 450 + 4 * improvements.saturating_sub(call - 64) as u128,
                _ => 500 + (call % 13) as u128,
            })
        })
        .unwrap()
    };
    // Calls 14 through 256 give 243 chances. At least one strict
    // improvement per 25 calls requires 10 improvements here.
    let short = run(10, 256);
    let long = run(10, 290);
    let rows = long.model.observations();
    assert_eq!(short.model.observations(), &rows[..256]);
    let radius = (span as f64 * 0.045).round() as u128;
    let winner = rows[..256].iter().min_by_key(|p| p.value).unwrap();
    assert_ne!(winner.input, rows[0].input);
    let probes = &rows[256..272];
    for j in (0..bounds.len()).step_by(2) {
        let center = winner.input[j].midpoint(rows[0].input[j]);
        assert!(probes.iter().all(|p| p.input[j].abs_diff(center) == radius));
        assert_eq!(probes.iter().filter(|p| p.input[j] > center).count(), 8);
    }
    assert_eq!(long.value, 450);
    let control = run(9, 257);
    let rows = control.model.observations();
    let winner = rows[..256].iter().min_by_key(|p| p.value).unwrap();
    assert!((0..bounds.len()).step_by(2).any(|j| {
        let center = winner.input[j].midpoint(rows[0].input[j]);
        rows[256].input[j].abs_diff(center) != radius
    }));
}

#[test]
fn a_provisional_step_can_win_but_cannot_bias_the_complete_fit() {
    let span = u128::MAX;
    let base = span - 1_000;
    let run = |budget, preview, target| {
        let mut seen = BTreeSet::new();
        minimize(&[span; 320], budget, target, |x| {
            assert!(seen.insert(x.to_vec()));
            let call = seen.len();
            Ok(match call {
                1 => base,
                2..=13 => base + 1,
                14 => base - 2,
                15..=64 => base + 10,
                // Keep one probe below the midpoint in each of the first
                // two batches so the second center is measured.
                65 | 81 => base - 1,
                128 => preview,
                _ => base + (call % 7) as u128,
            })
        })
        .unwrap()
    };
    let low = run(150, 1, None);
    let high = run(150, span, None);
    let log = low.model.observations();
    assert_eq!(low.value, 1);
    assert_eq!(high.value, base - 2);
    assert_eq!(low.input, log[127].input);
    for (a, b) in log.iter().zip(high.model.observations()) {
        assert_eq!(a.input, b.input);
    }
    let stopped = run(150, 1, Some(1));
    assert_eq!(stopped.stop, Stop::Target);
    assert_eq!(stopped.model.observations(), &log[..128]);
    // The 13 probes before the provisional step and three after it form
    // a single balanced batch around the last measured center.
    for j in 0..320 {
        let origin = log[113].input[j];
        let positive = log[114..127]
            .iter()
            .chain(&log[128..131])
            .filter(|p| p.input[j] > origin)
            .count();
        assert_eq!(positive, 8);
    }
}

#[test]
fn declining_projection_probes_exchange_one_center_for_a_measured_midpoint() {
    let spans: Vec<_> = (0..320)
        .flat_map(|i| [if i % 3 == 0 { u128::MAX } else { 1 << 51 }, 0])
        .collect();
    let run = |decline: bool, budget: usize, blend_cost: u128, target| {
        let mut call = 0;
        let mut seen = BTreeSet::new();
        minimize(&spans, budget, target, |x| {
            assert!(seen.insert(x.to_vec()));
            assert!(x.iter().skip(1).step_by(2).all(|v| *v == 0));
            call += 1;
            let base = u128::MAX - 200;
            Ok(match call {
                1 => base,
                2..=13 => base + 1,
                14 => base - 100,
                15..=64 => base + 10,
                // Both batches lose to the incumbent. The control has
                // four probes beating the midpoint in both batches.
                65..=68 | 81..=83 => base - 10,
                84 if !decline => base - 10,
                65..=96 => base + 10,
                127 => base - 150,
                506 => blend_cost,
                _ => base + (call % 11) as u128,
            })
        })
        .unwrap()
    };
    // 64 + 26 * 17 = 506 is the last complete batch before 512.
    let low = run(true, 530, 1, None);
    let high = run(true, 530, u128::MAX, None);
    let earlier = run(true, 128, 1, None);
    let rows = low.model.observations();
    assert_eq!(earlier.model.observations(), &rows[..128]);
    assert_eq!(low.input, rows[505].input);
    assert_eq!(high.input, rows[126].input);
    for j in 0..spans.len() {
        assert_eq!(
            low.input[j],
            rows[504].input[j].midpoint(rows[436].input[j])
        );
    }
    for (a, b) in rows.iter().zip(high.model.observations()) {
        assert_eq!(a.input, b.input);
    }
    let stopped = run(true, 530, 1, Some(1));
    assert_eq!(stopped.stop, Stop::Target);
    assert_eq!(stopped.model.observations(), &rows[..506]);
    let control = run(false, 97, 1, None);
    assert_ne!(rows[96].input, control.model.observations()[96].input);
}

#[test]
fn delayed_projection_retraces_only_a_strict_center_reversal() {
    let span = 1u128 << 48;
    let bounds = [span, 0].repeat(640);
    let run = |third, budget, probe| {
        let mut call = 0;
        minimize(&bounds, budget, None, |x| {
            call += 1;
            assert!(x.iter().skip(1).step_by(2).all(|&v| v == 0));
            Ok(match call {
                1 => 1000,
                2..=11 => 1001,
                12..=13 => 997,
                14..=384 => 980 + call % 10,
                385 => probe,
                401 => 1050,
                418 => 1020,
                435 => third,
                _ => 1001 + call % 16,
            })
        })
        .unwrap()
    };
    let retreat = run(1021, 451, 1002);
    let tied = run(1020, 451, 1002);
    // A measured improvement before the reversal keeps the original schedule.
    let improved = run(1021, 451, 950);
    assert_eq!(improved.value, 950);
    let productive = improved.model.observations();
    let rows = retreat.model.observations();
    let normal = tied.model.observations();
    assert_eq!(run(1021, 435, 1002).model.observations(), &rows[..435]);
    assert_eq!(retreat.value, 980);
    let t = 51. / 640.;
    let radius = (span as f64 * (0.035 / (1. + 4. * t))).round() as u128;
    let old = (span as f64 * (0.035 / (1. + 2. * t))).round() as u128;
    for j in (0..bounds.len()).step_by(2) {
        assert!(productive[435..451]
            .iter()
            .all(|p| p.input[j].abs_diff(productive[434].input[j]) == old));
        assert_eq!(rows[434].input[j], normal[434].input[j]);
        assert!(rows[435..451]
            .iter()
            .all(|p| p.input[j].abs_diff(rows[417].input[j]) == radius));
        assert!(normal[435..451]
            .iter()
            .all(|p| p.input[j].abs_diff(normal[434].input[j]) == old));
    }
}

#[test]
fn rising_probe_wins_and_a_reversed_fit_regroup_only_after_review() {
    let span = 1_u128 << 48;
    let run = |d: usize, preview: bool, third: u128, rising: bool, budget| {
        let mut call = 0;
        let second = 98 - usize::from(preview);
        let first_probe = if preview { 998 } else { 988 };
        minimize(&[span, 0].repeat(d), budget, None, |x| {
            call += 1;
            assert!(x.iter().skip(1).step_by(2).all(|&v| v == 0));
            Ok(match call {
                1 => 1000,
                2..=13 => 1001,
                14 => 990,
                65 => first_probe,
                n if n == second - 16 => first_probe - 1,
                n if n == second => 986,
                n if n == second + 1 => {
                    if rising {
                        985
                    } else {
                        first_probe - 1
                    }
                }
                n if n == second + 17 => third,
                _ => 1001 + (call % 17) as u128,
            })
        })
        .unwrap()
    };
    for preview in [false, true] {
        for (d, third, rising, balanced) in [
            (640, 997, true, true),
            (640, 986, true, false), // Ties the second center.
            (640, 987, true, false), // Still at least as good as the earlier winner.
            (640, 992, true, false), // Retains over half of the gain.
            (640, 993, true, true),  // Gives back over half, even with an odd gain.
            (640, 997, false, false),
            (512, 997, true, false),
        ] {
            let full = run(d, preview, third, rising, 284);
            let rows = full.model.observations();
            let short = run(d, preview, third, rising, 268);
            assert_eq!(short.model.observations(), &rows[..268]);
            // A provisional evaluation at 128 uses the call saved on the
            // first center. Both paths finish the twelfth batch at 268.
            let decay = if balanced { 4. } else { 2. };
            let t = 204. / d as f64;
            let step = (span as f64 * (0.035 / (1. + decay * t))).round() as u128;
            for j in (0..2 * d).step_by(2) {
                let center = rows[267].input[j];
                for row in &rows[268..] {
                    let v = row.input[j];
                    assert!(v == center.saturating_sub(step) || v == (center + step).min(span));
                }
            }
        }
    }
}

#[test]
fn mixed_spans_take_exact_downhill_steps_in_a_balanced_batch() {
    let bounds = [0, 1 << 39, 1 << 48, 1 << 72, u128::MAX].repeat(80);
    let mut call = 0;
    let run = minimize(&bounds, 81, None, |_| {
        call += 1;
        Ok(match call {
            1 => 1000,
            14 => 990,
            65 => 1010,
            _ => 1001,
        })
    })
    .unwrap();

    // Only the first balanced probe costs nine more. Every active
    // contrast has magnitude nine, pointing away from that probe.
    let rows = run.model.observations();
    let norm = (9.0_f64.powi(2) * 320. / 16.).sqrt();
    for (j, &span) in bounds.iter().enumerate() {
        let mid = span.div_ceil(2);
        let probe = rows[64].input[j];
        let radius = (span as f64 * 0.035).round() as u128;
        assert_eq!(probe.abs_diff(mid), radius);
        let step = (span as f64 * 0.09 * 9. / norm).round() as u128;
        let expected = if probe > mid { mid - step } else { mid + step };
        assert_eq!(rows[80].input[j], expected);
    }
}

#[test]
fn strong_initial_step_requires_a_stall_before_midpoint_recovery() {
    let span = 1u128 << 48;
    let radius = (span as f64 * 0.045).round() as u128;
    for (d, recent_best, worst, switches) in [
        (640, 900, 1000, true),
        (640, 899, 1000, false), // Still making progress.
        (640, 900, 999, false),  // Each recent point still beats the start.
        (512, 900, 1000, false),
    ] {
        let mut call = 0;
        let run = minimize(&vec![span; d], 80, None, |_| {
            call += 1;
            Ok(match call {
                1 => 1000,
                2..=11 => 1010,
                12 => 910, // Nine times the largest individual probe response.
                20 => 900,
                33 => recent_best,
                64 => worst,
                _ => 930,
            })
        })
        .unwrap();
        let rows = run.model.observations();
        let probes = &rows[64..80];
        let balanced = probes
            .iter()
            .all(|p| p.input.iter().all(|&v| v.abs_diff(span / 2) == radius));
        assert_eq!(balanced, switches);
    }
}

#[test]
fn equal_weighted_keys_preserve_distinct_rows_across_wraparound_and_growth() {
    let mut model = Surrogate {
        spans: vec![u128::MAX; 2],
        observations: Vec::new(),
    };
    // Start in the last slot at every power of two up to 1024.
    // Distinct pairs have the same weighted sum modulo 2^128.
    let key = (0..4096u128)
        .find(|&k| Visited::bucket(k, 1024) == 1023)
        .unwrap();
    let point = |n: u128| {
        let y = key + n + 1;
        [key.wrapping_sub(3 * y), y]
    };
    let mut seen = Visited::new(1);
    for n in 0..257 {
        let x = point(n);
        assert_eq!(Visited::key(&x), key);
        assert!(!seen.contains(&model, &x, key));
        assert!(seen.insert(&model, &x, key));
        model.observations.push(Observation {
            input: x.to_vec(),
            value: 1,
            index: None,
        });
        // Duplicates at half load must leave the observation indices intact.
        assert!(!seen.insert(&model, &x, key));
    }
    for n in (0..257).rev() {
        let x = point(n);
        assert!(seen.contains(&model, &x, key));
        assert!(!seen.insert(&model, &x, key));
    }
    assert!(!seen.contains(&model, &point(257), key));
}

#[test]
fn distinct_keys_in_one_bucket_survive_growth() {
    let mut model = Surrogate {
        spans: vec![u128::MAX],
        observations: Vec::new(),
    };
    let mut seen = Visited::new(1);
    let folded_zero = |h: u64| ((h as u128) << 64) | h.rotate_left(23) as u128;
    for h in 0..257 {
        let key = folded_zero(h);
        assert!(seen.insert(&model, &[key], key));
        model.observations.push(Observation {
            input: vec![key],
            value: 1,
            index: None,
        });
    }
    for h in 0..257 {
        let key = folded_zero(h);
        assert!(seen.contains(&model, &[key], key));
        assert!(!seen.insert(&model, &[key], key));
    }
    let missing = folded_zero(257);
    assert!(!seen.contains(&model, &[missing], missing));
}

#[test]
fn sparse_probe_wins_keep_the_preview_and_blend_with_the_incumbent() {
    let span = 1u128 << 48;
    let run = |preview, wins, high, cap| {
        let mut call = 0;
        let second = 98 - usize::from(preview);
        minimize(&vec![span; 640], cap, None, |_| {
            call += 1;
            Ok(match call {
                1 => 1000,
                14 => 990,
                15 => high,
                65 if preview => 991,
                65 => 989,
                n if (second - 16..second - 16 + wins).contains(&n) => 988,
                n if n == second => 994,
                n if n == second + 1 => 987,
                n if n == second + 17 => 992,
                115 if preview => 980,
                132 => 982,
                _ => 1001,
            })
        })
        .unwrap()
    };
    for (preview, count, winner, batches) in [(false, 115, 99, 3), (true, 132, 115, 4)] {
        let full = run(preview, 4, 1017, count + 16);
        let rows = full.model.observations();
        let short = run(preview, 4, 1017, count);
        assert_eq!(short.model.observations(), &rows[..count]);
        let t = (batches * 17) as f64 / 640.;
        let radius = (span as f64 * (0.035 / (1. + 4. * t))).round() as u128;
        for j in 0..640 {
            let center = rows[count - 1].input[j].midpoint(rows[winner - 1].input[j]);
            assert!(rows[count..]
                .iter()
                .all(|p| p.input[j].abs_diff(center) == radius));
        }
        // A fifth improving probe or a gain of exactly half the range keeps the old fit.
        for control in [
            run(preview, 5, 1017, count + 1),
            run(preview, 4, 1016, count + 1),
        ] {
            assert_ne!(control.model.observations()[count].input, rows[count].input);
        }
    }
}

#[test]
fn delayed_sweep_blends_only_after_sustained_then_slowing_progress() {
    let span = 1u128 << 48;
    let run = |wins, last, budget| {
        let mut call = 0;
        minimize(&vec![span; 640], budget, None, |_| {
            call += 1;
            Ok(match call {
                1 => 1000,
                2..=11 => 1001,
                12..=13 => 997,
                n if (129..129 + wins).contains(&n) => 980 - (n - 128) as u128,
                256 => 975,
                383 => last,
                _ => 980 + (call % 10) as u128,
            })
        })
        .unwrap()
    };
    let full = run(4, 971, 400);
    let rows = full.model.observations();
    assert_eq!(run(4, 971, 384).model.observations(), &rows[..384]);
    let radius = (span as f64 * 0.045).round() as u128;
    for j in 0..640 {
        let center = rows[0].input[j].midpoint(rows[382].input[j]);
        assert!(rows[384..]
            .iter()
            .all(|p| p.input[j].abs_diff(center) == radius));
    }
    for control in [run(3, 971, 385), run(4, 970, 385)] {
        let old = (span as f64 * 0.035).round() as u128;
        assert!(control.model.observations()[384]
            .input
            .iter()
            .all(|&x| x.abs_diff(span / 2) == old));
    }
}

#[test]
fn fading_and_renewed_sweeps_keep_different_fractions_of_the_winning_move() {
    let span = 1u128 << 48;
    // Two wins in the fifth window. With equally many in the last
    // window, the gain must reach twice the peak probe response.
    for (gain, final_wins, quarters) in [(2, 1, 2), (4, 1, 2), (2, 2, 0), (3, 2, 0), (4, 2, 3)] {
        let mut call = 0;
        let run = minimize(&[span; 544], 400, None, |_| {
            call += 1;
            Ok(match call {
                1 => 1000,
                2..=11 => 1002,
                12..=13 => 994,
                129 => 976,
                193 => 975,
                257 => 974,
                258 => 975 - gain,
                321 => 974 - gain,
                322 if final_wins == 2 => 973 - gain,
                _ => 980 + call % 11,
            })
        })
        .unwrap();
        let scale = if quarters == 0 { 0.035 } else { 0.05 };
        check_delayed_probes(&run, quarters, scale);
    }
}

fn check_delayed_probes(run: &Minimum, quarters: usize, scale: f64) {
    let span = run.model.spans()[0];
    let radius = (span as f64 * scale).round() as u128;
    for (j, &winner) in run.input.iter().enumerate() {
        let half = (span / 2).midpoint(winner);
        let center = match quarters {
            0 => span / 2,
            2 => half,
            3 => half.midpoint(winner),
            _ => unreachable!(),
        };
        assert!(run.model.observations()[384..]
            .iter()
            .all(|p| p.input[j].abs_diff(center) == radius));
    }
}

#[test]
fn a_late_burst_requires_a_full_window_without_a_new_record() {
    for (early, wins, last, quarters, scale) in [
        (false, 4, 971, 3, 0.035), // A tie leaves the final window empty.
        (false, 4, 970, 0, 0.035), // One new record prevents the switch.
        (false, 3, 971, 0, 0.035),
        (true, 4, 971, 2, 0.045), // The earlier sustained sweep takes priority.
    ] {
        let mut call = 0;
        let run = minimize(&[1 << 48; 544], 400, None, |_| {
            call += 1;
            Ok(match call {
                1 => 1000,
                2..=11 => 1001,
                12..=13 => 997,
                129..=132 if early => 979 - (call - 129),
                n if (197 - wins..197).contains(&n) => 972 + (196 - n),
                320 => 971,
                321 => last,
                _ => 980 + call % 10,
            })
        })
        .unwrap();
        check_delayed_probes(&run, quarters, scale);
    }
}

#[test]
fn a_reversed_burst_regroups_when_progress_slows_or_after_one_more_window() {
    let span = 1u128 << 48;
    // With 545 movable axes it takes 18 batches to reach half a probe per axis.
    let review = 384 + 18 * 17;
    let extended = review + 4 * 17;
    for (burst, next, recent, last, first, later) in [
        (987, 988, 966, 964, 0.04, 0.04),
        (987, 988, 965, 964, 0.035, 0.06), // Exactly half the preceding gain.
        (987, 988, 965, 965, 0.035, 0.04), // Latest center ties the winner.
        (988, 989, 966, 964, 0.035, 0.035), // Insufficient burst.
        (987, 987, 966, 964, 0.035, 0.035), // No reversal.
    ] {
        let mut call = 0;
        let run = minimize(&[span; 545], extended + 16, None, |_| {
            call += 1;
            Ok(match call {
                1 => 1000,
                2..=11 => 1001,
                12..=13 => 997,
                14..=384 => 980 + (call % 10) as u128,
                486 => 990, // End of the sixth batch.
                503 => burst,
                520 => next,
                n if n == review - 4 * 17 => 970,
                n if n == review => recent,
                n if n == extended => last,
                _ => 1001 + (call % 17) as u128,
            })
        })
        .unwrap();
        let rows = run.model.observations();
        for (at, scale) in [(review, first), (extended, later)] {
            let t = (at - 384) as f64 / 545.;
            let decay = if scale == 0.035 { 2. } else { 4. };
            let radius = (span as f64 * (scale / (1. + decay * t))).round() as u128;
            for (j, &center) in rows[at - 1].input.iter().enumerate() {
                for p in &rows[at..at + 16] {
                    let x = p.input[j];
                    assert!(x == center.saturating_sub(radius) || x == (center + radius).min(span));
                }
            }
        }
    }
}

#[test]
fn rough_joint_fits_recover_around_a_measured_winner() {
    let span = 1u128 << 48;
    for (d, gain, start, scale) in [
        (320, 90, 64, 0.015),
        (640, 90, 64, 0.05),
        (640, 10, 96, 0.05),
        (640, 11, 128, 0.05),
    ] {
        let mut call = 0;
        let run = minimize(&vec![span; d], start + 16, None, |_| {
            call += 1;
            Ok(match call {
                1 => 1000,
                2..=11 => 1010,
                12 => 1000 - gain,
                20 if gain > 80 => 900,
                21 => 975,
                31 | 68 => 1006,
                85 => 950,
                _ => 995,
            })
        })
        .unwrap();
        let rows = run.model.observations();
        let radius = (span as f64 * scale).round() as u128;
        let winner = rows[..start].iter().min_by_key(|p| p.value).unwrap();
        assert_ne!(winner.input, rows[0].input);
        for probe in &rows[start..] {
            for (&v, &x) in probe.input.iter().zip(&winner.input) {
                assert!(v == x.saturating_sub(radius) || v == (x + radius).min(span));
            }
        }
    }
}

#[test]
fn after_a_preview_recheck_opposing_centers_and_probe_winners() {
    let span = 1u128 << 48;
    for (second, third, count, at, regroup) in [
        (985, 997, 1, 166, true),  // Strict reversal across all three probe batches.
        (985, 995, 1, 166, false), // A tie with the third probe winner is insufficient.
        (990, 987, 1, 404, true),  // Sparse and worsening probe winners.
        (990, 987, 8, 404, false), // Exactly half improved.
        (990, 987, 9, 404, true),  // Third probe winner retreats after a majority.
    ] {
        let run = |cap| {
            let mut call = 0;
            minimize(&vec![span; 640], cap, None, |_| {
                call += 1;
                Ok(match call {
                    1 => 1000,
                    2..=11 => 1001,
                    12 => 998,
                    14 => 980,
                    65 => 990,
                    81 if count == 1 => 992,
                    81 => 989,
                    n if (82..81 + count).contains(&n) => 997,
                    97 => second,
                    98 => 995,
                    n if (99..98 + count).contains(&n) => 998,
                    114 => third,
                    _ => 1001 + call as u128 % 7,
                })
            })
            .unwrap()
        };
        let full = run(at + 16);
        let rows = full.model.observations();
        assert_eq!(run(at).model.observations(), &rows[..at]);
        let decay = if regroup { 4. } else { 2. };
        let t = (at - 64) as f64 / 640.;
        let radius = (span as f64 * (0.035 / (1. + decay * t))).round() as u128;
        for j in 0..640 {
            let center = rows[at - 1].input[j];
            for row in &rows[at..] {
                let x = row.input[j];
                assert!(x == center.saturating_sub(radius) || x == (center + radius).min(span));
            }
        }
    }
}

#[test]
fn a_weak_joint_fit_waits_for_three_strict_center_losses() {
    let span = 1u128 << 48;
    let review = 64 + 17 * 17; // Half a probe per axis at 544 dimensions.
    for (wins, centers, decay) in [
        (3, [980, 981, 982, 983], 4.),
        (3, [981, 981, 982, 983], 2.), // Only two strict losses.
        (3, [980, 981, 982, 981], 2.), // The last center recovered.
        (4, [980, 981, 982, 983], 2.), // A quarter of the first probes won.
    ] {
        let mut call = 0;
        let run = minimize(&[span; 544], review + 16, None, |_| {
            call += 1;
            Ok(match call {
                1 => 1000,
                2..=11 => 1001,
                12 => 999, // Joint gain equals the largest probe response.
                14 => 980,
                n if (65..65 + wins).contains(&n) => 990,
                81..=84 => 989,
                97 => 989,
                98 => 992,
                114 => 988,
                302 => centers[0],
                319 => centers[1],
                336 => centers[2],
                353 => centers[3],
                _ => 1001 + (call % 7) as u128,
            })
        })
        .unwrap();
        let rows = run.model.observations();
        let t = (review - 64) as f64 / 544.;
        let radius = (span as f64 * (0.035 / (1. + decay * t))).round() as u128;
        for (j, &center) in rows[review - 1].input.iter().enumerate() {
            assert!(rows[review..]
                .iter()
                .all(|p| p.input[j].abs_diff(center) == radius));
        }
    }
}

#[test]
fn uniform_word_probes_match_the_full_width_path() {
    // A trailing fixed coordinate forces the mixed-span path without
    // changing the active axes, their shuffle, or the feedback.
    let d = 320;
    for span in [(1u128 << 48) - 1, u64::MAX as u128] {
        let run = |bounds: &[u128]| {
            let mut call = 0;
            minimize(bounds, 165, None, |_| {
                call += 1;
                Ok(match call {
                    1 => 1000,
                    2..=11 => 1010,
                    12 => 910,
                    20 => 900,
                    21 => 975,
                    31 => 1006,
                    _ => 995 + call % 17,
                })
            })
            .unwrap()
        };
        let mut bounds = vec![span; d];
        let narrow = run(&bounds);
        bounds.push(0);
        let wide = run(&bounds);
        for (a, b) in narrow
            .model
            .observations()
            .iter()
            .zip(wide.model.observations())
        {
            assert_eq!(a.input, b.input[..d]);
            assert_eq!(b.input[d], 0);
        }
    }
}

#[test]
fn an_isolated_axis_gain_can_mask_a_rough_window() {
    let span = u64::MAX as u128;
    // Use a large common offset so floating-point costs would all tie.
    let base = u128::MAX - 2000;
    let radius = (span as f64 * 0.035).round() as u128;
    for (second, high, joint, last, restart) in [
        (8, 1040, 981, 999, true),
        (0, 1040, 981, 999, false),  // No other response.
        (10, 1040, 981, 999, false), // Winner is only twice the runner-up.
        (8, 1024, 981, 999, false),  // Range equals four runner-up changes.
        (8, 1040, 980, 999, false),  // Joint trial ties the winner.
        (8, 1040, 981, 980, false),  // A later trial ties the winner.
    ] {
        let mut call = 0;
        let result = minimize(&[span; 352], 80, None, |_| {
            call += 1;
            let cost = match call {
                4 => 980,
                7 => 1000 - second,
                12 => joint,
                14 => 992,
                15 => high,
                64 => last,
                _ => 1000,
            };
            Ok(base + cost)
        })
        .unwrap();
        let rows = result.model.observations();
        let balanced = rows[3].input.iter().enumerate().all(|(j, &x)| {
            let probes = &rows[64..];
            [x - radius, x + radius]
                .iter()
                .all(|&side| probes.iter().filter(|p| p.input[j] == side).count() == 8)
        });
        assert_eq!(balanced, restart);
        assert_eq!(result.input, rows[3].input);
    }
}

#[test]
fn sparse_reversals_use_the_measured_centers_after_four_batches() {
    let span = 1u128 << 48;
    let check = |deferred: usize, feedback: &[(usize, u128)], controls: &[(usize, u128)]| {
        // The first skipped check is spent during batch four. The second
        // remains reserved for a later blend. Both affect the fit indices.
        let at = 64 + 4 * 17 - usize::from(deferred == 2);
        let mut costs: Vec<u128> = (0..=at + 16).map(|i| 1001 + (i % 7) as u128).collect();
        costs[1] = 1000;
        costs[2..=11].fill(1001);
        costs[12] = 999;
        costs[14] = 980;
        for &(i, value) in feedback {
            costs[i] = value;
        }
        // Override one response at a time to remove a trigger.
        for control in std::iter::once(None).chain(controls.iter().copied().map(Some)) {
            let regroup = control.is_none();
            let mut call = 0;
            let run = minimize(&[span; 576], at + 16, None, |_| {
                call += 1;
                Ok(match control {
                    Some((i, v)) if i == call => v,
                    _ => costs[call],
                })
            })
            .unwrap();
            let rows = run.model.observations();
            let (scale, decay) = match (regroup, deferred) {
                (true, 2) => (0.045, 4.),
                (true, _) => (0.035, 4.),
                _ => (0.035, 2.),
            };
            let radius = (span as f64 * (scale / (1. + decay * 68. / 576.))).round() as u128;
            for (j, &last) in rows[at - 1].input.iter().enumerate() {
                let center = if regroup && deferred == 1 {
                    last.midpoint(rows[13].input[j])
                } else {
                    last
                };
                for row in &rows[at..] {
                    let x = row.input[j];
                    assert!(x == center.saturating_sub(radius) || x == (center + radius).min(span));
                }
            }
        }
    };

    // The second fit reverses. The fourth must set a record.
    check(
        0,
        &[
            (65, 975),
            (66, 991),
            (67, 994),
            (81, 983),
            (82, 978),
            (98, 990),
            (99, 973),
            (115, 979),
            (132, 970),
        ],
        &[(98, 983), (132, 973), (82, 975), (68, 997)],
    );
    // Three deteriorating probe winners. Keep half the displacement
    // toward the prior winner only if no new record intervenes.
    check(
        1,
        &[
            (65, 990),
            (81, 992),
            (97, 998),
            (98, 994),
            (114, 995),
            (132, 990),
        ],
        &[(98, 992), (114, 994), (132, 979)],
    );
    // Neither initial fit was measured. Require all second probes to lose
    // to the midpoint and the third fit to lose to its own probes.
    check(
        2,
        &[(65, 990), (97, 992), (113, 995), (131, 989)],
        &[(81, 1000), (113, 992), (131, 979)],
    );
}

#[test]
fn sparse_recovery_compares_measured_fits_across_a_deferred_center() {
    let span = 1u128 << 48;
    let d = 640;
    for deferred in [false, true] {
        let shift = usize::from(deferred);
        let at = 166 - shift;
        for (fourth, sixth, regroup) in [
            (989, 985, true),
            (988, 985, false), // Ties the fourth-batch preview.
            (989, 990, false), // No gain over the first probe.
            (989, 980, false), // Already caught up to the local winner.
        ] {
            let mut call = 0;
            let run = minimize(&vec![span; d], at + 16, None, |_| {
                call += 1;
                let value = match call {
                    1 => 1000,
                    2..=13 => 1001,
                    14 => 980,
                    65 => 990,
                    66 => 999,
                    81 => 994,
                    82 if !deferred => 998,
                    n if n == 114 - shift => 987,
                    n if n == 128 - shift => 988,
                    n if n == 132 - shift => fourth,
                    n if n == at => sixth,
                    _ => 1002 + call % 7,
                };
                Ok(u128::MAX - 2000 + value as u128)
            })
            .unwrap();
            let rows = run.model.observations();
            let (radius, decay) = if regroup { (0.045, 4.) } else { (0.035, 2.) };
            let step = (span as f64 * (radius / (1. + decay * 102. / d as f64))).round() as u128;
            for (j, &center) in rows[at - 1].input.iter().enumerate() {
                for row in &rows[at..] {
                    let x = row.input[j];
                    assert!(x == center.saturating_sub(step) || x == (center + step).min(span));
                }
            }
        }
    }
}

#[test]
fn a_sparse_pair_needs_two_losses_or_a_confirmed_record() {
    let span = u64::MAX as u128;
    let d = 576;
    // First center, best second probe, second center, extra improving
    // probes and whether to regroup.
    for (first, probe, fit, extra, regroup) in [
        (Some(1004), 1001, 1010, 0, true),
        (Some(1000), 1001, 1010, 0, false), // A tie with the midpoint.
        (Some(1004), 1001, 1001, 0, false), // Fit ties its best probe.
        (Some(1004), 975, 985, 1, true),
        (None, 975, 985, 0, true),        // Keep the first measured center.
        (None, 975, 985, 1, false),       // Three probes beat the midpoint.
        (Some(1004), 975, 985, 0, false), // A lone record.
        (Some(1004), 980, 985, 1, false), // No strict record.
        (Some(1004), 975, 1000, 1, false), // Center retained no gain.
        (Some(1004), 975, 975, 1, false), // Center ties the record.
    ] {
        let at = 98 - usize::from(first.is_none());
        let mut call = 0;
        let run = minimize(&vec![span; d], at + 16, None, |_| {
            call += 1;
            let cost = match call {
                1 => 1000,
                2..=11 => 1001,
                12 => 999,
                14 => 980,
                65 if first.is_none() => 990,
                n if n == at - 16 => probe,
                81 => first.unwrap(),
                n if n == at - 15 && extra > 0 => 997,
                n if n == at => fit,
                _ => 1002 + call % 7,
            };
            Ok(u128::MAX - 2000 + cost as u128)
        })
        .unwrap();
        let rows = run.model.observations();
        let decay = if regroup { 4. } else { 2. };
        let step = (span as f64 * (0.035 / (1. + decay * 34. / d as f64))).round() as u128;
        let winner = if probe < 980 { at - 17 } else { 13 };
        for (j, &latest) in rows[at - 1].input.iter().enumerate() {
            let center = if regroup && probe > 1000 {
                rows[winner].input[j]
            } else if regroup && first.is_some() {
                latest.midpoint(rows[winner].input[j])
            } else {
                latest
            };
            for row in &rows[at..] {
                let x = row.input[j];
                assert!(x == center.saturating_sub(step) || x == (center + step).min(span));
            }
        }
    }
}

#[test]
fn a_sparse_delayed_start_rechecks_the_fourth_center() {
    let span = 1u128 << 48;
    let at = 384 + 4 * 17;
    for (sustained, wins, second, probe, fit, regroup) in [
        (true, 3, 993, 980, 981, true), // Losing fit returns to the incumbent.
        (false, 1, 993, 980, 979, true), // Winning fit keeps the fourth center.
        (true, 3, 993, 980, 980, true), // A tie also returns to the incumbent.
        (false, 4, 993, 980, 979, false), // Too many early probe wins.
        (true, 0, 993, 980, 981, false), // No early wins.
        (false, 3, 993, 975, 979, false), // Tied probe winners.
        (false, 3, 993, 980, 989, false), // Tied fitted centers.
        (true, 3, 995, 980, 981, false), // Tied first and second probe winners.
        (true, 3, 975, 980, 981, false), // Tied second and third probe winners.
        (true, 3, 993, 980, 959, false), // A new record.
    ] {
        let mut call = 0;
        let run = minimize(&[span; 576], at + 16, None, |_| {
            call += 1;
            Ok(match call {
                1 => 1000,
                2..=11 => 1001,
                12..=13 => 997,
                129..=132 if sustained => 970 - (call - 129),
                346 => 960,
                14..=384 => 980 + call % 10,
                n if (385..385 + wins).contains(&n) => 995,
                401 => 999,
                402..=406 => second,
                418 => 990,
                419 => 975,
                435 => 989,
                436 => probe,
                452 => fit,
                _ => 1001 + call % 7,
            })
        })
        .unwrap();
        let rows = run.model.observations();
        let origin = if regroup && fit >= probe { 345 } else { at - 1 };
        let (scale, decay) = match (regroup, sustained) {
            (true, _) => (0.05, 4.),
            (false, true) => (0.045, 4.),
            _ => (0.035, 2.),
        };
        let radius = (span as f64 * (scale / (1. + decay * 68. / 576.))).round() as u128;
        for (j, &center) in rows[origin].input.iter().enumerate() {
            for p in &rows[at..] {
                let x = p.input[j];
                assert!(x == center.saturating_sub(radius) || x == (center + radius).min(span));
            }
        }
    }
}

#[test]
fn a_late_record_can_confirm_a_sparse_provisional_start() {
    let span = u64::MAX as u128;
    let d = 577;
    let batches = 19 + 4; // ceil(577 / 32) and four more complete batches.
    let at = 64 + 17 * batches;
    // First-batch wins, second and third fits, third-batch wins, last fit, new radius.
    for (wins, second, third, count, last, scale) in [
        (1, 995, 978, 3, 955, 0.03), // Third fit beats every earlier trial.
        (2, 995, 978, 3, 955, 0.),   // Two initial wins.
        (1, 995, 980, 3, 955, 0.),   // Third fit only ties the earlier winner.
        (3, 995, 993, 3, 955, 0.04), // Both fits give back most of the probe gain.
        (3, 992, 993, 3, 955, 0.),   // Second fit retains exactly half the gain.
        (3, 995, 990, 3, 955, 0.),   // Third fit ties the first probe winner.
        (3, 995, 993, 2, 955, 0.),   // Fewer probes beat the midpoint.
        (3, 995, 993, 3, 980, 0.),   // Last fit ties the previous record.
    ] {
        let mut call = 0;
        let run = minimize(&[span; 577], at + 16, None, |_| {
            call += 1;
            let cost = match call {
                1 => 1000,
                2..=11 => 1001,
                12 => 998,
                14 => 980,
                n if (65..65 + wins).contains(&n) => 990,
                81..=83 => 984,
                97 => second,
                n if (98..98 + count).contains(&n) => 986,
                114 => third,
                n if n == at => last,
                _ => 1001 + call % 7,
            };
            Ok(u128::MAX - 2000 + cost as u128)
        })
        .unwrap();
        let rows = run.model.observations();
        let t = (at - 64) as f64 / d as f64;
        let radius = if scale == 0. {
            0.035 / (1. + 2. * t)
        } else {
            scale / (1. + 4. * t)
        };
        let step = (span as f64 * radius).round() as u128;
        for (j, &center) in rows[at - 1].input.iter().enumerate() {
            let low = center.saturating_sub(step);
            let high = (center + step).min(span);
            let probes = &rows[at..];
            assert!(probes
                .iter()
                .all(|p| p.input[j] == low || p.input[j] == high));
            if scale > 0. {
                assert_eq!(probes.iter().filter(|p| p.input[j] == low).count(), 8);
            }
        }
    }
}

#[test]
fn six_rising_centers_can_narrow_a_fading_sweep() {
    let span = 1u128 << 48;
    let at = 384 + 6 * 17;
    for (fifth, probe, fit, scale) in [
        (984, 985, 983, 0.035),
        (981, 985, 980, 0.05), // Tied fifth probe and fit.
        (984, 981, 980, 0.05), // Tied probe winners.
        (984, 983, 983, 0.05), // Tied sixth probe and fit.
        (984, 985, 984, 0.05), // No strict improvement in the fit.
        (984, 985, 970, 0.05), // A new record supersedes the older winner.
    ] {
        let mut call = 0;
        let run = minimize(&[span; 576], at + 16, None, |_| {
            call += 1;
            Ok(match call {
                1 => 1000,
                2..=11 => 1001,
                12..=13 => 997,
                129 => 973,
                257 => 972,
                258 => 971,
                14..=384 => 980 + call % 10,
                401 => 998,
                418 => 995,
                435 => 992,
                452 => 989,
                453 => 981,
                469 => fifth,
                470 => probe,
                486 => fit,
                _ => 1002 + call % 7,
            })
        })
        .unwrap();
        let rows = run.model.observations();
        let radius = (span as f64 * (scale / (1. + 4. * 102. / 576.))).round() as u128;
        for (j, &center) in rows[at - 1].input.iter().enumerate() {
            for p in &rows[at..] {
                assert!(
                    p.input[j] == center.saturating_sub(radius)
                        || p.input[j] == (center + radius).min(span)
                );
            }
        }
    }
}

#[test]
fn isolated_records_after_a_strong_middle_keep_most_of_the_winning_move() {
    for (sustained, fifth, last, quarters, scale) in [
        (false, 972, 971, 3, 0.04),
        (false, 973, 971, 0, 0.035), // No fifth-window record.
        (false, 972, 972, 0, 0.035), // No final record.
        (false, 972, 966, 0, 0.035), // The gain did not shrink.
        (true, 972, 971, 2, 0.045),  // Equal late gains keep the halfway start.
        (true, 971, 970, 2, 0.045),  // Smaller final gain.
        (true, 972, 970, 3, 0.045),  // Larger final gain, same radius.
    ] {
        let mut call = 0;
        let run = minimize(&[1 << 48; 544], 400, None, |_| {
            call += 1;
            Ok(match call {
                1 => 1000,
                2..=11 => 1002,
                12..=13 => 994,
                129..=131 if sustained => 976 - (call - 129),
                132 => 973,
                257 => fifth,
                321 => last,
                _ => 980 + call % 11,
            })
        })
        .unwrap();
        check_delayed_probes(&run, quarters, scale);
    }
}

#[test]
fn growing_probe_support_needs_a_fourth_batch_reversal_to_regroup() {
    let span = 1u128 << 48;
    let at = 384 + 4 * 17;
    for (first, third, probe, fit, regroup) in [
        (8, 12, 980, 979, true),  // A probe reversal keeps the winning fit.
        (8, 12, 973, 990, true),  // A fit reversal returns to the incumbent.
        (7, 12, 980, 979, false), // Fewer than half beat the midpoint.
        (8, 10, 980, 979, false), // Support stopped growing.
        (8, 12, 975, 989, false), // Ties are not reversals.
        (8, 12, 959, 990, false), // A probe set a new record.
    ] {
        let mut call = 0;
        let run = minimize(&[span; 576], at + 16, None, |_| {
            call += 1;
            Ok(match call {
                1 => 1000,
                2..=11 => 1001,
                12..=13 => 997,
                346 => 960,
                14..=384 => 980 + call % 10,
                n if (385..385 + first).contains(&n) => 995,
                401 => 999,
                402..=411 => 993,
                418 => 990,
                n if (419..419 + third).contains(&n) => 975,
                435 => 989,
                436 => probe,
                452 => fit,
                _ => 1001 + call % 7,
            })
        })
        .unwrap();
        let rows = run.model.observations();
        let origin = if regroup && fit >= probe { 345 } else { at - 1 };
        let (scale, decay) = if regroup { (0.04, 4.) } else { (0.035, 2.) };
        let radius = (span as f64 * (scale / (1. + decay * 68. / 576.))).round() as u128;
        for (j, &center) in rows[origin].input.iter().enumerate() {
            for p in &rows[at..] {
                let x = p.input[j];
                assert!(x == center.saturating_sub(radius) || x == (center + radius).min(span));
            }
        }
    }
}

#[test]
fn two_record_bursts_after_a_flat_window_favor_the_local_winner() {
    for (bursts, quarters) in [
        ([4, 3, 4], 3),
        ([4, 0, 4], 3),
        ([3, 3, 4], 0),
        ([4, 4, 4], 0),
        ([4, 3, 3], 0),
    ] {
        let mut call = 0;
        let mut low = 980;
        let run = minimize(&[1 << 48; 544], 400, None, |_| {
            call += 1;
            Ok(match call {
                1 => 1000,
                2..=11 => 1003,
                12..=13 => 993,
                193..=384 if (call - 193) % 64 < bursts[(call - 193) / 64] => {
                    low -= 1;
                    low
                }
                _ => 980 + (call % 14) as u128,
            })
        })
        .unwrap();
        check_delayed_probes(&run, quarters, 0.035);
    }
}

#[test]
fn quarter_review_needs_a_flat_window_and_two_record_centers() {
    // The quarter review rounds up from 577 / 64 to ten full batches.
    let span = 1u128 << 48;
    let at = 384 + 17 * 10;
    for (flat, probe, a, b, regroup) in [
        (true, 981, 970, 960, true),
        (false, 981, 970, 960, false),
        (true, 970, 970, 960, false), // The ninth center tied a probe.
        (true, 981, 970, 970, false), // The tenth tied the ninth.
        (true, 981, 985, 960, false), // Only one new low.
    ] {
        let mut call = 0;
        let run = minimize(&[span; 577], at + 16, None, |_| {
            call += 1;
            Ok(match call {
                1 => 1000,
                2..=11 => 1001,
                12..=13 => 997,
                129 if !flat => 979,
                14..=384 => 980 + (call % 10) as u128,
                n if n == at - 18 => probe,
                n if n == at - 17 => a,
                n if n == at => b,
                _ => 1001 + (call % 7) as u128,
            })
        })
        .unwrap();
        let rows = run.model.observations();
        let decay = if regroup { 4. } else { 2. };
        let radius = (span as f64 * (0.035 / (1. + decay * 170. / 577.))).round() as u128;
        for (j, &center) in rows[at - 1].input.iter().enumerate() {
            for p in &rows[at..] {
                let x = p.input[j];
                assert!(x == center.saturating_sub(radius) || x == (center + radius).min(span));
            }
        }
    }
}

#[test]
fn a_late_burst_with_moderate_total_progress_keeps_the_winner() {
    // The peak response P is 4. Both two-window gains may reach 2P.
    for (records, burst, late, quarters, scale) in [
        (4, 5, 8, 3, 0.04),
        (4, 8, 8, 3, 0.04),
        (4, 4, 8, 0, 0.035), // The fourth window only tied P.
        (3, 8, 8, 0, 0.035), // Too few records.
        (4, 9, 8, 0, 0.035), // Middle gain above 2P.
        (4, 8, 9, 0, 0.035), // Recent gain above 2P.
    ] {
        let mut call = 0;
        let run = minimize(&[1 << 48; 544], 400, None, |_| {
            call += 1;
            Ok(match call {
                1 => 1000,
                2..=11 => 1004,
                12..=13 => 990,
                65..=68 => 960 - (call - 64),
                n if (193..193 + records).contains(&n) => 956 - burst + (192 + records - n),
                321 => 956 - burst - late,
                _ => 960 + call % 20,
            })
        })
        .unwrap();
        check_delayed_probes(&run, quarters, scale);
    }
}

#[test]
fn sparse_records_require_progress_and_setbacks_in_both_windows() {
    // P = 4. The range in the first window is too small for a 64-call start.
    // Keep some axes fixed to check that only movable axes count.
    for (d, early, late, high1, high2, gain, spacing, switch) in [
        (288, 2, 3, 5, 5, 5, 8, true),
        (320, 2, 3, 5, 5, 5, 8, true),
        (384, 2, 3, 5, 5, 5, 8, true),
        (385, 2, 3, 5, 5, 5, 8, false),
        (287, 2, 3, 5, 5, 5, 8, false),
        (320, 2, 3, 5, 5, 5, 1, false),
        (320, 2, 2, 5, 5, 5, 7, false),
        (320, 3, 3, 5, 5, 6, 8, false),
        (320, 0, 3, 5, 5, 5, 8, false),
        (320, 2, 0, 5, 5, 5, 8, false),
        (320, 2, 3, 4, 5, 5, 8, false),
        (320, 2, 3, 5, 4, 5, 8, false),
        (320, 2, 2, 5, 5, 4, 8, false),
    ] {
        let span = if d == 384 { u128::MAX } else { 1 << 48 };
        let mut spans = vec![span; d];
        spans.extend([0; 7]);
        let mut call = 0;
        let run = minimize(&spans, 144, None, |_| {
            call += 1;
            Ok(match call {
                1 => 1000,
                4..=11 => 1004,
                15 => 1000 + high1,
                65 => 1000 + high2,
                n if early > 0 && n == 30 => 999,
                n if early >= 2 && n == 30 + spacing => 998,
                n if early == 3 && n == 30 + 2 * spacing => 997,
                n if late > 0 && n == 100 => 999 - gain + late,
                n if late >= 2 && n == 100 + spacing => 998 - gain + late,
                n if late == 3 && n == 100 + 2 * spacing => 1000 - gain,
                _ => 1001,
            })
        })
        .unwrap();
        let rows = run.model.observations();
        assert_eq!(run.evaluations, 144);
        let winner = rows[..128].iter().min_by_key(|p| p.value).unwrap();
        let step = (span as f64 * 0.05).round() as u128;
        let balanced = winner.input[..d].iter().enumerate().all(|(j, &x)| {
            let count = |v| rows[128..].iter().filter(|p| p.input[j] == v).count();
            count(x.saturating_sub(step)) == 8 && count(x.saturating_add(step).min(span)) == 8
        });
        assert_eq!(
            balanced, switch,
            "{d}D, {early} early and {late} late, spacing {spacing}"
        );
        assert!(rows.iter().all(|p| p.input[d..] == [0; 7]));
    }
}

#[test]
fn a_weak_fit_and_a_slow_third_window_recenter_before_the_full_sweep() {
    // P = 4. The initial three measurements span 12. The range
    // on calls 14..64 is too small to arrange an earlier switch.
    for (d, joint, early, wins, high, switch) in [
        (288, 1, 9, 0, 8, true),
        (320, 4, 11, 2, 8, true),
        (384, 1, 10, 1, 8, true),
        (385, 1, 10, 1, 8, false),
        (320, 0, 10, 1, 8, false),
        (320, 5, 10, 1, 8, false),
        (320, 3, 8, 1, 8, false),
        (320, 3, 12, 1, 8, false),
        (320, 3, 10, 3, 8, false),
        (320, 3, 10, 1, 5, false), // Range only reached 4P.
    ] {
        let span = if d == 384 { u128::MAX } else { 1 << 48 };
        let mut spans = vec![span; d];
        spans.extend([0; 4]);
        let mut call = 0;
        let run = minimize(&spans, 208, None, |_| {
            call += 1;
            Ok(match call {
                1 => 1000,
                2..=3 => 1012,
                4..=11 => 1004,
                12..=13 => 1000 - joint,
                99 => 1000 - early,
                129 => 1000 + high,
                n if (133..133 + wins).contains(&n) => 999 - early - (n - 133),
                _ => 1001,
            })
        })
        .unwrap();
        let rows = run.model.observations();
        let winner = rows[..192].iter().min_by_key(|p| p.value).unwrap();
        let step = (span as f64 * 0.035).round() as u128;
        let balanced = winner.input[..d].iter().enumerate().all(|(j, &x)| {
            let center = x.midpoint(rows[0].input[j]);
            let count = |v| rows[192..].iter().filter(|p| p.input[j] == v).count();
            count(center - step) == 8 && count(center + step) == 8
        });
        assert_eq!(balanced, switch, "{d}D, gain {early}, {wins} wins");
        assert!(rows.iter().all(|p| p.input[d..] == [0; 4]));
    }
}

#[test]
fn strong_fit_crossing_half_the_corner_spread_allows_one_more_block() {
    // The largest probe change is one, the spread is twenty and the
    // joint fit gains nine. Require both a gain above ten and a
    // setback exceeding the peak from the best of the first three.
    let span = 1u128 << 48;
    for (late, setback, switch) in [(989, 1002, true), (990, 1002, false), (989, 1001, false)] {
        let mut call = 0;
        let run = minimize(&[span; 544], 88, None, |_| {
            call += 1;
            Ok(match call {
                1 => 1020,
                3 => 1000,
                2..=11 => 1001,
                12 => 991,
                13 => 992,
                24 => setback,
                61 => late,
                69 => 988,
                _ => 995,
            })
        })
        .unwrap();
        let rows = run.model.observations();
        assert_eq!(run.input, rows[68].input);
        let radius = (span as f64 * 0.035).round() as u128;
        let balanced = run.input.iter().enumerate().all(|(j, &v)| {
            let center = rows[0].input[j].midpoint(v);
            rows[72..]
                .iter()
                .all(|p| p.input[j].abs_diff(center) == radius)
        });
        assert_eq!(balanced, switch);
    }
}

#[test]
fn keep_a_winning_preview_only_after_the_third_batch_retreats() {
    let span = 1u128 << 48;
    for (third_probe, fit, flat, regroup) in [
        (971, 950, false, true),
        (971, 950, true, false),  // A flat prefix skipped the preview.
        (970, 950, false, false), // The third probe tied the second center.
        (971, 960, false, false), // The full fit tied the second probe.
        (971, 939, false, false), // The full fit beat the preview.
    ] {
        let mut call = 0;
        let run = minimize(&[span; 544], if flat { 147 } else { 148 }, None, |_| {
            call += 1;
            Ok(match call {
                1 => 1000,
                2..=11 => 1001,
                12 => 998,
                14 => 980,
                65..=66 => 990,
                81 => 960,
                97 => 970,
                98 => third_probe,
                114 => 965,
                115..=127 if flat => 1001,
                128 => 940,
                131 if flat => fit,
                132 => fit,
                _ => 1001 + call % 7,
            })
        })
        .unwrap();
        let rows = run.model.observations();
        let end = if flat { 131 } else { 132 };
        let (center, scale) = if regroup {
            (&rows[127].input, 0.04 / (1. + 4. * 68. / 544.))
        } else {
            (&rows[end - 1].input, 0.035 / (1. + 2. * 68. / 544.))
        };
        let radius = (span as f64 * scale).round() as u128;
        for (j, &x) in center.iter().enumerate() {
            for row in &rows[end..] {
                let v = row.input[j];
                assert!(v == x.saturating_sub(radius) || v == (x + radius).min(span));
            }
        }
    }
}

#[test]
fn delayed_sweeps_distinguish_a_complete_stop_from_small_records() {
    // Each pair is (number of new lows, total decrease) in one 64-call
    // window after call 128. The peak probe response P is four.
    for (windows, quarters, radius) in [
        ([(0, 0), (1, 5), (1, 5), (0, 0)], 3, 0.035),
        ([(0, 0), (1, 4), (1, 5), (0, 0)], 0, 0.035),
        ([(0, 0), (1, 5), (1, 4), (0, 0)], 0, 0.035),
        ([(0, 0), (1, 5), (1, 5), (1, 1)], 0, 0.035),
        // A full stop after two strong windows takes priority over
        // the earlier sustained sweep.
        ([(4, 10), (1, 5), (1, 5), (0, 0)], 3, 0.035),
        // A strong fourth window followed by small improvements.
        ([(0, 0), (4, 9), (1, 1), (2, 2)], 3, 0.035),
        ([(0, 0), (4, 9), (1, 2), (1, 1)], 3, 0.04),
        ([(0, 0), (4, 9), (1, 1), (1, 1)], 0, 0.035),
        ([(0, 0), (4, 8), (1, 1), (2, 2)], 0, 0.035),
        ([(0, 0), (4, 9), (1, 1), (2, 4)], 0, 0.035),
        // Repeated records, middle and recent gains below 2P and P.
        ([(2, 2), (1, 4), (0, 0), (2, 2)], 3, 0.035),
        ([(2, 2), (1, 6), (0, 0), (2, 2)], 0, 0.035),
        ([(2, 2), (1, 4), (0, 0), (2, 4)], 0, 0.035),
        ([(1, 2), (1, 4), (0, 0), (2, 2)], 0, 0.035),
    ] {
        let mut call = 0;
        let mut low = 930;
        let run = minimize(&[1 << 48; 544], 400, None, |_| {
            call += 1;
            Ok(match call {
                1 => 1000,
                2..=11 => 1004,
                12..=13 => 990,
                129..=384 => {
                    let (wins, gain) = windows[(call - 129) / 64];
                    let offset = (call - 129) % 64;
                    if offset < wins {
                        low -= if offset == 0 {
                            gain - wins as u128 + 1
                        } else {
                            1
                        };
                        low
                    } else {
                        930
                    }
                }
                _ => 930 + (call % 20) as u128,
            })
        })
        .unwrap();
        check_delayed_probes(&run, quarters, radius);
    }
}

#[test]
fn equally_sparse_batches_wait_for_three_measured_fits() {
    let span = 1u128 << 48;
    let d = 544;
    // The first fit can be provisional. In that case we need the full
    // fourth fit, even when a partial fourth fit sets a record.
    for (preview, local, extra, third, fourth, flat, switch) in [
        (false, 57, false, 990, 950, false, true),
        (false, 56, false, 990, 950, false, false), // Stale local winner.
        (false, 57, true, 990, 950, false, false),  // Probe support grew.
        (false, 57, false, 995, 950, false, false), // Centers tied.
        (true, 64, false, 960, 950, false, true),
        (true, 64, false, 960, 960, false, false), // No fourth gain.
        (true, 64, false, 960, 950, true, false),  // Skipped preview.
        (true, 64, false, 965, 950, false, false), // Third fit tied its probe.
    ] {
        let end = if preview {
            132 - usize::from(flat)
        } else {
            115
        };
        let mut call = 0;
        let run = minimize(&vec![span; d], end + 16, None, |_| {
            call += 1;
            Ok(match call {
                1 => 1000,
                2..=13 => 1001,
                14 => 990,
                k if k == local => 980,
                65 if preview => 990,
                82 if preview || extra => 997,
                97 if preview => 970,
                98 if !preview => 995,
                99 if preview => 965,
                114 if preview => third,
                115 if !preview => third,
                115..=127 if flat => 1005,
                128 if preview && !flat => 955,
                k if preview && k == end => fourth,
                _ => 1001 + call as u128 % 7,
            })
        })
        .unwrap();
        let rows = run.model.observations();
        let winner = if switch && !preview { local } else { end };
        let decay = if switch { 4. } else { 2. };
        let elapsed = if preview { 68. } else { 51. };
        let radius = (span as f64 * (0.035 / (1. + decay * elapsed / d as f64))).round() as u128;
        for (j, &x) in rows[winner - 1].input.iter().enumerate() {
            let offsets = [x.saturating_sub(radius), (x + radius).min(span)];
            for row in &rows[end..] {
                assert!(offsets.contains(&row.input[j]), "preview={preview} local={local} extra={extra} third={third} fourth={fourth} flat={flat}");
            }
        }
    }
}

#[test]
fn a_corner_probe_that_holds_until_progress_resumes_recenters_at_128() {
    // The best corner costs 980. One axis saves 10. Require a
    // strict joint loss, a setback above the midpoint, a new record
    // after call 64 and more than 4P of subsequent variation.
    for (d, joint, high, last, recent, setback, switch) in [
        (513, 973, 1002, 970, 960, 981, true),
        (544, 973, 1002, 990, 960, 981, true),
        (544, 973, 1002, 990, 956, 991, false), // A setback of 11 beats the gain.
        (512, 973, 1002, 990, 960, 981, false),
        (544, 970, 1002, 990, 960, 981, false),
        (544, 973, 1000, 990, 958, 981, false),
        (544, 973, 1002, 969, 960, 981, false),
        (544, 973, 1002, 990, 970, 981, false),
        (544, 973, 1002, 990, 962, 981, false),
    ] {
        let span = if d == 513 { u128::MAX } else { 1 << 48 };
        let mut spans = vec![span; d];
        spans.extend([0; 4]);
        let mut call = 0;
        let run = minimize(&spans, 145, None, |_| {
            call += 1;
            Ok(match call {
                1 => 1000,
                2 => 1010,
                3 => 980,
                4 => 970,
                5..=11 => setback,
                12..=13 => joint,
                63 => high,
                64 => last,
                98 => recent,
                110 if recent == 970 => 1011, // Keep the range wide even when the record ties.
                129 => 987,                   // One nonzero contrast gives equal step magnitudes.
                _ => 986,
            })
        })
        .unwrap();
        let rows = run.model.observations();
        let step = (span as f64 * 0.035).round() as u128;
        let balanced = rows[97].input[..d].iter().enumerate().all(|(j, &x)| {
            let center = x.midpoint(rows[0].input[j]);
            let count = |v| rows[128..144].iter().filter(|p| p.input[j] == v).count();
            count(center - step) == 8 && count(center + step) == 8
        });
        assert_eq!(
            balanced, switch,
            "{d}D, joint {joint}, high {high}, last {last}, recent {recent}, setback {setback}"
        );
        if switch {
            // Only the first probe costs more. All signs therefore
            // descend away from it with norm sqrt(d / 16).
            let stride = (span as f64 * 0.14 / (d as f64 / 16.).sqrt()).round() as u128;
            for j in 0..d {
                let center = rows[97].input[j].midpoint(rows[0].input[j]);
                let next = if rows[128].input[j] < center {
                    center + stride
                } else {
                    center - stride
                };
                assert_eq!(rows[144].input[j], next);
            }
        }
        assert!(rows.iter().all(|p| p.input[d..] == [0; 4]));
    }
}

#[test]
fn deferred_fits_and_a_delayed_halfway_crossing_change_the_next_batch_only() {
    let span = 1u128 << 48;
    let d = 576;
    for (end, batches, scale, controls) in [
        (
            131,
            4,
            0.035,
            &[(81, 995), (113, 985), (113, 990), (131, 988), (131, 979)][..],
        ),
        (
            200,
            8,
            0.035,
            &[(98, 990), (99, 994), (97, 980), (114, 980), (200, 976)][..],
        ),
        (
            520,
            8,
            0.04,
            &[
                (385, 985),
                (402, 980),
                (419, 980),
                (418, 985),
                (503, 973),
                (520, 972),
                (470, 959),
            ][..],
        ),
    ] {
        for control in std::iter::once(None).chain(controls.iter().copied().map(Some)) {
            let mut call = 0;
            let run = minimize(&vec![span; d], end + 16, None, |_| {
                call += 1;
                if let Some((at, value)) = control {
                    if call == at {
                        return Ok(value);
                    }
                }
                Ok(match (end, call) {
                    (_, 1) => 1000,
                    (_, 2..=11) => 1001,
                    (520, 12..=13) => 997,
                    (520, 346) => 960,
                    (520, 14..=384) => 980 + call as u128 % 10,
                    // Three losing fits, then two winning fits. The
                    // third probe winner crosses halfway back to 960.
                    (520, 385) => 990,
                    (520, 401) => 994,
                    (520, 402) => 985,
                    (520, 418) => 988,
                    (520, 419) => 975,
                    (520, 435) => 984,
                    (520, 436) => 974,
                    (520, 487) => 973,
                    (520, 503 | 504) => 972,
                    (520, 520) => 971,
                    (_, 12..=13) => 1001,
                    (_, 14) => 980,
                    (_, 65) => 995,
                    (_, 81) => 990,
                    // Both initial checks deferred. The third fit
                    // beats the second probe winner but loses to its own.
                    (131, 66) => 998,
                    (131, 97) => 985,
                    (131, 113) => 988,
                    (131, 131) => 989,
                    // First check deferred. A weaker third probe batch
                    // still supplies a record, confirmed at batch eight.
                    (200, 82) => 997,
                    (200, 97) => 986,
                    (200, 98) => 993,
                    (200, 114) => 976,
                    (200, 200) => 970,
                    _ => 1001 + call as u128 % 7,
                })
            })
            .unwrap();
            let rows = run.model.observations();
            let t = (batches * 17) as f64 / d as f64;
            let step = (span as f64 * (scale / (1. + 4. * t))).round() as u128;
            let balanced = rows[end - 1].input.iter().enumerate().all(|(j, &x)| {
                let center = if end == 131 {
                    x.midpoint(rows[13].input[j])
                } else {
                    x
                };
                let count = |v| rows[end..].iter().filter(|p| p.input[j] == v).count();
                count(center.saturating_sub(step)) == 8 && count((center + step).min(span)) == 8
            });
            assert_eq!(
                balanced,
                control.is_none(),
                "review {end}, change {control:?}"
            );
        }
    }
}

// The first window schedules a delayed projection with peak response 5.
// Each following window specifies the number of records and total gain.
fn delayed_windows(windows: &[(usize, u128)]) -> Minimum {
    let end = (windows.len() + 1) * 64;
    let mut call = 0;
    let mut best = 930;
    minimize(&[1 << 48; 545], end + 16, None, |_| {
        call += 1;
        Ok(match call {
            1 => 1000,
            2..=11 => 1005,
            12..=13 => 989,
            14..=64 => 930 + (call % 25) as u128,
            n if n <= end => {
                let (records, gain) = windows[(n - 65) / 64];
                let offset = (n - 65) % 64;
                if offset < records {
                    best -= if offset == 0 {
                        gain - records as u128 + 1
                    } else {
                        1
                    };
                }
                best
            }
            _ => 1000,
        })
    })
    .unwrap()
}

#[test]
fn a_small_third_gain_then_a_flat_window_can_end_the_wait_early() {
    for (windows, switch) in [
        ([(4, 4), (2, 4), (0, 0)], true),
        ([(3, 4), (2, 4), (0, 0)], false),
        ([(4, 4), (1, 4), (0, 0)], false),
        ([(4, 4), (2, 5), (0, 0)], false), // Exactly one peak response.
        ([(4, 4), (2, 4), (1, 1)], false), // The fourth window improved.
    ] {
        let run = delayed_windows(&windows);
        let span = run.model.spans()[0];
        let radius = (span as f64 * 0.04).round() as u128;
        let probes = &run.model.observations()[256..];
        let balanced = run.input.iter().enumerate().all(|(j, &x)| {
            let center = (span / 2).midpoint(x);
            let count = |v| probes.iter().filter(|p| p.input[j] == v).count();
            count(center - radius) == 8 && count(center + radius) == 8
        });
        assert_eq!(balanced, switch, "{windows:?}");
    }
}

#[test]
fn accelerating_records_after_a_slow_start_keep_half_the_displacement() {
    for (second, fifth, sixth, quarters) in [
        (3, (8, 10), 9, 2),
        (3, (7, 10), 9, 3), // Too few fifth-window records.
        (3, (8, 10), 8, 3), // The record counts tied.
        (3, (8, 9), 9, 0),  // Fifth-window gain below twice the peak.
        (4, (8, 10), 9, 0), // The second window was already productive.
    ] {
        let run = delayed_windows(&[(second, 4), (0, 0), (0, 0), fifth, (sixth, 9)]);
        check_delayed_probes(&run, quarters, if quarters == 0 { 0.035 } else { 0.05 });
    }
}

#[test]
fn a_strong_second_window_requires_small_gains_and_frequent_late_records() {
    for (second, fourth, fifth, sixth, switch) in [
        (21, 5, 4, (4, 5), true),
        (20, 5, 4, (4, 5), false), // Initial gain tied four peak responses.
        (21, 6, 4, (4, 5), false), // Middle gain tied twice the peak.
        (21, 5, 4, (4, 6), false), // Recent gain tied twice the peak.
        (21, 5, 3, (4, 5), false),
        (21, 5, 4, (3, 5), false),
    ] {
        let run = delayed_windows(&[(4, second), (1, 4), (1, fourth), (fifth, 4), sixth]);
        if switch {
            check_delayed_probes(&run, 3, 0.04);
        } else {
            check_delayed_probes(&run, 0, 0.035);
        }
    }
}

#[test]
fn a_lone_probe_winner_needs_two_record_fits_at_the_quarter_review() {
    // The review at 577 axes rounds up to ten complete batches.
    let span = 1u128 << 48;
    let end = 64 + 10 * 17;
    for (changed, value) in [
        (0, 0),
        (65, 980),       // The first probe tied the prior winner.
        (66, 999),       // Two first probes beat the midpoint.
        (82, 970),       // The second probe winner tied the first.
        (end - 18, 960), // The ninth fit tied a probe.
        (end - 17, 970), // The ninth fit tied the previous record.
        (end, 960),      // The final fit tied the ninth.
    ] {
        let mut call = 0;
        let run = minimize(&[span; 577], end + 16, None, |_| {
            call += 1;
            Ok(match call {
                n if n == changed => value,
                1 => 1000,
                2..=13 => 1001,
                14 => 980,
                65 => 970,
                82 => 975,
                n if n == end - 17 => 960,
                n if n == end => 950,
                _ => 1001 + (call % 7) as u128,
            })
        })
        .unwrap();
        let rows = run.model.observations();
        let step = (span as f64 * (0.04 / (1. + 4. * 170. / 577.))).round() as u128;
        let balanced = rows[end - 1].input.iter().enumerate().all(|(j, &x)| {
            let count = |v| rows[end..].iter().filter(|p| p.input[j] == v).count();
            count(x.saturating_sub(step)) == 8 && count((x + step).min(span)) == 8
        });
        assert_eq!(balanced, changed == 0, "changed call {changed}");
    }
}

#[test]
fn a_productive_joint_step_rechecks_a_setback_after_a_narrow_start() {
    // The first probe peak is 4. The initial local range is just
    // 13, so only the second window can reach the required range.
    for (d, gain, setback, wins, switch) in [
        (288, 9, 5, 0, true),
        (320, 9, 5, 1, true),
        (384, 9, 5, 1, true),
        (385, 9, 5, 1, false),
        (320, 8, 5, 1, false), // The initial joint gain tied 2P.
        (320, 9, 4, 1, false), // Setback tied P despite a range over 4P.
        (320, 9, 5, 2, false), // Two trials beat the prior winner.
    ] {
        let span = if d == 384 { u128::MAX } else { 1 << 48 };
        let mut call = 0;
        let run = minimize(&vec![span; d], 144, None, |_| {
            call += 1;
            Ok(match call {
                1 => 1000,
                4..=11 => 1004,
                13 => 1000 - gain,
                40 => 988,
                65 => 1000 + setback,
                87 if wins > 0 => 987,
                99 if wins > 1 => 987,
                _ => 1001,
            })
        })
        .unwrap();
        let rows = run.model.observations();
        let winner = rows[..128].iter().min_by_key(|p| p.value).unwrap();
        let step = (span as f64 * 0.035).round() as u128;
        let balanced = winner.input.iter().enumerate().all(|(j, &x)| {
            let count = |v| rows[128..].iter().filter(|p| p.input[j] == v).count();
            count(x.saturating_sub(step)) == 8 && count(x.saturating_add(step).min(span)) == 8
        });
        assert_eq!(
            balanced, switch,
            "{d}D, gain {gain}, setback {setback}, {wins} wins"
        );
    }
}

#[test]
fn a_sparse_sweep_can_stall_after_a_weak_joint_fit() {
    let span = 1u128 << 48;
    let radius = (span as f64 * 0.04).round() as u128;
    for (d, fit, setback, low, last, switch) in [
        (544, 995, 1041, 979, 979, true),
        (512, 995, 1041, 979, 979, false),
        (544, 994, 1041, 979, 979, false), // Fit gained over half a peak.
        (544, 995, 1040, 979, 979, false), // Setback tied four peaks.
        (544, 995, 1041, 980, 980, false), // Improvement tied two peaks.
        (544, 995, 1041, 979, 978, false), // A record in the last window.
    ] {
        let mut call = 0;
        let run = minimize(&vec![span; d], 272, None, |_| {
            call += 1;
            Ok(match call {
                2..=11 => 1010,
                12 => fit,
                80 => setback,
                165 => low,
                256 => last,
                _ => 1000,
            })
        })
        .unwrap();
        let probes = &run.model.observations()[256..];
        let balanced = run.input.iter().enumerate().all(|(j, &x)| {
            let center = (span / 2).midpoint(x);
            let count = |v| probes.iter().filter(|p| p.input[j] == v).count();
            count(center - radius) == 8 && count(center + radius) == 8
        });
        assert_eq!(balanced, switch, "{d} {fit} {setback} {low} {last}");
    }
}

#[test]
fn midpoint_probes_use_the_rate_of_records_before_a_delayed_start() {
    // The peak response is 5. The two middle windows may gain at most
    // half a peak after a stop, and the last two less than two peaks.
    for (windows, scale) in [
        ([(1, 6), (0, 0), (2, 2), (2, 4), (2, 5)], 0.04),
        ([(1, 6), (1, 1), (1, 1), (2, 4), (2, 5)], 0.035),
        ([(1, 6), (0, 0), (2, 3), (2, 4), (2, 5)], 0.035),
        ([(1, 6), (0, 0), (2, 2), (2, 4), (2, 6)], 0.035),
        ([(1, 6), (0, 0), (2, 2), (2, 4), (1, 5)], 0.035),
        ([(4, 11); 5], 0.05),
        ([(4, 11), (3, 11), (4, 11), (4, 11), (4, 11)], 0.035),
    ] {
        let run = delayed_windows(&windows);
        check_delayed_probes(&run, 0, scale);
        for axis in 0..run.input.len() {
            let above = run.model.observations()[384..]
                .iter()
                .filter(|p| p.input[axis] > run.model.spans()[axis] / 2)
                .count();
            if scale != 0.035 {
                assert_eq!(above, 8);
            }
        }
    }
}

#[test]
fn rising_records_after_two_flat_windows_keep_half_the_displacement() {
    for (second, third, fourth, sixth, quarters, radius) in [
        (0, 0, 0, 4, 2, 0.045),
        (0, 0, 1, 4, 2, 0.045),
        (0, 0, 0, 3, 0, 0.035), // The final record counts tied.
        (1, 0, 0, 4, 0, 0.035), // One record interrupted the stall.
        (0, 1, 0, 4, 0, 0.035),
    ] {
        let run = delayed_windows(&[(second, 1), (third, 1), (fourth, 1), (3, 5), (sixth, 6)]);
        check_delayed_probes(&run, quarters, radius);
    }
}

#[test]
fn a_shorter_recovery_step_must_leave_room_for_the_second_batch() {
    let d = 640;
    for span in [15u128, 1 << 48] {
        let mut call = 0;
        let run = minimize(&vec![span; d], 289, None, |_| {
            call += 1;
            Ok(match call {
                1 => 10000,
                2..=11 => 10100,
                12 => 9850,
                13 => 10000,
                14 => 9700,
                15..=64 => 9000,
                65..=128 => 8975,
                129..=134 => 8975 - 10 * (call - 128),
                135..=192 => 8915,
                193..=198 => 8915 - 50 * (call - 192),
                199..=256 => 8615,
                _ => 9000 + call,
            })
        })
        .unwrap();
        let rows = run.model.observations();
        // On the coarse grid the shorter radius would already round to
        // zero. The wider schedule keeps both probe directions available.
        let radius = if span == 15 { 0.045 } else { 0.035 };
        let step = (span as f64 * (radius / (1. + 4. * 17. / d as f64))).round() as u128;
        assert!(step > 0);
        for (j, &center) in rows[272].input.iter().enumerate() {
            for row in &rows[273..] {
                let x = row.input[j];
                assert!(x == center.saturating_sub(step) || x == (center + step).min(span));
            }
        }
    }
}

#[test]
fn a_lone_early_gain_then_frequent_records_can_extend_the_sign_cycle() {
    for (second, third, last, radius) in [
        (1, 3, 4, 0.045),
        (1, 4, 4, 0.05),
        (0, 4, 4, 0.035), // No isolated gain.
        (2, 4, 4, 0.035), // Repeated early gains.
        (1, 4, 3, 0.035), // Fewer records in the final window.
    ] {
        let run = delayed_windows(&[(second, 4), (third, 4), (4, 4), (4, 4), (last, 4)]);
        check_delayed_probes(&run, 0, radius);
    }
}

#[test]
fn a_smaller_gain_with_sustained_records_then_a_stop_restarts_halfway() {
    let span = 1u128 << 48;
    for (second, third, drop, last, switch) in [
        (4, 4, 3, 0, true),
        (4, 5, 3, 0, true),
        (3, 4, 3, 0, false), // Too few records in the second window.
        (4, 3, 3, 0, false), // Fewer records in the third window.
        (4, 4, 4, 0, false), // The gains tied.
        (4, 4, 3, 1, false), // One final record.
    ] {
        let mut call = 0u128;
        let run = minimize(&[span; 545], 272, None, |_| {
            call += 1;
            Ok(match call {
                1 => 1000,
                2..=11 => 1010,
                12..=13 => 985,
                14 => 955,
                15..=64 => 893,
                65..=128 => 893 - 4 * (call - 64).min(second),
                129..=192 => 893 - 4 * second - drop * (call - 128).min(third),
                193..=256 => 893 - 4 * second - drop * third - last,
                _ => 1000,
            })
        })
        .unwrap();
        let probes = &run.model.observations()[256..];
        let radius = (span as f64 * if switch { 0.035 } else { 0.045 }).round() as u128;
        for (j, &x) in run.input.iter().enumerate() {
            let center = if switch {
                (span / 2).midpoint(x)
            } else {
                span / 2
            };
            assert!(probes.iter().all(|p| p.input[j].abs_diff(center) == radius));
        }
    }
}

#[test]
fn a_weak_first_fit_and_a_confirmed_fourth_fit_choose_different_centers() {
    let span = 1u128 << 48;
    const D: usize = 576;
    // The first fit loses narrowly in an entirely uphill batch.
    // The fourth fit instead confirms progress after two deferred fits.
    for (at, override_call, cost, regroup) in [
        (81, 0, 0, true),
        (81, 2, 1000, false),  // No corner beat the midpoint.
        (81, 65, 1000, false), // One probe tied the midpoint.
        (81, 81, 1001, false), // Fit tied the best probe.
        (131, 0, 0, true),
        (131, 113, 990, false), // Third fit tied the first probe winner.
        (131, 131, 980, true),  // Tied the local winner, so retain the wider recovery.
    ] {
        let mut call = 0;
        let run = minimize(&[span; D], at + 16, None, |_| {
            call += 1;
            Ok(match call {
                i if i == override_call => cost,
                1 => 1000,
                2 if at == 81 => 999,
                2..=11 => 1001,
                12 => 999,
                14 => 980,
                65 if at == 81 => 1001,
                81 if at == 81 => 1002,
                65 => 990,
                97 => 984,
                113 => 988,
                131 => 975,
                _ => 1003 + (call % 7) as u128,
            })
        })
        .unwrap();
        let rows = run.model.observations();
        let batches = if at == 81 { 1 } else { 4 };
        let decay = if regroup { 4. } else { 2. };
        let radius = if override_call == 131 { 0.045 } else { 0.035 };
        let step = (span as f64 * (radius / (1. + decay * (17 * batches) as f64 / D as f64)))
            .round() as u128;
        for (j, &latest) in rows[at - 1].input.iter().enumerate() {
            let center = if regroup && at == 81 {
                rows[0].input[j].midpoint(rows[13].input[j])
            } else {
                latest
            };
            for row in &rows[at..] {
                let x = row.input[j];
                assert!(
                    x == center.saturating_sub(step) || x == (center + step).min(span),
                    "at {at} override {override_call}"
                );
            }
        }
    }
}

#[test]
fn a_two_sided_reversal_after_uphill_corner_trials_probes_the_midpoint() {
    // The lower corner costs 970. All eight axes and both fitted steps
    // are uphill by at most five. A later gain and loss must each beat
    // the largest axis response, even if the range is below twenty.
    for (d, axis, joint, low, high, switch) in [
        (576, 971, 971, 964, 976, true),
        (512, 971, 971, 964, 976, false),
        (576, 970, 971, 964, 976, false),
        (576, 971, 970, 964, 976, false),
        (576, 971, 971, 965, 976, false),
        (576, 971, 971, 964, 975, false),
    ] {
        let span = 1u128 << 56;
        let mut call = 0;
        let result = minimize(&vec![span; d], 80, None, |_| {
            call += 1;
            Ok(match call {
                1 => 1000,
                2 => 970,
                3 => 990,
                4 => axis,
                5..=11 => 975,
                12..=13 => joint,
                34 => low,
                42 => high,
                _ => 972,
            })
        })
        .unwrap();
        let rows = result.model.observations();
        let step = (span as f64 * 0.045).round() as u128;
        let balanced = (0..d).all(|j| {
            [span / 2 - step, span / 2 + step]
                .iter()
                .all(|&x| rows[64..].iter().filter(|p| p.input[j] == x).count() == 8)
        });
        assert_eq!(balanced, switch, "{d}D {axis} {joint} {low} {high}");
    }
}

#[test]
fn delayed_fits_crossing_the_first_probe_winner_can_regroup_on_a_probe_reversal() {
    let span = 1u128 << 48;
    for (second, third, fit, regroup) in [
        (990, 992, 994, true),
        (992, 992, 994, false), // Probe winner tied.
        (990, 992, 992, false), // Latest fit caught its own probe.
        (990, 992, 995, false), // First probe winner still leads the fits.
        (970, 992, 994, false), // Second probe beat the local winner.
    ] {
        let mut call = 0;
        let run = minimize(&[span; 576], 451, None, |_| {
            call += 1;
            Ok(match call {
                1 => 1000,
                2..=11 => 1001,
                12..=13 => 997,
                14..=384 => 980 + call % 10,
                385 => 995,
                401 => 999,
                402 => second,
                418 => 996,
                419 => third,
                435 => fit,
                _ => 1001 + call % 7,
            })
        })
        .unwrap();
        let rows = run.model.observations();
        let (radius, decay) = if regroup { (0.045, 4.) } else { (0.035, 2.) };
        let step = (span as f64 * (radius / (1. + decay * 51. / 576.))).round() as u128;
        for (j, &center) in rows[434].input.iter().enumerate() {
            for p in &rows[435..] {
                let x = p.input[j];
                assert!(x == center.saturating_sub(step) || x == (center + step).min(span));
            }
        }
    }
}

#[test]
fn early_reviews_distinguish_reversals_from_new_records() {
    let span = 1u128 << 48;
    const D: usize = 576;
    // The initial local winner is call 54. The first scenario measures
    // all fits. The others defer the first fit and preview at call 128.
    for (batch, at, radius, change, cost) in [
        (1, 81, 0.05, 81, 998),    // Fit tied the early joint winner.
        (1, 81, 0.05, 81, 990),    // Fit retained exactly half the local gain.
        (3, 114, 0.04, 114, 1000), // Third center tied the midpoint.
        (6, 166, 0.04, 127, 965),  // Earlier tie prevents a preview record.
        (6, 166, 0.04, 129, 965),  // Later tie in the preview batch.
        (12, 268, 0.04, 268, 970), // Latest fit only tied the record.
        (16, 336, 0.04, 114, 997), // Third fit did not improve.
        (16, 336, 0.04, 132, 994), // Fourth fit tied the third fit.
        (16, 336, 0.04, 335, 959), // Last record came from a probe.
    ] {
        for switch in [true, false] {
            let mut call = 0;
            let run = minimize(&[span; D], at + 17, None, |_| {
                call += 1;
                Ok(match call {
                    i if !switch && i == change => cost,
                    1 => 1000,
                    2..=11 => 1001,
                    12 => 998,
                    54 => 980,
                    81 if batch == 1 => 992,
                    65 if batch == 6 => 997,
                    65..=73 if batch == 16 => 995,
                    65..=66 if batch == 3 || batch == 12 => 995,
                    81 if batch == 6 => 975,
                    82 if batch == 6 => 990,
                    81..=92 if batch == 16 => 985,
                    81..=82 if batch == 3 || batch == 12 => 990,
                    97 if batch == 12 => 984,
                    97 => 997,
                    98 if batch == 6 => 973,
                    98 if batch == 12 => 982,
                    98 => 991,
                    114 if batch == 3 => 1004,
                    114 if batch == 6 => 976,
                    114 if batch == 12 => 987,
                    114 => 994,
                    115 => 993,
                    128 if batch == 6 => 965,
                    132 if batch == 6 => 970,
                    132 if batch == 16 => 992,
                    156 if batch == 6 => 960,
                    166 if batch == 6 => 975,
                    149 => 970,
                    268 if batch == 12 => 960,
                    319 => 960,
                    _ => 1003 + (call % 7) as u128,
                })
            })
            .unwrap();
            let rows = run.model.observations();
            let (r, decay) = if switch { (radius, 4.) } else { (0.035, 2.) };
            let step =
                (span as f64 * r / (1. + decay * (17 * batch) as f64 / D as f64)).round() as u128;
            for (j, &latest) in rows[at - 1].input.iter().enumerate() {
                let center = match (switch, batch) {
                    (true, 1) => rows[53].input[j],
                    (true, 6) => latest.midpoint(rows[155].input[j]),
                    _ => latest,
                };
                for (i, row) in rows
                    .iter()
                    .enumerate()
                    .skip(at)
                    .filter(|(i, _)| *i != 127)
                    .take(16)
                {
                    let x = row.input[j];
                    assert!(
                        x == center.saturating_sub(step) || x == (center + step).min(span),
                        "batch {batch} call {i} switch {switch} control {change}"
                    );
                }
            }
        }
    }
}

#[test]
fn scaled_coordinate_step_preserves_the_word_boundary() {
    // With 384 axes the slow period is 256. At call 49 the multiplier
    // is (1 - 0.5 * 48 / 256) / 2 = 29 / 64. Choose spans one floating
    // point spacing apart so the middle step is exactly 2^64.
    let middle = (1u128 << 70) / 29;
    for span in [middle - 8192, middle, middle + 8192] {
        let center = [span / 2; 384];
        let run = minimize(&[span; 384], 49, None, |x| {
            let ends = x.iter().filter(|&&v| v == span || v == 0).count();
            Ok(if x == center {
                10
            } else if ends == 1 {
                if x.contains(&0) {
                    20
                } else {
                    30
                }
            } else {
                11
            })
        })
        .unwrap();
        let step = run.model.observations()[48]
            .input
            .iter()
            .map(|v| v.abs_diff(span / 2))
            .sum::<u128>();
        let expected = (span as f64 * (29. / 64.)) as u128;
        assert_eq!(expected.cmp(&(1u128 << 64)), span.cmp(&middle));
        assert_eq!(step, expected);
    }
}

#[test]
fn several_confirmations_of_one_record_do_not_count_as_continued_progress() {
    for (end, second, switch) in [
        (64, 986, true),  // A second measurement confirms the new low.
        (64, 987, true),  // It only beat the previous window.
        (64, 985, false), // Two distinct new records.
        (63, 986, false), // The first window ended off its low.
        (64, 988, false), // One improvement uses the original winner-only rule.
    ] {
        let span = 1u128 << 48;
        let mut call = 0;
        let run = minimize(&[span; 320], 144, None, |_| {
            call += 1;
            Ok(match call {
                i if i == end => 988,
                1 => 1000,
                4..=11 => 1004,
                13 => 991,
                65 => 1005,
                83 => 986,
                90 => second,
                _ => 1001,
            })
        })
        .unwrap();
        let rows = run.model.observations();
        let step = (span as f64 * 0.045).round() as u128;
        let balanced = rows[82].input.iter().enumerate().all(|(j, &x)| {
            let center = x.midpoint(span / 2);
            [center - step, center + step]
                .iter()
                .all(|&v| rows[128..].iter().filter(|p| p.input[j] == v).count() == 8)
        });
        assert_eq!(balanced, switch, "window end {end}, second trial {second}");
    }
}

#[test]
fn early_batch_recoveries_respect_probe_fit_and_preview_ties() {
    const D: usize = 576;
    let span = 1u128 << 48;
    // Perturb one observation at a time. The middle three cases with
    // the skipped fit still spend call 128 on a provisional center.
    for (batch, at, radius, change, tie) in [
        (1, 81, 0.035, 81, 990),   // First fit retained half the gain.
        (3, 114, 0.045, 114, 970), // Third fit tied the second probe winner.
        (3, 114, 0.035, 114, 966), // Third fit tied its own probe winner.
        (4, 132, 0.04, 128, 975),  // Preview tied the preceding record.
        (6, 166, 0.04, 166, 960),  // Last fit tied the fifth.
    ] {
        for switch in [true, false] {
            let mut call = 0;
            let run = minimize(&[span; D], at + 17, None, |_| {
                call += 1;
                Ok(match call {
                    i if !switch && i == change => tie,
                    1 => 1000,
                    2..=11 => 1001,
                    64 if batch == 1 => 980,
                    38 if batch != 1 => 980,
                    81 if batch == 1 => 996,
                    98 if batch == 6 => 975,
                    115 if batch == 6 => 970,
                    149 if batch == 6 => 960,
                    166 if batch == 6 => 965,
                    65..=66 if batch == 3 || batch == 4 => 994,
                    81..=82 if batch == 4 => 995,
                    97 if batch == 4 => 977,
                    114 if batch == 4 => 975,
                    128 if batch == 4 => 972,
                    132 if batch == 4 => 969,
                    81..=83 if batch == 3 => 970,
                    97 if batch == 3 => 985,
                    98..=101 if batch == 3 && radius == 0.035 => 966,
                    98..=107 if batch == 3 && radius == 0.045 => 978,
                    114 if batch == 3 && radius == 0.035 => 969,
                    114 if batch == 3 => 975,
                    _ => 1003 + (call % 7) as u128,
                })
            })
            .unwrap();
            let rows = run.model.observations();
            let (r, decay) = if switch { (radius, 4.) } else { (0.035, 2.) };
            let step =
                (span as f64 * r / (1. + decay * (17 * batch) as f64 / D as f64)).round() as u128;
            for (j, &latest) in rows[at - 1].input.iter().enumerate() {
                let center = match (switch, batch) {
                    (true, 1) => latest.midpoint(rows[63].input[j]),
                    (true, 6) => rows[148].input[j],
                    _ => latest,
                };
                for (_, row) in rows
                    .iter()
                    .enumerate()
                    .skip(at)
                    .filter(|(i, _)| *i != 127)
                    .take(16)
                {
                    let x = row.input[j];
                    assert!(
                        x == center.saturating_sub(step) || x == (center + step).min(span),
                        "at {at}, radius {radius}, switch {switch}, change {change} = {tie}"
                    );
                }
            }
        }
    }
}

#[test]
fn a_stall_after_uneven_gains_uses_the_order_of_the_last_two_gains() {
    // P = 10. Four records in window four and two in window five.
    for (fourth, fifth, last, quarters, radius) in [
        (4, 11, 0, 2, 0.04),
        (11, 4, 0, 2, 0.045),
        (5, 11, 0, 0, 0.035), // Tied P/2.
        (4, 10, 0, 0, 0.035), // Tied P.
        (4, 11, 1, 0, 0.035), // Another record in window six.
    ] {
        let mut call = 0u128;
        let run = minimize(&[1 << 48; 545], 400, None, |_| {
            call += 1;
            Ok(match call {
                1 => 2000,
                2..=11 => 2010,
                12..=13 => 1978,
                14..=64 => 1860 + 2 * (call % 25),
                65..=128 => 1860 - 5 * (call - 64).min(4),
                129..=192 => 1838,
                193..=256 => 1838 - fourth + 4 - (call - 192).min(4),
                257..=320 => 1838 - fourth - fifth + 2 - (call - 256).min(2),
                321..=384 => 1838 - fourth - fifth - last,
                _ => 2000,
            })
        })
        .unwrap();
        check_delayed_probes(&run, quarters, radius);
    }
}

#[test]
fn a_narrow_corner_sweep_needs_repeated_large_setbacks() {
    let span = 1u128 << 48;
    // P = 10. A single observation beyond the range bound is insufficient.
    for (at, cost, switch) in [
        (126, 1041, true),
        (126, 1040, false),
        (80, 1000, false),
        (12, 990, false), // The joint gain must exceed P.
        (98, 973, false), // No further progress.
    ] {
        let mut call = 0;
        let run = minimize(&[span; 640], 144, None, |_| {
            call += 1;
            Ok(match call {
                i if i == at => cost,
                1 => 1100,
                2 => 1015,
                3 => 1000,
                4 => 990,
                5..=11 => 1004,
                12 => 985,
                13 => 995,
                52 => 973,
                80 | 126 => 1050,
                98 => 965,
                _ => 979 + (call % 13) as u128,
            })
        })
        .unwrap();
        let rows = run.model.observations();
        let step = (span as f64 * 0.035).round() as u128;
        let balanced = rows[97].input.iter().enumerate().all(|(j, &x)| {
            let center = x.midpoint(span / 2);
            [center - step, center + step]
                .iter()
                .all(|&v| rows[128..].iter().filter(|p| p.input[j] == v).count() == 8)
        });
        assert_eq!(balanced, switch, "call {at}, cost {cost}");
    }
}

#[test]
fn a_failed_joint_step_and_a_winning_preview_use_different_anchors() {
    let span = 1u128 << 48;
    for (at, change, value, switch) in [
        (81, 81, 1002, true),
        (81, 81, 1000, false), // Fit tied the midpoint.
        (81, 65, 1002, false), // Probe tied the fit.
        (81, 13, 1001, false), // Joint step tied a corner.
        (132, 132, 962, true),
        (132, 114, 980, false), // Third fit tied the local winner.
        (132, 98, 990, false),  // Third probe tied the second batch low.
        (132, 132, 975, false), // Full fit tied the second fit.
    ] {
        let mut call = 0;
        let run = minimize(&[span; 640], at + 16, None, |_| {
            call += 1;
            Ok(match call {
                i if i == change => value,
                1 => 1000,
                2..=11 => 1001,
                12..=13 => 1004,
                51 => 980,
                81 if at == 81 => 1002,
                65..=67 if at == 132 => 995,
                81..=84 if at == 132 => 990,
                97 => 975,
                98..=106 => 992,
                114 => 985,
                128 => 955,
                132 => 962,
                _ => 1005 + (call % 7) as u128,
            })
        })
        .unwrap();
        let rows = run.model.observations();
        let (batch, radius) = if at == 81 { (1, 0.035) } else { (4, 0.04) };
        let step = (span as f64 * (radius / (1. + 4. * 17. * batch as f64 / 640.))).round() as u128;
        let balanced = (0..640).all(|j| {
            let center = if at == 81 {
                rows[50].input[j]
            } else {
                rows[127].input[j].midpoint(rows[131].input[j])
            };
            [center.saturating_sub(step), (center + step).min(span)]
                .iter()
                .all(|&v| rows[at..].iter().filter(|p| p.input[j] == v).count() == 8)
        });
        assert_eq!(balanced, switch, "at {at}, call {change}, cost {value}");
    }
}

#[test]
fn a_weak_second_fit_can_recover_a_surviving_local_winner() {
    const D: usize = 576;
    let span = 1u128 << 48;
    // On the short path the first fit was skipped. The delayed
    // projection measured both centers before this review.
    for (at, change, value, switch) in [
        (97, 97, 988, true),
        (97, 97, 986, false),  // Fit tied the first probe winner.
        (97, 97, 990, false),  // Fit tied its own probe winner.
        (97, 85, 1000, false), // Support only doubled.
        (97, 65, 980, false),  // First probe retained half the gain.
        (418, 418, 997, true),
        (418, 418, 995, false), // Retained an eighth of the local gain.
        (418, 418, 998, false), // The two fits tied.
        (418, 393, 993, false), // A majority beat the midpoint.
        (418, 368, 960, false), // The winner was too early.
    ] {
        let mut call = 0;
        let run = minimize(&[span; D], at + 16, None, |_| {
            call += 1;
            Ok(match call {
                i if i == change => value,
                1 => 1000,
                2..=11 => 1001,
                38 if at == 97 => 960,
                65..=66 if at == 97 => 986,
                81..=85 if at == 97 => 990,
                97 if at == 97 => 988,
                12..=13 if at == 418 => 997,
                369 => 960,
                14..=384 if at == 418 => 980 + (call % 10) as u128,
                385..=392 => 992,
                401 => 998,
                402..=416 => 993,
                418 => 997,
                _ => 1001 + (call % 7) as u128,
            })
        })
        .unwrap();
        let radius = if at == 97 { 0.04 } else { 0.045 };
        let step = (span as f64 * (radius / (1. + 4. * 34. / D as f64))).round() as u128;
        let probes = &run.model.observations()[at..];
        let balanced = run.input.iter().enumerate().all(|(j, &x)| {
            let center = if at == 97 { x } else { x.midpoint(span / 2) };
            [center.saturating_sub(step), (center + step).min(span)]
                .iter()
                .all(|&v| probes.iter().filter(|p| p.input[j] == v).count() == 8)
        });
        assert_eq!(balanced, switch, "at {at}, call {change}, cost {value}");
    }
}

#[test]
fn uniform_fits_match_full_width_steps_across_the_signed_limit() {
    // One pinned trailing coordinate forces the general arithmetic
    // without changing the active axes or their shuffle.
    let limit = (i64::MAX / 2) as u128;
    for span in [(1 << 48) - 1, limit - 1, limit, limit + 1, u64::MAX as u128] {
        let mut spans = vec![span; 320];
        let search = |bounds: &[u128]| {
            let mut call = 0u128;
            minimize(bounds, 256, None, |_| {
                call += 1;
                Ok(match call {
                    1 => 1000,
                    14 => 990,
                    2..=64 => 1001,
                    _ => 1002 + (call * 13) % 31,
                })
            })
            .unwrap()
        };
        let compact = search(&spans);
        spans.push(0);
        let full = search(&spans);
        assert_eq!((compact.evaluations, full.evaluations), (256, 256));
        let rows = compact.model.observations();
        let mid = span.div_ceil(2);
        let radius = (span as f64 * 0.035).round() as u128;
        assert!(rows[64].input.iter().all(|&x| x.abs_diff(mid) == radius));
        for (a, b) in rows.iter().zip(full.model.observations()) {
            assert_eq!(a.input, b.input[..320], "span {span}");
            assert_eq!(b.input[320], 0);
        }
    }
}

// A cost with several basins on every axis, wide enough that a local fit
// started at the midpoint cannot see them.
fn basins(x: &[u128], span: u128) -> u128 {
    x.iter()
        .zip(1..)
        .map(|(&v, i)| {
            let near = v.abs_diff(span / 3 + i) + span / 8;
            near.min(v.abs_diff(span / 11 * 10 - i)) / 64
        })
        .sum()
}

#[test]
fn axis_searches_find_a_basin_beyond_the_local_probes() {
    for bits in [16, 64, 120] {
        let span = 1u128 << bits;
        let first = basins(&[span / 2; 8], span);
        let run = minimize(&[span; 8], 256, Some(first / 10), |x| Ok(basins(x, span))).unwrap();
        assert_eq!(run.stop, Stop::Target, "{bits} bits");
    }
}

#[test]
fn a_small_box_measures_its_axes_before_any_joint_step() {
    // The midpoint beats both corners.
    let span = 1u128 << 100;
    for d in [5, 16] {
        let calls = 3 + 2 * (d + 1);
        let run = minimize(&vec![span; d], calls, None, |x| {
            Ok(x.iter().map(|v| v.abs_diff(span / 20 * 9)).sum())
        })
        .unwrap();
        let rows = run.model.observations();
        let mut tried = BTreeSet::new();
        for i in 3..calls {
            let best = rows[..i].iter().min_by_key(|p| p.value).unwrap();
            let moved: Vec<_> = (0..d)
                .filter(|&j| rows[i].input[j] != best.input[j])
                .collect();
            assert_eq!(moved.len(), 1);
            tried.extend(moved);
        }
        assert_eq!(tried.len(), d);
    }
}

#[test]
fn a_rotated_valley_is_followed_along_its_floor() {
    // The sum is steep and the differences are shallow, so every axis step
    // climbs a wall.
    let span = 1u128 << 48;
    let cost = |x: &[u128]| {
        let gaps = x.iter().zip(1..).map(|(&v, i)| {
            let center = span / 5 * ((i - 1) % 4 + 1);
            ((v >> 24) as i128) - (center >> 24) as i128
        });
        let wall = gaps.clone().sum::<i128>().unsigned_abs();
        64 * wall * wall + gaps.map(|v| (v * v) as u128).sum::<u128>()
    };
    let first = cost(&[span / 2; 6]);
    let run = minimize(&[span; 6], 512, Some(first / 100), |x| Ok(cost(x))).unwrap();
    assert_eq!(run.stop, Stop::Target);
}

#[test]
fn a_dead_end_gives_way_to_another_region_and_keeps_the_winner() {
    // The midpoint is the best input nearby and the cost is flat around it.
    let span = 1u128 << 32;
    let cost = |x: &[u128]| {
        let far = x.iter().map(|v| v.abs_diff(span / 2)).sum::<u128>();
        Ok(if far < span / 2 {
            100 + far / span
        } else {
            200
        })
    };
    let run = minimize(&[span; 5], 400, None, cost).unwrap();
    assert_eq!(
        (run.value, &run.input),
        (100, &run.model.observations()[0].input)
    );
    let away = |x: &[u128]| x.iter().all(|v| v.abs_diff(span / 2) > span / 1000);
    assert!(run.model.observations()[3..].iter().any(|p| away(&p.input)));
}

// Cheap deterministic noise, so neither search can predict anything.
fn noise(x: &[u128]) -> u128 {
    x.iter().fold(7, |h: u128, &v| {
        (h ^ v ^ (v >> 64)).wrapping_mul(0x2545_f491_4f6c_dd1d_9e37_79b9) ^ (h >> 61)
    }) >> 1
}

#[test]
fn every_region_search_is_distinct_in_bounds_and_independent_of_the_budget() {
    let boxes: [&[u128]; 7] = [
        &[u128::MAX, 1],
        &[u128::MAX, 0, 255, u64::MAX as u128],
        &[19, 0, 3, 7, 0, 65_535],
        &[u128::MAX; 7],
        &[
            1000,
            0,
            u128::MAX,
            1 << 90,
            77,
            0,
            3,
            12_345_678,
            9,
            1 << 40,
        ],
        &[(1 << 64) + 12_345; 40],
        &[u128::MAX; 287],
    ];
    type Cost = fn(&[u128]) -> u128;
    let costs: [Cost; 4] = [
        |_| 5,
        noise,
        |x| x.iter().fold(1, |s, &v| s.saturating_add(v / 1024)),
        |x| 1 + x.iter().map(|&v| u128::from(v % 7 != 3)).sum::<u128>(),
    ];
    for bounds in boxes {
        for cost in costs {
            let run = |n| minimize(bounds, n, None, |x| Ok(cost(x))).unwrap();
            let long = run(700);
            let rows = long.model.observations();
            let seen: BTreeSet<_> = rows.iter().map(|p| &p.input).collect();
            assert_eq!((seen.len(), long.evaluations), (rows.len(), rows.len()));
            assert!(rows.iter().all(|p| {
                p.input.iter().zip(bounds).all(|(v, m)| v <= m) && p.value == cost(&p.input)
            }));
            for n in [1, 3, 4, 17, 60, 131, 333, 699] {
                let short = run(n);
                assert_eq!(short.model.observations(), &rows[..n]);
                let best = rows[..n].iter().min_by_key(|p| p.value).unwrap();
                assert_eq!((&short.input, short.value), (&best.input, best.value));
            }
            // An inclusive ceiling stops on its first measurement.
            let hit = rows.iter().position(|p| p.value <= long.value).unwrap();
            let stopped = minimize(bounds, 700, Some(long.value), |x| Ok(cost(x))).unwrap();
            assert_eq!(stopped.model.observations(), &rows[..=hit]);
        }
    }
}

#[test]
fn region_searches_exhaust_small_boxes_and_stop_on_any_failed_call() {
    for bounds in [
        &[6u128, 5][..],
        &[2, 0, 3, 4],
        &[1; 6],
        &[1, 2, 0, 1, 2, 1, 1],
    ] {
        let size = bounds.iter().map(|m| m + 1).product::<u128>() as usize;
        let run = minimize(bounds, size + 9, None, |x| Ok(1 + noise(x))).unwrap();
        assert_eq!((run.stop, run.evaluations), (Stop::Exhausted, size));
        for n in 1..=size {
            let mut calls = 0;
            let error = minimize(bounds, size, None, |x| {
                calls += 1;
                if calls == n {
                    Err("stop".into())
                } else {
                    Ok(1 + noise(x))
                }
            });
            assert!(error.is_err());
            assert_eq!(calls, n);
        }
    }
}
