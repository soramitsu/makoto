use super::*;

fn sorted_changes(mut rows: Vec<(i64, usize)>) -> Option<usize> {
    rows.first()?;
    rows.sort_unstable();
    let mut count = 0;
    for pair in rows.windows(2) {
        if pair[0].1 != pair[1].1 {
            if pair[0].0 == pair[1].0 {
                return None;
            }
            count += 1;
        }
    }
    Some(count)
}

#[test]
fn changes_matches_sorted_three_class_runs_and_collisions() {
    assert_eq!(changes(&[], MAX_CUTS), None);
    for scores in [[2, 0, 4, 1, 3], [2, 0, 2, 3, 1], [1; 5]] {
        for mut code in 0..3usize.pow(scores.len() as u32) {
            let rows = scores.map(|score| {
                let label = code % 3;
                code /= 3;
                (score, label)
            });
            let expected = sorted_changes(rows.to_vec());
            for limit in 0..=MAX_CUTS {
                assert_eq!(
                    changes(&rows, limit),
                    expected.filter(|&n| n <= limit),
                    "{rows:?} with limit {limit}"
                );
            }
        }
    }
}

#[test]
fn full_grid_identifies_sixth_power_and_four_cuts() {
    let bounds = [Bounds { min: -6, max: 8 }, Bounds { min: 1, max: 15 }];
    // (6,6) is inside the last boundary and (7,0) outside, reversing
    // their order under either a second or a fourth power.
    let mut rows = Vec::new();
    for x in -6i64..=8 {
        for y in 1i64..=15 {
            let z = (x - 1).pow(6) + (y - 8).pow(6);
            let label = match z {
                0 => 8,
                1 => -3,
                2..=64 => 20,
                65..=93312 => 4,
                _ => -7,
            };
            rows.push(Sample {
                x: vec![x, y],
                y: label,
            });
        }
    }
    let model = fit(&rows, &bounds).unwrap();
    let Model::Radial(cut) = &model else { panic!() };
    assert_eq!(cut.center, [1, 8]);
    assert_eq!(cut.degree, 6);
    assert_eq!(cut.thresholds, [0, 1, 64, 93312]);
    assert_eq!(cut.values, [8, -3, 20, 4, -7]);
    let output = Bounds { min: -7, max: 20 };
    for row in rows {
        assert_eq!(model.predict(&row.x, output), Some(row.y));
    }
    assert!(model
        .emit(&["a".into(), "b".into()], &bounds, output, "r")
        .is_some());
}

#[test]
fn learned_challenges_and_interior_checks_reopen_the_fit() {
    let bounds = [Bounds { min: 0, max: 31 }; 2];
    let pool: Vec<_> = (0..1024).map(|i| vec![i / 32, i % 32]).collect();
    for (h, k, r, w, kind) in [(24, 13, 12i64, 3, "challenge"), (11, 20, 11, 2, "interior")] {
        let label = |p: &[i64]| {
            let z = (p[0] - h).pow(2) + (p[1] - k).pow(2);
            i64::from(z <= (r - 2 * w).pow(2) || ((r - w).pow(2)..=r * r).contains(&z))
        };
        let run = |cap| {
            let mut seen = vec![false; pool.len()];
            probe(&pool, &bounds, cap, |i| {
                assert!(!seen[i]);
                seen[i] = true;
                Ok(vec![label(&pool[i])])
            })
            .unwrap()
        };
        let trace = run(64);
        assert_eq!(trace.stop, "minimal-agreement");
        let mut hit = None;
        for c in &trace.checks {
            let j = c.query - 1;
            assert_eq!(trace.samples.indices[j], c.index);
            assert_eq!(c.alternatives > 0, c.kind == "challenge");
            let missed = c.predicted != label(&pool[c.index]);
            assert_eq!(missed, trace.cuts[j] > trace.cuts[j - 1]);
            if missed && c.kind == kind {
                hit = Some(c.query);
            }
        }
        let n = hit.expect("an unseen region must invalidate the current minimum");
        for cap in [n - 1, n] {
            let prefix = run(cap);
            assert_eq!(prefix.samples.indices, trace.samples.indices[..cap]);
            assert!(prefix.checks.iter().all(|c| c.query <= cap));
            assert_eq!(
                prefix.checks.len(),
                trace.checks.iter().filter(|c| c.query <= cap).count()
            );
        }
        let samples: Vec<_> = trace
            .samples
            .indices
            .iter()
            .map(|&i| Sample {
                x: pool[i].clone(),
                y: label(&pool[i]),
            })
            .collect();
        let model = fit(&samples, &bounds).unwrap();
        for p in &pool {
            assert_eq!(model.predict(p, Bounds { min: 0, max: 1 }), Some(label(p)));
        }
    }
}

#[test]
fn radial_refit_keeps_boundary_rows_beyond_the_training_subset() {
    let bounds = [Bounds { min: 0, max: 71 }; 2];
    let data: Vec<_> = (0..72i64 * 72)
        .map(|i| {
            let (x, y) = (i % 72, i / 72);
            let z = (x - 40).pow(4) + (y - 26).pow(4);
            Sample {
                x: vec![x, y],
                y: i64::from(12i64.pow(4) < z && z <= 24i64.pow(4)),
            }
        })
        .collect();
    let fit = crate::search(
        &data,
        &bounds,
        Bounds { min: 0, max: 1 },
        crate::Config {
            architecture: crate::Architecture::Radial,
            objective: crate::Objective::Accuracy,
            max_error: 0,
        },
    )
    .unwrap();
    assert_eq!(fit.training_rows + fit.validation_rows, 4096);
    assert_eq!(fit.refit_rows, data.len());
    let Model::Radial(cut) = &fit.ranked[0].model else {
        panic!()
    };
    assert_eq!(cut.center, [40, 26]);
    assert_eq!(cut.degree, 4);
    assert_eq!(cut.thresholds, [12i64.pow(4), 24i64.pow(4)]);
}

#[test]
fn probes_are_unique_and_report_minimum_cuts_for_each_prefix() {
    let bounds = [Bounds { min: 0, max: 6 }; 2];
    let pool: Vec<_> = (0..49).map(|i| vec![i / 7, i % 7]).collect();
    let mut seen = [false; 49];
    let mut measured = Vec::new();
    let trace = probe(&pool, &bounds, 24, |i| {
        assert!(!seen[i]);
        seen[i] = true;
        let p = &pool[i];
        let z = (p[0] - 2).pow(4) + (p[1] - 4).pow(4);
        let y = if z <= 2 {
            0
        } else if z <= 32 {
            1
        } else {
            2
        };
        measured.push((i, y));
        Ok(vec![y])
    })
    .unwrap();
    let n = measured.len();
    assert!((2..=24).contains(&n));
    assert_eq!(trace.samples.indices.len(), n);
    assert_eq!(trace.samples.labels.len(), n);
    assert_eq!(trace.cuts.len(), n);
    assert_eq!(trace.remaining.len(), n);
    for (j, &(i, y)) in measured.iter().enumerate() {
        assert_eq!(trace.samples.indices[j], i);
        assert_eq!(trace.samples.labels[j], [y]);
        // Reconsider all axes, even those excluded at a smaller cut count.
        let costs: Vec<_> = axes(&bounds)
            .filter_map(|axis| {
                let [h, k] = axis.center;
                sorted_changes(
                    measured[..=j]
                        .iter()
                        .map(|&(i, y)| {
                            let p = &pool[i];
                            let score = (p[0] - h).pow(axis.degree) + (p[1] - k).pow(axis.degree);
                            (score, y as usize)
                        })
                        .collect(),
                )
            })
            .collect();
        let best = *costs.iter().min().unwrap();
        assert_eq!(trace.cuts[j], best);
        assert_eq!(
            trace.remaining[j],
            costs.iter().filter(|&&n| n == best).count()
        );
    }
}

#[test]
fn invalid_probe_arguments_and_contradictory_labels_are_rejected() {
    let rows = vec![vec![0, 0], vec![1, 1], vec![2, 2]];
    let b = Bounds { min: 0, max: 2 };
    assert!(probe(&rows, &[b], 2, |_| panic!()).is_err());
    assert!(probe(&rows, &[Bounds { min: 0, max: 256 }; 2], 2, |_| panic!()).is_err());
    assert!(probe(&rows, &[Bounds { min: 0, max: 1 }; 2], 2, |_| panic!()).is_err());
    for budget in [0, 1, 4] {
        assert!(probe(&rows, &[b; 2], budget, |_| panic!()).is_err());
    }
    for label in [vec![], vec![1, 2]] {
        assert!(probe(&rows, &[b; 2], 2, |_| Ok(label.clone())).is_err());
    }
    let repeated = vec![vec![1, 1]; 2];
    assert!(probe(&repeated, &[b; 2], 2, |i| Ok(vec![i as i64])).is_err());
}

#[test]
fn prediction_and_emission_reject_overflow_in_offset_power_or_sum() {
    let out = Bounds { min: 0, max: 1 };
    // 2^10 raised to the sixth fits, 2^11 does not. Each 1400^6 fits
    // separately but their sum exceeds i64::MAX.
    for (h, max) in [(i64::MIN, 1), (0, 2048), (0, 1400)] {
        let model = Model::Radial(Cut {
            center: [h, 0],
            degree: 6,
            thresholds: vec![0],
            values: vec![1, 0],
        });
        let bounds = [Bounds { min: 0, max }; 2];
        assert_eq!(model.predict(&[max, max], out), None);
        assert!(model
            .emit(&["a".into(), "b".into()], &bounds, out, "r")
            .is_none());
    }
}

#[test]
fn all_equal_cover_is_a_unique_budget_prefix_on_translated_reordered_grids() {
    let inputs = [
        Bounds {
            min: -149,
            max: 106,
        },
        Bounds { min: 300, max: 555 },
    ];
    let mut pool: Vec<_> = (0..65536)
        .rev()
        .map(|i| vec![i % 256 - 149, i / 256 + 300])
        .collect();
    let constant = |n, label| probe(&pool, &inputs, n, |_| Ok(vec![label])).unwrap();
    let t = constant(256, -7);
    assert_eq!(t.stop, "budget");
    assert_eq!(t.cuts, vec![0; 256]);
    assert_eq!(t.remaining, vec![3 * 65536; 256]);
    assert_eq!(t.checks.len(), 247);
    let mut used = vec![false; pool.len()];
    for &i in &t.samples.indices {
        assert!(!std::mem::replace(&mut used[i], true));
    }
    for (j, c) in t.checks.iter().enumerate() {
        assert_eq!(c.kind, "cover");
        assert_eq!(c.query, j + 10);
        assert_eq!(c.index, t.samples.indices[c.query - 1]);
        assert_eq!(c.predicted, -7);
        assert!(c.alternatives > 0);
        if j > 0 {
            assert!(c.alternatives < t.checks[j - 1].alternatives);
        }
    }
    assert_eq!(pool[t.checks[0].index], [252 - 149, 132 + 300]);
    for n in [9, 10, 31, 127, 255] {
        let shorter = constant(n, 23);
        assert_eq!(shorter.samples.indices, t.samples.indices[..n]);
        assert_eq!(shorter.checks.len(), n - 9);
        assert!(shorter.checks.iter().all(|c| c.predicted == 23));
    }
    pool[0] = pool[1].clone();
    for rows in [&pool[..], &pool[1..]] {
        let other = probe(rows, &inputs, 10, |_| Ok(vec![0])).unwrap();
        assert!(other.checks.is_empty());
    }
}

#[test]
fn cover_finds_a_one_unit_ring_then_hands_off_to_the_exact_frontier() {
    let b = Bounds { min: 0, max: 255 };
    let pool: Vec<_> = (0..65536).map(|i| vec![i % 256, i / 256]).collect();
    let mut data = Vec::new();
    let label = |x: &[i64]| {
        let z = (x[0] - 105).pow(2) + (x[1] - 121).pow(2);
        if 67 * 67 < z && z <= 68 * 68 {
            -19
        } else {
            4
        }
    };
    let t = probe(&pool, &[b; 2], 96, |i| {
        let x = pool[i].clone();
        let y = label(&x);
        data.push(Sample { x, y });
        Ok(vec![y])
    })
    .unwrap();
    let first = t.cuts.iter().position(|&c| c != 0).unwrap();
    assert_eq!(first + 1, 42);
    assert_eq!(t.stop, "minimal-agreement");
    let c = t.checks.iter().rfind(|c| c.kind == "cover").unwrap();
    assert_eq!(c.query, first + 1);
    assert_eq!(c.predicted, 4);
    assert_eq!(t.samples.labels[first], [-19]);
    let model = fit(&data, &[b; 2]).unwrap();
    for x in &pool {
        assert_eq!(
            model.predict(x, Bounds { min: -19, max: 4 }),
            Some(label(x))
        );
    }
}

#[test]
fn subunit_orders_and_grids_are_validated_before_querying() {
    let b = [Bounds { min: 0, max: 255 }; 2];
    let mut rows: Vec<_> = (0..65536).map(|i| vec![i % 256, i / 256]).collect();
    let no_measure =
        |_| -> Result<Vec<i64>, String> { panic!("invalid request queried the teacher") };
    for n in [0, 1, MAX_BAND_PROBES + 1] {
        assert!(probe_subunit(&rows, &b, n, no_measure).is_err());
    }
    assert!(probe_subunit_with_order(&rows, &b, 3, &[1, 2], no_measure).is_err());
    assert!(probe_subunit_with_order(&rows, &b, 3, &[1, 2, 1], no_measure).is_err());
    assert!(probe_subunit(&rows[1..], &b, 2, no_measure).is_err());
    assert!(probe_subunit(&rows, &b, 2, |_| Ok(vec![0, 1])).is_err());
    let mut n = 0;
    assert!(probe_subunit(&rows, &b, 4, |_| {
        n += 1;
        Ok(vec![n])
    })
    .is_err());
    assert_eq!(n, 3);
    let order = subunit_order([255, 3]);
    assert_eq!(order.len(), MAX_BAND_PROBES);
    assert_eq!(order[0], 126 + 130 * 256);
    let t = probe_subunit_with_order(&rows, &b, MAX_BAND_PROBES, &order, |_| Ok(vec![2])).unwrap();
    assert_eq!(t.stop, "budget");
    for (i, &idx) in t.samples.indices.iter().enumerate() {
        assert_eq!(t.steps[i].kind, "cover");
        assert_eq!(idx, order[i] as usize);
    }
    rows[0] = rows[1].clone();
    assert!(probe_subunit(&rows, &b, 2, no_measure).is_err());
    rows[0] = vec![-1, 0];
    assert!(probe_subunit(&rows, &b, 2, no_measure).is_err());
}

#[test]
fn subunit_splits_respect_both_orientations_and_recover_observed_cutoffs() {
    let b = [
        Bounds { min: 300, max: 555 },
        Bounds {
            min: -100,
            max: 155,
        },
    ];
    let grid: Vec<_> = (0..65536)
        .rev()
        .map(|i| vec![300 + i % 256, i / 256 - 100])
        .collect();
    let output = Bounds { min: -2, max: 7 };
    let label = |x: &[i64]| {
        let z = (x[0] - 487).pow(2) + (x[1] - 82).pow(2);
        if 3906 < z && z <= 3937 {
            -2
        } else {
            7
        }
    };
    // Begin inside the narrow band. The second observation is exterior.
    let order: Vec<_> = std::iter::once(128 + 203 * 256).chain(0..127).collect();
    let run = |cap, flip| {
        let mut seen = vec![false; grid.len()];
        probe_subunit_with_order(&grid, &b, cap, &order, |i| {
            assert!(!std::mem::replace(&mut seen[i], true));
            let y = label(&grid[i]);
            Ok(vec![if flip { 5 - y } else { y }])
        })
        .unwrap()
    };
    let t = run(128, false);
    assert_eq!(t.stop, "minimal-agreement");
    assert_eq!(t.samples.labels[0], [-2]);
    assert_eq!(t.samples.labels[1], [7]);
    assert_eq!(t.steps.len(), t.samples.indices.len());
    assert_eq!(t.steps[2].kind, "split");
    for (j, s) in t.steps.iter().enumerate() {
        if s.kind != "split" {
            continue;
        }
        assert!(s.votes > 0 && s.votes < s.candidates);
        if let Some(n) = t.steps.get(j + 1).filter(|n| n.scale == s.scale) {
            assert_eq!(
                n.candidates,
                if t.samples.labels[j] == [7] {
                    s.votes
                } else {
                    s.candidates - s.votes
                }
            );
        }
    }
    let early = run(5, true);
    assert_eq!(early.samples.indices, t.samples.indices[..5]);
    let rows: Vec<_> = t
        .samples
        .indices
        .iter()
        .map(|&i| Sample {
            x: grid[i].clone(),
            y: label(&grid[i]),
        })
        .collect();
    let model = fit(&rows, &b).unwrap();
    for x in &grid {
        assert_eq!(model.predict(x, output), Some(label(x)));
    }
}

#[test]
fn clipped_coverage_is_distinct_and_preserves_the_budget() {
    let path = clipped_order();
    assert_eq!(path.len(), MAX_CLIPPED_PROBES);
    assert_eq!(path[0], 127 + 256 * 127);
    let mut sorted = path.clone();
    sorted.sort_unstable();
    sorted.dedup();
    assert_eq!(sorted.len(), path.len());
    let grid: Vec<_> = (0..65536).map(|i| vec![i % 256, i / 256]).collect();
    let bounds = [Bounds { min: 0, max: 255 }; 2];
    let t = probe_subunit_with_order(&grid, &bounds, path.len(), &path, |_| Ok(vec![4])).unwrap();
    assert_eq!(t.stop, "budget");
    assert!(t
        .samples
        .indices
        .iter()
        .copied()
        .eq(path.iter().copied().map(usize::from)));
    assert!(probe_subunit_with_order(&grid, &bounds, path.len() + 1, &path, |_| panic!()).is_err());
}
