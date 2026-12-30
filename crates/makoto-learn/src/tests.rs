use super::*;

#[test]
fn rejects_empty_data_and_impossible_predictions() {
    assert!(fit_scale(&[], u8::MAX).is_err());
    assert!(fit_scale(&[(0, 1)], 0).is_err());
    assert!(fit_scale(&[(u16::MAX, 0)], 0).is_err());
    assert!(fit_scale(&[(256, 1), (256, 0)], 0).is_err());
    assert!(fit_stride(&[]).is_err());
    // No integer divisor maps 5 to 3. Rank zero requires a divisor above the key.
    assert!(fit_stride(&[(5, 3), (u32::MAX, 0), (1, usize::MAX)]).is_err());
}

#[test]
fn all_channel_values_select_a_shift_within_one_level() {
    let samples: Vec<_> = (0..=u16::MAX)
        .map(|x| (x, ((u32::from(x) + 128) / 257) as u8))
        .collect();
    assert_eq!(fit_scale(&samples, 1), Ok(256));
    assert!(fit_scale(&samples, 0).is_err());
}

#[test]
fn speed_preference_only_applies_inside_the_error_budget() {
    // 327 matches exactly. A shift by eight misses by 55.
    let samples = [(u16::MAX, 200)];
    assert_eq!(fit_scale(&samples, 55), Ok(256));
    assert_eq!(fit_scale(&samples, 54), Ok(327));
    assert_eq!(fit_scale(&samples, 0), Ok(327));
    assert_eq!(fit_scale(&[(65534, 0), (65535, 1)], 0), Ok(65535));
    assert_eq!(fit_scale(&[(0, 0)], 255), Ok(256));
}

#[test]
fn minimize_total_error_then_divisor_in_both_families() {
    // Predictions 8 and 16 tie, then a second observation favors 8.
    assert_eq!(fit_scale(&[(4096, 8), (4096, 16)], 8), Ok(256));
    assert_eq!(fit_scale(&[(4096, 8), (4096, 16), (4096, 8)], 8), Ok(512));
    // No shift qualifies. The equally good predictions 200..=204 start at d=320.
    let a = (u16::MAX, 200);
    let b = (u16::MAX, 204);
    assert_eq!(fit_scale(&[a, b], 5), Ok(320));
    assert_eq!(fit_scale(&[b, a, a], 5), Ok(327));
}

// Independent enumeration on small sample sets checks both the feasible
// interval and every change of error, including ties at the bounds.
fn brute_scale(samples: &[(u16, u8)], max_error: u8) -> Option<u16> {
    (256..=u16::MAX)
        .filter_map(|d| {
            let mut sum = 0u64;
            for &(x, y) in samples {
                let error = (x / d).abs_diff(y.into());
                if error > u16::from(max_error) {
                    return None;
                }
                sum += u64::from(error);
            }
            Some((!d.is_power_of_two(), sum, d))
        })
        .min()
        .map(|(_, _, d)| d)
}

#[test]
fn scale_fits_agree_with_full_divisor_enumeration() {
    let mut state = 371u32;
    for scale in [256u16, 257, 314, 511, 900, 3011, 5500, 22222, 32769, 65535] {
        let mut samples = vec![(65535, (65535 / scale) as u8)];
        for _ in 0..12 {
            state = state.wrapping_mul(1664525).wrapping_add(1013904223);
            let x = (state >> 16) as u16;
            samples.push((x, (x / scale) as u8));
        }
        for tolerance in [0, 1, 7, 255] {
            let expected = brute_scale(&samples, tolerance);
            assert_eq!(fit_scale(&samples, tolerance).ok(), expected);
            samples.reverse();
            assert_eq!(fit_scale(&samples, tolerance).ok(), expected);
        }
    }
}

#[test]
fn handles_u32_domain_boundaries_and_unreachable_ranks() {
    assert_eq!(fit_stride(&[(0, 0)]), Ok(1));
    assert_eq!(fit_stride(&[(u32::MAX - 1, 0)]), Ok(u32::MAX));
    assert_eq!(fit_stride(&[(u32::MAX, 1)]), Ok(1 << 31));
    assert_eq!(fit_stride(&[(u32::MAX, u32::MAX as usize)]), Ok(1));
    assert_eq!(fit_stride(&[(1, usize::MAX), (5, 3), (4, 2)]), Ok(2));
}

#[test]
fn adjacent_intervals_do_not_overlap_and_ties_choose_first() {
    assert_eq!(fit_stride(&[(1, 0), (1, 1)]), Ok(1));
    assert_eq!(fit_stride(&[(1, 0), (1, 1), (1, 0)]), Ok(2));
    assert_eq!(fit_stride(&[(1, 0), (1, 0), (1, 1)]), Ok(2));
}

#[test]
fn large_table_fits_stride_beyond_a_small_grid() {
    let samples: Vec<_> = (0..6000u32)
        .map(|i| (5000 * i + 1731, i as usize))
        .collect();
    assert_eq!(fit_stride(&samples), Ok(5000));
}

#[test]
fn stride_sweep_agrees_with_exhaustive_small_tables() {
    // Every stride greater than 63 gives the same ranks for these keys.
    for seed in 0..100 {
        let samples: Vec<_> = (0..17)
            .map(|j| ((seed * j + 11) % 64, ((seed + j * j) % 13) as usize))
            .collect();
        let mut winner = None;
        let mut most = 0;
        for d in 1..=64 {
            let hits = samples
                .iter()
                .filter(|&&(x, y)| (x / d) as usize == y)
                .count();
            if hits > most {
                winner = Some(d);
                most = hits;
            }
        }
        assert_eq!(fit_stride(&samples).ok(), winner, "seed {seed}");
    }
}

#[test]
fn emits_braced_candidates_with_short_circuit_neighbor_checks() {
    assert_eq!(
        preview_body("channel", 256),
        "{\n    (channel / 256) as u8\n}"
    );
    assert_eq!(
        lookup_body("data", "target", "binary_search", 1000),
        "{
    let k = (target / 1000) as usize;
    if k < data.len() && data[k] == target {
        // Let the original search choose between duplicates.
        if (k == 0 || data[k - 1] != target) && (k + 1 == data.len() || data[k + 1] != target) {
            return Some(k);
        }
    }
    binary_search(&data, target)
}"
    );
}

#[test]
fn generated_slot_does_not_shadow_arguments_or_teacher() {
    let source = lookup_body("k", "k_", "k__", u32::MAX);
    assert!(source.contains("let k___ = (k_ / 4294967295) as usize;"));
    assert!(source.contains("k___ < k.len() && k[k___] == k_"));
    assert!(source.contains("return Some(k___);"));
    assert!(source.ends_with("    k__(&k, k_)\n}"));
}

const BYTE: Bounds = Bounds { min: 0, max: 255 };
fn config(architecture: Architecture, objective: Objective, max_error: u32) -> Config {
    Config {
        architecture,
        objective,
        max_error,
    }
}

#[test]
fn nested_tree_preserves_branch_order_cost_and_zero_bias() {
    let split = |feature, left, right| Tree::Split {
        feature,
        threshold: 3,
        left: Box::new(left),
        right: Box::new(right),
    };
    let tree = split(0, Tree::Leaf(8), split(1, Tree::Leaf(5), Tree::Leaf(9)));
    let names = ["x".to_owned(), "y".to_owned()];
    let emit = |m: Model| m.emit(&names, &[BYTE; 2], BYTE, "fit");
    let source = "if x <= 3i64 { 8i64 } else { if y <= 3i64 { 5i64 } else { 9i64 } }";
    let simple = emit(Model::Tree(tree.clone())).unwrap();
    assert_eq!(simple.value, source);
    assert_eq!(simple.cost, 6);
    let boosted = emit(Model::Boosted {
        bias: 0,
        trees: vec![tree.clone(), Tree::Leaf(-2)],
    })
    .unwrap();
    assert_eq!(boosted.value, format!("({source}) + (-2i64)"));
    assert_eq!(boosted.cost, 7);
    let missing = split(2, Tree::Leaf(1), Tree::Leaf(2));
    assert!(emit(Model::Tree(split(0, tree, missing))).is_none());
}

#[test]
fn boosted_checks_every_prefix_and_saturates_only_the_result() {
    let step = |j, left, right| Tree::Split {
        feature: j,
        threshold: 1,
        left: Box::new(Tree::Leaf(left)),
        right: Box::new(Tree::Leaf(right)),
    };
    let names = ["x".to_owned(), "y".to_owned()];
    let emit = |m: &Model| m.emit(&names, &[BYTE; 2], BYTE, "fit");
    let model = Model::Boosted {
        bias: 10,
        trees: vec![step(0, 0, 300), step(1, 0, -120)],
    };
    assert_eq!(model.predict(&[2, 2], BYTE), Some(190));
    assert_eq!(model.predict(&[0, 2], BYTE), Some(0));
    assert_eq!(model.predict(&[2, 0], BYTE), Some(255));
    assert_eq!(model.predict(&[0], BYTE), None);
    let code = emit(&model).unwrap();
    assert_eq!(code.statements.matches("let fitraw").count(), 1);
    assert_eq!(code.statements.matches("if ").count(), 2);
    assert_eq!(code.cost, 12); // Two splits, two adds and both clamp tests.
    for (bias, term) in [(i64::MAX, 1), (i64::MIN, -1)] {
        let unsafe_sum = Model::Boosted {
            bias,
            trees: vec![step(0, 0, term), step(0, 0, -term)],
        };
        assert_eq!(unsafe_sum.predict(&[2, 0], BYTE), None);
        assert!(emit(&unsafe_sum).is_none());
    }
}

#[test]
fn size_search_prefers_a_small_additive_model_on_stepped_sensors() {
    let rows: Vec<_> = (0..256i64)
        .map(|i| {
            let x: Vec<i64> = (0..4).map(|j| (i >> (2 * j)) & 3).collect();
            Sample {
                y: x.iter().filter(|&&v| v >= 2).count() as i64,
                x,
            }
        })
        .collect();
    let result = search(
        &rows,
        &[BYTE; 4],
        BYTE,
        config(Architecture::Auto, Objective::Size, 0),
    )
    .unwrap();
    let selected = &result.trials[result.ranked[0].trial];
    assert_eq!(selected.architecture, Architecture::Boosted);
    assert_eq!(selected.score.unwrap().exact, rows.len());
    assert!(selected.validation.is_some());
    assert!(result
        .trials
        .iter()
        .any(|t| t.architecture == Architecture::Tree
            && t.score.is_some_and(|s| s.max_error == 0)
            && t.size > selected.size));
    assert!(
        result
            .trials
            .iter()
            .any(|t| t.architecture == Architecture::Boosted
                && t.rejection == Some("duplicate model"))
    );
}

#[test]
fn architecture_and_objective_control_the_integer_predictions() {
    let rows: Vec<_> = (0..256)
        .map(|x| Sample {
            x: vec![x],
            y: if x < 100 { 5 } else { 7 },
        })
        .collect();
    let run = |objective| {
        search(
            &rows,
            &[BYTE],
            BYTE,
            config(Architecture::Auto, objective, 1),
        )
        .unwrap()
    };
    let fast = run(Objective::Latency);
    assert_eq!(fast, run(Objective::Latency));
    assert_eq!(fast.ranked[0].model, Model::Constant(6));
    assert_eq!(run(Objective::Size).ranked[0].model, Model::Constant(6));
    let exact = run(Objective::Accuracy);
    let best = &exact.trials[exact.ranked[0].trial];
    assert_eq!(best.score.unwrap().exact, 256);
    assert_eq!(exact.training_rows + exact.validation_rows, 256);
    assert!(best.validation.is_some());
    assert!(exact
        .trials
        .iter()
        .any(|t| t.architecture == Architecture::Tree && t.score.unwrap().max_error == 0));
}

#[test]
fn a_balanced_tree_can_learn_an_arbitrary_byte_map_and_xor() {
    let rows: Vec<_> = (0..256)
        .map(|x| Sample {
            x: vec![x],
            y: (x * 73 + 41) % 256,
        })
        .collect();
    let cfg = config(Architecture::Tree, Objective::Latency, 0);
    let result = search(&rows, &[BYTE], BYTE, cfg).unwrap();
    let best = &result.ranked[0];
    for r in &rows {
        assert_eq!(best.model.predict(&r.x, BYTE), Some(r.y));
    }
    let bit = Bounds { min: 0, max: 1 };
    let rows: Vec<_> = (0..4)
        .map(|i| Sample {
            x: vec![i / 2, i % 2],
            y: (i / 2) ^ (i % 2),
        })
        .collect();
    let result = search(&rows, &[bit, bit], bit, cfg).unwrap();
    assert_eq!(result.trials[result.ranked[0].trial].capacity, 2);
}

#[test]
fn validation_cannot_relax_domain_or_arithmetic_checks() {
    let cfg = config(Architecture::Auto, Objective::Latency, 0);
    assert!(search(&[], &[BYTE], BYTE, cfg).is_err());
    for (x, y) in [(vec![], 1), (vec![0], -1), (vec![256], 0), (vec![1, 2], 3)] {
        assert!(search(&[Sample { x, y }], &[BYTE], BYTE, cfg).is_err());
    }
    let bad = Model::Affine {
        linear: Linear {
            bias: i64::MAX,
            weights: vec![1],
        },
        divisor: i64::MAX,
    };
    assert_eq!(bad.predict(&[0], BYTE), Some(1));
    assert_eq!(bad.predict(&[1], BYTE), None);
    assert!(bad.emit(&["x".into()], &[BYTE], BYTE, "k").is_none());
    let signed = Model::Affine {
        linear: Linear {
            bias: -20,
            weights: vec![7],
        },
        divisor: 3,
    };
    assert_eq!(signed.predict(&[0], BYTE), Some(0));
    assert_eq!(signed.predict(&[255], BYTE), Some(255));
    assert_eq!(signed.predict(&[4], BYTE), Some(2));
    let code = signed.emit(&["x".into()], &[BYTE], BYTE, "k").unwrap();
    assert!(code.value.contains("kraw < 0i64") && code.value.contains("kraw > 255i64"));
}

#[test]
fn one_neuron_lowers_to_two_bounded_affine_branches() {
    let names = ["a".to_string(), "b".to_string()];
    for sign in [-1, 1] {
        let model = Model::Relu {
            linear: Linear {
                bias: 0,
                weights: vec![-sign, sign],
            },
            hidden: vec![(
                Linear {
                    bias: 0,
                    weights: vec![1, -1],
                },
                2 * sign,
            )],
            divisor: 1,
        };
        let range = if sign == 1 {
            BYTE
        } else {
            Bounds { min: -255, max: 0 }
        };
        let code = model.emit(&names, &[BYTE, BYTE], range, "net").unwrap();
        assert!(code.statements.is_empty());
        assert_eq!(
            code.value,
            if sign == 1 {
                "(if a >= b { a - b } else { b - a })"
            } else {
                "(if a >= b { b - a } else { a - b })"
            }
        );
        for a in 0..=255i64 {
            for b in 0..=255i64 {
                assert_eq!(model.predict(&[a, b], range), Some(sign * (a - b).abs()));
            }
        }
    }
}
