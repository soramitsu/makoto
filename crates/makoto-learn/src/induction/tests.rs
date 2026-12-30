use super::*;

fn fit(rows: &[Vec<u64>], types: &[u32], output: u32, f: impl Fn(&[u64]) -> u64) -> Program {
    let labels: Vec<_> = rows.iter().map(|r| f(r)).collect();
    let mut calls = 0;
    let p = learn(rows, types, &labels, output, |x| {
        calls += 1;
        Ok(f(x))
    })
    .unwrap();
    assert_eq!(p.queries, calls);
    for (r, &y) in rows.iter().zip(&labels) {
        assert_eq!(p.predict(r), Some(y));
    }
    p
}

#[test]
fn distinguish_checked_from_wrapping_on_a_later_overflow() {
    let rows = [
        vec![21, 34],
        vec![231, 89],
        vec![120, 10],
        vec![0, 2],
        vec![255, 255],
    ];
    let p = fit(&rows, &[8, 8], 8, |r| (r[0] + r[1]) % 256);
    assert!(p.rounds.len() > 1);
    assert_eq!(p.steps().last().unwrap().op.name(), "+%");
    for a in 0..=255 {
        for b in 0..=255 {
            assert_eq!(p.predict(&[a, b]), Some((a + b) % 256));
        }
    }
}

#[test]
fn an_order_test_can_control_the_entire_word() {
    let rows: Vec<_> = (0..128)
        .map(|i| vec![i, (i * 37) % 256, (i * 17 + 2) % 256])
        .collect();
    let p = fit(&rows, &[8, 8, 8], 8, |r| r[1].min(r[2]));
    assert_eq!(p.steps().last().unwrap().op.name(), "if");
    for a in 0..=255 {
        for b in 0..=255 {
            assert_eq!(p.predict(&[17, a, b]), Some(a.min(b)));
        }
    }
}

#[test]
fn discover_intermediates_and_reuse_the_same_input() {
    let mut state = 9231u64;
    let mut draw = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state & 0xffff_ffff
    };
    let rows: Vec<_> = (0..128)
        .map(|_| vec![draw(), draw(), draw() & 1, draw()])
        .collect();
    let f = |r: &[u64]| if r[2] != 0 { r[3] & !r[0] } else { r[3] };
    let p = fit(&rows, &[32, 32, 1, 32], 32, f);
    assert!(p.rounds.iter().any(|r| r.candidates > r.classes));
    assert_eq!(
        p.steps()
            .iter()
            .filter(|s| matches!(s.op, Op::Field(_)))
            .count(),
        3
    );
    assert_eq!(p.steps().last().unwrap().op.name(), "if");
    assert!(p.expression(&[]).is_err());
    for _ in 0..512 {
        let r = [draw(), draw(), draw() & 1, draw()];
        assert_eq!(p.predict(&r), Some(f(&r)));
    }
}

#[test]
fn checked_faults_matter_only_in_the_selected_arm() {
    let rows: Vec<_> = (0..128).map(|i| vec![(i * 13 + 1) % 256, i % 13]).collect();
    let quotient = |r: &[u64]| r[0].checked_div(r[1]).unwrap_or(0);
    let p = fit(&rows, &[8, 8], 8, quotient);
    for b in 0..=255 {
        assert_eq!(p.predict(&[255, b]), Some(quotient(&[255, b])));
    }
}

#[test]
fn large_values_and_mixed_widths_retain_their_types() {
    let rows = [vec![u64::MAX, 34], vec![5, 2], vec![8, 255], vec![7, 1]];
    let p = fit(&rows, &[64, 8], 32, |r| r[1]);
    assert_eq!(p.predict(&[0, 198]), Some(198));
    assert_eq!(p.predict(&[0, 256]), None);
    let c = fit(&rows, &[64, 8], 64, |_| u64::MAX);
    assert_eq!(c.predict(&[0, 0]), Some(u64::MAX));
    assert_eq!(c.queries, 1);
}

#[test]
fn no_unsupported_or_contradictory_observations() {
    let rows = [vec![5], vec![5]];
    assert!(learn(&rows, &[8], &[5, 6], 8, |r| Ok(r[0])).is_err());
    assert!(learn(&rows, &[8], &[5, 5], 8, |_| Ok(256)).is_err());
    assert!(learn(&rows, &[1], &[5, 5], 8, |_| Ok(0)).is_err());
    assert!(learn(&rows, &[8], &[5, 5], 0, |_| Ok(0)).is_err());
    let e = Example {
        row: vec![7],
        answer: 9,
    };
    let grammar = search::Grammar::new(&[8], 8, Ranking::Size);
    let result = search::solve(&[8], 8, &[&e], &mut 0, &grammar, &mut Stats::default());
    assert!(result.unwrap_err().contains("budget"));
}

#[test]
fn shift_counts_are_u32_even_for_byte_inputs() {
    let rows: Vec<_> = (0..=255).map(|x| vec![x]).collect();
    let p = fit(&rows, &[8], 8, |r| r[0] >> 1);
    assert_eq!(p.steps().last().unwrap().op.name(), ">>");
    assert_eq!(p.steps()[p.steps().last().unwrap().args[1]].width, 32);
}

#[test]
fn a_biased_ranking_retries_in_size_order_without_querying_again() {
    let rows = [
        vec![23, 35],
        vec![23, 89],
        vec![120, 10],
        vec![0, 2],
        vec![29, 30],
    ];
    let product = fit(&rows, &[8, 8], 8, |r| (r[0] * r[1]) & 255);
    let xor = fit(&rows, &[8, 8], 8, |r| r[0] ^ r[1]);
    let costs = Costs::train([&product, &xor].into_iter().cycle().take(14)).unwrap();
    let labels = rows.each_ref().map(|r| r[0] + r[1]);
    let run = |ranking, budget| {
        let mut trace = vec![];
        let mut stats = Stats::default();
        let result = learn_with(
            &rows,
            &[8, 8],
            &labels,
            8,
            |r| {
                trace.push(r.to_vec());
                Ok((r[0] + r[1]) & 255)
            },
            ranking,
            budget,
            &mut stats,
        );
        assert_eq!(trace.len(), stats.queries);
        assert!(stats.work <= budget);
        (result, stats, trace)
    };
    let (baseline, size, queries) = run(Ranking::Size, WORK_LIMIT);
    let baseline = baseline.unwrap();
    let budget = 4 * size.work;
    let (fit, stats, trace) = run(Ranking::Learned(&costs), budget);
    let fit = fit.unwrap();
    assert_eq!(stats.fallbacks, 1, "{stats:?}, {size:?}");
    assert_eq!(stats.rounds, fit.rounds.len() + 1);
    assert!(stats.candidates > size.candidates);
    assert!(stats.work > 3 * size.work);
    assert_eq!(queries, trace);
    let names = ["x".into(), "y".into()];
    assert_eq!(
        fit.expression(&names).unwrap(),
        baseline.expression(&names).unwrap()
    );
    let (failed, short, trace) = run(Ranking::Learned(&costs), 8);
    assert_eq!(queries, trace);
    assert_eq!(short.fallbacks, 1);
    assert_eq!(short.rounds, 2);
    assert_eq!(failed.unwrap_err(), search::OUT_OF_WORK);
}

#[test]
fn learned_order_preserves_lazy_checked_division_and_counts_every_candidate() {
    let costs = Costs::builtin();
    let rows: Vec<_> = (0..128).map(|i| vec![(i * 13 + 1) % 256, i % 13]).collect();
    let quotient = |r: &[u64]| r[0].checked_div(r[1]).unwrap_or(0);
    let labels: Vec<_> = rows.iter().map(|r| quotient(r)).collect();
    let mut stats = Stats::default();
    let p = learn_with(
        &rows,
        &[8, 8],
        &labels,
        8,
        |r| Ok(quotient(r)),
        Ranking::Learned(&costs),
        WORK_LIMIT,
        &mut stats,
    )
    .unwrap();
    assert_eq!(stats.fallbacks, 0);
    assert_eq!(stats.queries, p.queries);
    assert_eq!(stats.rounds, p.rounds.len());
    assert_eq!(
        stats.candidates,
        p.rounds.iter().map(|r| r.candidates).sum::<usize>()
    );
    assert_eq!(
        stats.peak_classes,
        p.rounds.iter().map(|r| r.classes).max().unwrap()
    );
    for x in 0..=255 {
        for y in 0..=255 {
            assert_eq!(p.predict(&[x, y]), Some(quotient(&[x, y])));
        }
    }
    for budget in [0, WORK_LIMIT + 1] {
        assert!(learn_with(
            &rows,
            &[8, 8],
            &labels,
            8,
            |_| panic!("unexpected query"),
            Ranking::Learned(&costs),
            budget,
            &mut stats
        )
        .is_err());
        assert_eq!(stats, Stats::default());
    }
}

#[test]
fn short_trials_can_recover_an_order_test_at_a_tight_budget() {
    // First witness is already the smaller field. A short pilot can
    // return the field, but the next record requires a real comparison.
    let rows = [vec![21, 34], vec![77, 3], vec![55, 243], vec![27, 0]];
    let labels = rows.each_ref().map(|r| r[0].min(r[1]));
    let costs = Costs::builtin();
    let run = |ranking| {
        let mut stats = Stats::default();
        let mut trace = vec![];
        let model = learn_with(
            &rows,
            &[8, 8],
            &labels,
            8,
            |r| {
                trace.push(r.to_vec());
                Ok(r[0].min(r[1]))
            },
            ranking,
            2048,
            &mut stats,
        );
        assert!(stats.work <= 2048);
        (model, stats, trace)
    };
    let (original, _, expected) = run(Ranking::Size);
    original.unwrap();
    let (fixed, _, trace) = run(Ranking::Learned(&costs));
    assert_eq!(fixed.unwrap_err(), search::OUT_OF_WORK);
    assert_eq!(trace, expected);
    let (adaptive, stats, trace) = run(Ranking::Adaptive(&costs));
    let model = adaptive.unwrap();
    assert_eq!(trace, expected);
    assert_eq!(stats.selected_size, Some(true));
    assert!(stats.size_work > 0 && stats.size_work < stats.work);
    assert_eq!(model.predict(&[8, 4]), Some(4));
    assert_eq!(model.predict(&[77, 123]), Some(77));
}

#[test]
fn exhaustive_probes_repair_only_observed_exceptions_without_requerying() {
    use std::collections::HashSet;
    let rows = [vec![10, 9], vec![21, 15], vec![10, 9], vec![34, 12]];
    let labels = rows.each_ref().map(|r| r[0]);
    let mut queried: HashSet<Vec<u64>> = rows.iter().cloned().collect();
    let f = |r: &[u64]| match r {
        [137, 91] => 228,
        [129, 39] => 0,
        _ => r[0],
    };
    let mut stats = Stats::default();
    let p = learn_checked(
        &rows,
        &[8, 8],
        &labels,
        8,
        |r| {
            assert!(queried.insert(r.to_vec()));
            Ok(f(r))
        },
        Ranking::Adaptive(&Costs::builtin()),
        WORK_LIMIT,
        Counterexamples::Auto,
        &mut stats,
    )
    .unwrap();
    assert_eq!(p.queries, 65536 - 3);
    assert_eq!(stats.queries, p.queries);
    assert!(stats.coverage.exhaustive);
    assert_eq!(stats.coverage.checked, 65536);
    assert_eq!(stats.coverage.found, 2);
    assert_eq!(stats.coverage.corrections, 2);
    assert_eq!(stats.coverage.refits, 0);
    assert_eq!(queried.len(), 65536);
    for r in queried {
        assert_eq!(p.predict(&r), Some(f(&r)));
    }
    let body = p.expression(&["x".into(), "y".into()]).unwrap();
    assert!(body.contains("137u8") && body.contains("y"));
}

#[test]
fn probes_reopen_dormant_fields_and_share_the_refinement_budget() {
    let rows = [vec![4, 8], vec![3, 5], vec![11, 6]];
    let f = |r: &[u64]| if r[1] == 1 { 1 } else { 0 };
    for (width, mode) in [
        (8, Counterexamples::Exhaustive),
        (64, Counterexamples::Auto),
    ] {
        let run = |budget| {
            let mut stats = Stats::default();
            let p = learn_checked(
                &rows,
                &[width, width],
                &[0; 3],
                8,
                |r| Ok(f(r)),
                Ranking::Adaptive(&Costs::builtin()),
                budget,
                mode,
                &mut stats,
            );
            assert!(stats.work <= budget);
            assert_eq!(stats.coverage.exhaustive, width == 8);
            assert_eq!(stats.coverage.refits, 1);
            assert_eq!(stats.coverage.corrections, 0);
            assert!(stats.coverage.found > 0);
            (p, stats)
        };
        let (p, stats) = run(WORK_LIMIT);
        let p = p.unwrap();
        assert_eq!(p.predict(&[90, 1]), Some(1));
        assert_eq!(p.predict(&[90, 2]), Some(0));
        if width == 64 {
            assert!(stats.coverage.queries <= 4096);
            assert_eq!(p.predict(&[u64::MAX, u64::MAX]), Some(0));
        }
        let (failed, short) = run(1);
        assert_eq!(failed.unwrap_err(), search::OUT_OF_WORK);
        assert_eq!(short.queries, stats.queries);
        assert_eq!(short.selected_size, None);
    }
}

#[test]
fn exhaustive_requests_and_bad_teacher_answers_fail_closed() {
    let rows = [vec![2], vec![3]];
    let mut stats = Stats::default();
    let err = learn_checked(
        &rows,
        &[32],
        &[2, 3],
        8,
        |_| panic!("too wide"),
        Ranking::Size,
        WORK_LIMIT,
        Counterexamples::Exhaustive,
        &mut stats,
    )
    .unwrap_err();
    assert!(err.contains("16 input bits"));
    assert_eq!(stats, Stats::default());
    for bad in [Err("failed probe".to_owned()), Ok(256)] {
        let err = learn_checked(
            &rows,
            &[8],
            &[2, 3],
            8,
            |r| {
                if r == [13] {
                    bad.clone()
                } else {
                    Ok(r[0])
                }
            },
            Ranking::Size,
            WORK_LIMIT,
            Counterexamples::Auto,
            &mut stats,
        )
        .unwrap_err();
        assert!(err.contains("failed probe") || err.contains("result type"));
        assert!(!stats.coverage.exhaustive);
        assert!(stats.coverage.queries > 0);
        assert_eq!(stats.selected_size, None);
    }
}

#[test]
fn absent_option_payloads_have_one_canonical_teacher_answer() {
    use std::collections::HashSet;
    let rows = [vec![0, 0], vec![1, 12], vec![1, 1]];
    let mut seen: HashSet<_> = rows.iter().cloned().collect();
    let mut stats = Stats::default();
    let model = learn_checked_with_options(
        &rows,
        &[1, 8],
        &[0, 12, 1],
        8,
        |r| {
            assert_eq!(r[0], 1);
            assert!(seen.insert(r.to_vec()));
            Ok(r[1])
        },
        Ranking::Size,
        WORK_LIMIT,
        Counterexamples::Exhaustive,
        &[(0, 2)],
        &mut stats,
    )
    .unwrap();
    assert_eq!(stats.coverage.checked, 257);
    assert!(stats.coverage.exhaustive);
    assert_eq!(stats.coverage.found, 0);
    assert_eq!(model.queries, 254);
    assert_eq!(seen.len(), 257);
    assert_eq!(model.predict(&[0, 0]), Some(0));
    for tag in [(2, 4), (0, 1), (1, 2)] {
        assert!(learn_checked_with_options(
            &rows,
            &[1, 8],
            &[0, 12, 1],
            8,
            |_| panic!(),
            Ranking::Size,
            WORK_LIMIT,
            Counterexamples::Auto,
            &[tag],
            &mut stats
        )
        .is_err());
    }
}

#[test]
fn adaptive_joins_two_composite_operands_under_one_budget() {
    let target = |r: &[u64]| ((r[0] ^ (r[0] >> 1)) + (r[1] ^ (r[1] >> 1))) & 255;
    let mut rows = vec![
        vec![21, 34],
        vec![231, 89],
        vec![0, 255],
        vec![255, 0],
        vec![255, 255],
        vec![89, 89],
        vec![157, 0],
        vec![0, 0],
    ];
    for i in 0..64 {
        rows.push(vec![i * 3, (i * 101 + 11) & 255]);
    }
    let labels = rows.iter().map(|r| target(r)).collect::<Vec<_>>();
    let mut stats = Stats::default();
    let fit = learn_with(
        &rows,
        &[8, 8],
        &labels,
        8,
        |r| Ok(target(r)),
        Ranking::Adaptive(&Costs::builtin()),
        65536,
        &mut stats,
    )
    .unwrap();
    assert!(stats.size_work > 0 && stats.work > stats.size_work && stats.work <= 65536);
    for x in 0..256 {
        for y in 0..256 {
            assert_eq!(fit.predict(&[x, y]), Some(target(&[x, y])));
        }
    }
}

#[test]
fn compact_probes_cover_interior_points_without_claiming_global_coverage() {
    let rows = [vec![901, 555], vec![1600, 600], vec![444, 2345]];
    let labels = rows.each_ref().map(|r| r[0] ^ r[1]);
    let f = |r: &[u64]| r[0] ^ r[1] ^ u64::from(r == [83, 169] || r == [8123, 9654]);
    let mut known: std::collections::HashSet<_> = rows.iter().cloned().collect();
    let mut stats = Stats::default();
    let fit = learn_checked(
        &rows,
        &[32, 64],
        &labels,
        64,
        |r| {
            assert!(known.insert(r.to_vec()));
            Ok(f(r))
        },
        Ranking::Adaptive(&Costs::builtin()),
        WORK_LIMIT,
        Counterexamples::Auto,
        &mut stats,
    )
    .unwrap();
    assert!(!stats.coverage.exhaustive);
    assert_eq!(stats.coverage.checked, known.len());
    assert!(stats.queries <= QUERY_LIMIT);
    assert_eq!(stats.coverage.corrections, 1);
    assert_eq!(stats.coverage.found, 1);
    let side = stats.coverage.grid_side as u64;
    assert!(side > 169);
    for x in 0..side {
        for y in 0..side {
            assert!(known.contains(&[x, y][..]));
            assert_eq!(fit.predict(&[x, y]), Some(f(&[x, y])));
        }
    }
    assert!(!known.contains(&[8123, 9654][..]));
    assert_eq!(fit.predict(&[8123, 9654]), Some(8123 ^ 9654));
}

#[test]
fn adjacent_grid_disagreements_require_a_refit() {
    let rows = [vec![803, 456], vec![900, 1000]];
    let mut stats = Stats::default();
    let failed = learn_checked(
        &rows,
        &[32, 32],
        &[0, 0],
        32,
        |r| Ok(u64::from(r[0] == 47 && matches!(r[1], 18 | 19))),
        Ranking::Size,
        1,
        Counterexamples::Auto,
        &mut stats,
    );
    assert_eq!(failed.unwrap_err(), search::OUT_OF_WORK);
    assert_eq!(stats.coverage.found, 2);
    assert_eq!(stats.coverage.corrections, 0);
    assert_eq!(stats.coverage.refits, 1);
    assert!(stats.selected_size.is_none());
}

#[test]
fn guided_probes_only_suggest_inputs_and_never_supply_labels() {
    use makoto_core::FnId;
    use makoto_front::{check_package, Options};
    use std::collections::HashSet;
    let source = b"
fn other(x: u64) -> u64 { if x == 432198765u64 { 5u64 } else { x } }
fn teacher(x: u64, y: u64) -> u64 {
    let first = 9123456789012345678u64;
    if y == 17123456789012345678u64 && x == first { 111u64 } else { x ^ y }
}
fn main() {}";
    let p = check_package(
        &[("src/main.mkt", source.as_slice())],
        &Options {
            package: "suggestions".into(),
            ..Default::default()
        },
    )
    .unwrap()
    .program;
    let id = FnId(p.fns.iter().position(|f| f.name.name == "teacher").unwrap() as u32);
    let point = [9123456789012345678, 17123456789012345678];
    let hints = comparisons::comparison_values(&p, id);
    assert_eq!(hints, [point[1], point[0]]);
    let rows = [
        vec![803, 456],
        vec![900, 1000],
        vec![1, 2],
        vec![4121, 1312],
    ];
    let labels = rows.each_ref().map(|r| r[0] ^ r[1]);
    let mut stats = Stats::default();
    let mut queried: HashSet<_> = rows.iter().cloned().collect();
    let fitted = learn_checked_with_core(
        &rows,
        &[64, 64],
        &labels,
        64,
        |r| {
            assert!(queried.insert(r.to_vec()));
            // A deliberately different oracle distinguishes input guidance
            // from copying either branch of the inspected function.
            Ok(if r == point { 222 } else { r[0] ^ r[1] })
        },
        Ranking::Adaptive(&Costs::builtin()),
        WORK_LIMIT,
        Counterexamples::Guided,
        &[],
        Some((&p, id)),
        &mut stats,
    )
    .unwrap();
    assert_eq!(fitted.predict(&point), Some(222));
    assert_eq!(stats.coverage.guided_found, 1);
    assert_eq!(stats.coverage.corrections, 1);
    assert!(!stats.coverage.exhaustive);
    assert_eq!(queried.len(), stats.coverage.checked);
    assert_eq!(queried.len(), rows.len() + stats.queries);
    assert_eq!(stats.coverage.grid_side, 0);
    for x in point[0] - 1..=point[0] + 1 {
        for y in point[1] - 1..=point[1] + 1 {
            assert!(queried.contains(&[x, y][..]));
            if [x, y] != point {
                assert_eq!(fitted.predict(&[x, y]), Some(x ^ y));
            }
        }
    }
    let error = learn_checked(
        &rows,
        &[64, 64],
        &labels,
        64,
        |_| panic!("no teacher Core"),
        Ranking::Size,
        WORK_LIMIT,
        Counterexamples::Guided,
        &mut stats,
    )
    .unwrap_err();
    assert!(error.contains("checked teacher"));
    assert_eq!(stats, Stats::default());
}

#[test]
fn opaque_bisects_both_ends_of_a_right_hand_field_without_requerying() {
    let rows = [vec![35, 101], vec![18, 207], vec![9, 633]];
    let mut known: std::collections::HashSet<_> = rows.iter().cloned().collect();
    let (lo, hi) = (u64::MAX / 3, u64::MAX / 3 + (1 << 54));
    let answer = |y| if (lo..=hi).contains(&y) { 53 } else { 0 };
    let mut stats = Stats::default();
    let fit = learn_checked(
        &rows,
        &[32, 64],
        &[0; 3],
        8,
        |r| {
            assert!(known.insert(r.to_vec()));
            Ok(answer(r[1]))
        },
        Ranking::Size,
        WORK_LIMIT,
        Counterexamples::Opaque,
        &mut stats,
    )
    .unwrap();
    let c = stats.coverage;
    assert_eq!((c.range_guards, c.corrections, c.refits), (1, 0, 0));
    assert!(c.opaque_found > 0 && c.opaque_found <= c.found);
    assert_eq!((c.guidance_values, c.guided_queries), (0, 0));
    assert_eq!(c.checked, known.len());
    assert_eq!(fit.queries, known.len() - rows.len());
    assert!(!c.exhaustive && fit.queries < QUERY_LIMIT);
    for y in [0, lo - 1, lo, lo + 5, hi, hi + 1, u64::MAX] {
        assert_eq!(fit.predict(&[452, y]), Some(answer(y)));
    }
}

#[test]
fn opaque_requires_a_matching_cache_even_after_successful_local_checks() {
    let rows = [vec![275, 304], vec![362, 511]];
    let mut stats = Stats::default();
    // Both extremes are observed. A guard at one end misses the other.
    let result = learn_checked(
        &rows,
        &[64, 64],
        &[0, 0],
        8,
        |r| {
            Ok(if r[0] == u64::MAX {
                12
            } else {
                u64::from(r[1] == 1)
            })
        },
        Ranking::Size,
        1,
        Counterexamples::Opaque,
        &mut stats,
    );
    assert_eq!(result.unwrap_err(), search::OUT_OF_WORK);
    assert!(stats.coverage.found > 1);
    assert_eq!(
        (stats.coverage.range_guards, stats.coverage.corrections),
        (0, 0)
    );
    assert_eq!(stats.coverage.refits, 1);
}

#[test]
fn opaque_confirms_shifted_copies_in_both_directions() {
    let rows = [vec![13, 19], vec![521, 678], vec![503, 53]];
    for left in [true, false] {
        let transform = |y: u64| if left { y << 13 } else { y >> 13 };
        let answer = |r: &[u64]| if r[0] == transform(r[1]) { r[0] } else { 0 };
        let mut stats = Stats::default();
        let fit = learn_checked(
            &rows,
            &[64, 64],
            &[0; 3],
            64,
            |r| Ok(answer(r)),
            Ranking::Size,
            WORK_LIMIT,
            Counterexamples::Opaque,
            &mut stats,
        )
        .unwrap();
        assert_eq!(stats.coverage.shift_guards, 1);
        assert!(stats.coverage.found >= 3);
        for y in [0, 123456789, 1 << 63, u64::MAX] {
            let x = transform(y);
            assert_eq!(fit.predict(&[x, y]), Some(x));
            assert_eq!(fit.predict(&[x ^ 1, y]), Some(0));
        }
    }
}

#[test]
fn opaque_preserves_option_padding_and_propagates_bad_teacher_results() {
    let rows = [vec![0, 0], vec![1, 17]];
    for invalid in [false, true] {
        let mut stats = Stats::default();
        let err = learn_checked_with_options(
            &rows,
            &[1, 64],
            &[0, 0],
            8,
            |r| {
                assert!(r[0] == 1 || r[1] == 0);
                if r[1] == u64::MAX - 41 {
                    return if invalid {
                        Ok(256)
                    } else {
                        Err("query failed".into())
                    };
                }
                Ok(0)
            },
            Ranking::Size,
            WORK_LIMIT,
            Counterexamples::Opaque,
            &[(0, 2)],
            &mut stats,
        )
        .unwrap_err();
        assert_eq!(
            err,
            if invalid {
                "counterexample exceeded the result type"
            } else {
                "query failed"
            }
        );
        assert!(stats.coverage.opaque_queries > 0 && stats.queries <= QUERY_LIMIT);
    }
}

#[test]
fn opaque_rejects_a_shift_guard_that_only_works_for_odd_results() {
    let rows = [vec![8193, 11], vec![16385, 23], vec![32775, 19]];
    let mut stats = Stats::default();
    let mut even = false;
    let result = learn_checked(
        &rows,
        &[64, 64],
        &[0; 3],
        64,
        |r| {
            let relation = r[1] == r[0] >> 13;
            even |= relation && r[1] > 0 && r[1] % 2 == 0;
            Ok(if relation && r[1] % 2 == 1 { r[1] } else { 0 })
        },
        Ranking::Size,
        1,
        Counterexamples::Opaque,
        &mut stats,
    );
    assert!(even && stats.coverage.found >= 3);
    assert_eq!(stats.coverage.shift_guards, 0);
    assert_eq!(stats.coverage.refits, 1);
    assert_eq!(result.unwrap_err(), search::OUT_OF_WORK);
}

#[test]
fn opaque_crosses_unpaired_values_and_checks_the_whole_neighborhood() {
    let rows = [vec![9, 23], vec![5, 6], vec![71, 50]];
    let values: Vec<_> = (1..=64).map(|v| u64::MAX - v * 179).collect();
    // The last product corner must still fit when the caller supplies
    // 64 nonzero values. Also include a separate asymmetric match.
    let points = [[values[63], values[63]], [values[44], values[2]]];
    let mut known: std::collections::HashSet<_> = rows.iter().cloned().collect();
    let mut stats = Stats::default();
    let fit = learn_opaque(
        &rows,
        &[64; 2],
        &[0; 3],
        8,
        |r| {
            assert!(known.insert(r.to_vec()));
            Ok(if points.iter().any(|p| r == p) { 17 } else { 0 })
        },
        Ranking::Size,
        WORK_LIMIT,
        &[],
        &values,
        QUERY_LIMIT,
        &mut stats,
    )
    .unwrap();
    let c = stats.coverage;
    assert_eq!((c.probe_values, c.value_found, c.corrections), (64, 2, 2));
    assert_eq!(c.value_queries, 4096 + 16);
    assert_eq!((c.guided_queries, c.opaque_queries, c.refits), (0, 0, 0));
    assert!(!c.exhaustive && c.checked == known.len());
    assert_eq!(fit.queries, c.checked - rows.len());
    for [x, y] in points {
        for a in x - 1..=x + 1 {
            for b in y - 1..=y + 1 {
                assert!(known.contains(&[a, b][..]));
                assert_eq!(
                    fit.predict(&[a, b]),
                    Some(if [a, b] == [x, y] { 17 } else { 0 })
                );
            }
        }
    }
    assert_eq!(fit.predict(&[values[2], values[44]]), Some(0));
}

#[test]
fn opaque_validates_the_allowance_and_vocabulary_before_querying() {
    let mut stats = Stats::default();
    for (values, limit) in [
        (vec![], QUERY_LIMIT - 1),
        (vec![], MAX_OPAQUE_QUERIES + 1),
        (vec![75, 75], QUERY_LIMIT),
        ((0..65).collect(), QUERY_LIMIT),
    ] {
        let e = learn_opaque(
            &[vec![1], vec![2]],
            &[64],
            &[0, 0],
            8,
            |_| panic!("invalid inputs"),
            Ranking::Size,
            WORK_LIMIT,
            &[],
            &values,
            limit,
            &mut stats,
        )
        .unwrap_err();
        assert!(e.contains("opaque"));
        assert_eq!(stats, Stats::default());
    }
}

#[test]
fn opaque_larger_allowance_covers_the_byte_corner_and_preserves_full_width_checks() {
    let rows = [vec![1999, 70], vec![345, 1212]];
    let mut stats = Stats::default();
    let mut high = false;
    let model = learn_opaque(
        &rows,
        &[64; 2],
        &[0; 2],
        16,
        |r| {
            high |= r == [(1 << 63) - 1, (1 << 48) + 1];
            Ok(u64::from(r == [255, 249]))
        },
        Ranking::Size,
        WORK_LIMIT,
        &[],
        &[],
        MAX_OPAQUE_QUERIES,
        &mut stats,
    )
    .unwrap();
    assert!(high);
    assert!(stats.queries > QUERY_LIMIT && stats.queries <= MAX_OPAQUE_QUERIES);
    assert!(stats.coverage.grid_side > 256 && !stats.coverage.exhaustive);
    assert_eq!(stats.coverage.corrections, 1);
    assert_eq!(model.predict(&[255, 249]), Some(1));
    assert_eq!(model.predict(&[256, 249]), Some(0));
}

#[test]
fn opaque_unrelated_values_do_not_fabricate_an_answer_or_bypass_type_checks() {
    let rows = [vec![4, 8], vec![15, 16]];
    let mut stats = Stats::default();
    let values = [0, 37, u64::MAX];
    let err = learn_opaque(
        &rows,
        &[16, 64],
        &[0, 0],
        8,
        |r| {
            assert!(r[0] <= 65535);
            Ok(if r == [37, u64::MAX] { 256 } else { 0 })
        },
        Ranking::Size,
        WORK_LIMIT,
        &[],
        &values,
        QUERY_LIMIT,
        &mut stats,
    )
    .unwrap_err();
    assert_eq!(err, "counterexample exceeded the result type");
    assert!(stats.coverage.value_queries > 0);
    let model = learn_opaque(
        &rows,
        &[16, 64],
        &[0, 0],
        8,
        |r| {
            assert!(r[0] <= 65535);
            Ok(0)
        },
        Ranking::Size,
        WORK_LIMIT,
        &[],
        &values,
        QUERY_LIMIT,
        &mut stats,
    )
    .unwrap();
    assert_eq!(stats.coverage.value_found, 0);
    assert_eq!(stats.coverage.corrections, 0);
    assert!(stats.coverage.opaque_queries > 0 && stats.queries <= QUERY_LIMIT);
    assert_eq!(model.predict(&[37, u64::MAX]), Some(0));
}

#[test]
fn comparison_bit_is_one_parity_over_the_bounded_prefix() {
    use std::cmp::Ordering::*;
    assert!(!comparison_bit(&[]));
    assert!(!comparison_bit(&[Greater, Equal]));
    assert!(comparison_bit(&[Greater, Less, Equal]));
    assert!(!comparison_bit(&[Less, Greater, Less]));
    assert!(!comparison_bit(&[Less; 33]));
    assert!(comparison_bit(&[Less; 31]));
}

#[test]
fn one_bit_recovers_close_guards_after_a_boundary_hit() {
    let points = [
        [1, u64::MAX - 1],
        [0x1234_5678_9abc_def0, 0xe123_4567_89ab_cdef],
        [0x1248_1234_5678_9abc, 0x3456_789a_bcde_f012],
    ];
    check_boundary_pair(points, 4096, 2);
}

#[test]
fn one_bit_revisits_a_lone_change_after_a_deferred_relationship_hit() {
    // Setting the second field of training row [72, 88] equal to
    // its first exposes the outer guard. The bit sweep can reach
    // that same point before the deferred checks run.
    check_boundary_pair(
        [
            [72, 72],
            [0x1234_5678_9abc_def0, 0xe123_4567_89ab_cdef],
            [0x1248_1234_5678_9abc, 0x3456_789a_bcde_f012],
        ],
        4096,
        3,
    );
}

#[test]
fn one_bit_retries_a_lone_boundary_change_after_eleven_levels() {
    // The other two guards straddle the midpoint of a single fine cell.
    check_boundary_pair(
        [
            [1, u64::MAX - 1],
            [0xbde4_1234_5678_9abc, 0x7201_2345_6789_abcd],
            [0xbdf6_abcd_1234_5678, 0x2718_2818_2845_9045],
        ],
        4608,
        2,
    );
}

fn check_boundary_pair(points: [[u64; 2]; 3], bit_limit: usize, feedback_hits: usize) {
    let rows = [vec![33, 43], vec![72, 88], vec![230, 91]];
    let mut seen: std::collections::HashSet<_> = rows.iter().cloned().collect();
    let mut bits = 0;
    let mut stats = Stats::default();
    let model = learn_with_bit(
        &rows,
        &[64; 2],
        &[0; 3],
        8,
        |r, request| {
            assert!(seen.insert(r.to_vec()));
            let mut parity = false;
            let mut y = 0;
            for (i, &[a, b]) in points.iter().enumerate() {
                parity ^= a < r[0]; // Reversed operands.
                if a == r[0] {
                    parity ^= r[1] < b;
                    if b == r[1] {
                        y = i as u64 + 1;
                        break;
                    }
                }
            }
            bits += usize::from(request);
            Ok((y, request.then_some(parity)))
        },
        Ranking::Size,
        WORK_LIMIT,
        &[],
        QUERY_LIMIT,
        &mut stats,
    )
    .unwrap();
    let c = stats.coverage;
    assert_eq!(
        (c.found, c.feedback_found, c.corrections),
        (3, feedback_hits, 3)
    );
    assert_eq!((c.feedback_bits, c.feedback_queries), (bits, bits));
    assert!(bits <= bit_limit && bits < stats.queries && stats.queries <= QUERY_LIMIT);
    assert_eq!((c.probe_values, c.guidance_values), (0, 0));
    assert_eq!(c.checked, seen.len());
    for (i, point) in points.iter().enumerate() {
        assert_eq!(model.predict(point), Some(i as u64 + 1));
        assert!(seen.contains(&[point[0] + 1, point[1] - 1][..]));
        assert_eq!(model.predict(&[point[0] + 1, point[1] - 1]), Some(0));
    }
}

#[test]
fn one_bit_recovers_two_canceling_pairs_on_an_initially_flat_axis() {
    // The two y pairs each occupy one 128th of the word. The first
    // straddles its bin midpoint, the second its three-quarter mark.
    let points = [
        [0x8372_9d41, 0x3234_91d7],
        [0x64c2_3719, 0x33b1_a23d],
        [0xa7b1_4e53, 0xad25_f145],
        [0x45d3_c891, 0xadb9_3741],
    ];
    check_four_one_bit_guards(32, points, 4096);
}

#[test]
fn one_bit_recovers_pairs_still_flat_after_midpoints() {
    // Both y pairs share their top eight bits. Their first differing
    // bits are the ninth and tenth respectively.
    let points = [
        [0x824b_9ce1, 0x5242_11d1],
        [0x1631_cc15, 0x52af_6663],
        [0xe4a6_3417, 0xcf06_0495],
        [0x35c3_18d1, 0xcf73_65db],
    ];
    check_four_one_bit_guards(32, points, 16_384);
}

#[test]
fn one_bit_recovers_a_close_pair_alongside_two_visible_changes() {
    // The last two y values stay in the same 1/4096 interval but
    // straddle its midpoint.
    let points = [
        [0x4bae_fe61_6c0a_97ba, 0x1b11_6777_8a92_a15f],
        [0x8aed_3d49_5bb4_2a97, 0xf71b_a4b1_2dbb_7717],
        [0x329e_c70b_437a_32e5, 0xa6e2_3f51_abce_451d],
        [0xd57b_d211_b1d7_5c93, 0xa6ed_8bca_b0fb_1234],
    ];
    check_four_one_bit_guards(64, points, 16_384);
}

#[test]
fn one_bit_retries_a_cancelled_pair_beyond_the_fourteenth_bit() {
    // Both pairs disappear on the first sweep. The first pair straddles
    // a bin midpoint, while the second differs first at bit 15 from the top.
    let points = [
        [0x3137_e159_3adb_6012, 0x5830_2345_98dc_4c8c],
        [0x486a_b212_8b93_bea1, 0x59a0_4554_1122_1122],
        [0x7085_8553_145a_d2e7, 0x9281_4967_9343_5001],
        [0xa15e_8887_fe21_38a6, 0x9283_0734_c219_0020],
    ];
    check_four_one_bit_guards(64, points, 34_816);
}

#[test]
fn one_bit_finds_a_narrow_pair_between_dyadic_cuts() {
    // The second pair agrees through the top 16 bits. An off-center
    // cut exposes both changes after the first pair cancels.
    let points = [
        [0xe1cd_d721, 0x7043_371e],
        [0xd45b_0bc4, 0x70de_cc01],
        [0x4ef6_a56e, 0xba0d_b600],
        [0x2bcd_e54a, 0xba0d_b700],
    ];
    check_four_one_bit_guards(32, points, 34_816);
}

#[test]
fn one_bit_still_bisects_after_both_axes_are_flat_at_depth_ten() {
    let points = [
        [0x4dfe_f123, 0x410a_ba21],
        [0x3692_c321, 0x4132_f441],
        [0xacbe_a112, 0xb301_f561],
        [0xba54_0e17, 0xb31e_7526],
    ];
    check_four_one_bit_guards(32, points, 8192);
}

#[test]
fn one_bit_finds_narrow_pairs_near_the_edge_of_a_cell() {
    // The second pair stays in the outer quarter of a 2,048-way cell.
    // Exercise both an early and a late first change, on the second axis.
    for [a, b, c, d] in [
        [0x4240_0011, 0x43c0_2203, 0x5303_5000, 0x5303_8000],
        [0x410a_ba21, 0x4132_f441, 0x6001_4000, 0x6001_8000],
        [0x4240_0011, 0x43c0_2203, 0x5304_6000, 0x5306_6000],
        [0x5242_11d1, 0x52af_6663, 0x531b_1000, 0x531b_6000],
        [0x410a_ba21, 0x416a_f441, 0x6000_5000, 0x6001_7000],
    ] {
        let points = [
            [0x1234_5678, a],
            [0x3344_5566, b],
            [0xa739_2997, c],
            [0x8427_1911, d],
        ];
        check_four_one_bit_guards(32, points, 34_816);
    }
}

#[test]
fn one_bit_retries_when_both_pairs_hide_between_all_binary_cuts() {
    // Both pairs stay within a 2,048-way cell on the second axis.
    let points = [
        [0x1234_5678, 0x4109_0001],
        [0x3344_5566, 0x4119_0123],
        [0xa739_2997, 0x6169_0001],
        [0x8427_1911, 0x6179_0123],
    ];
    check_four_one_bit_guards(32, points, 13_312);
}

#[test]
fn one_bit_retries_flat_cells_near_thirds_and_edges() {
    let step = 1u64 << (32 - 11);
    let at = |cell: u64, part: u64| cell * step + part * (step / 16);
    for (a, b) in [
        // All binary probes miss both pairs. These straddle the two
        // cuts near one third and two thirds in separate fine cells.
        (at(201, 5), at(806, 11)),
        // An edge cut reveals one pair. The active sweep must then
        // find another pair in the outer eighth of an odd cell.
        (at(200, 15), at(807, 14)),
    ] {
        let targets = [a - 1024, a + 1024, b - 1024, b + 1024];
        for ys in [targets, targets.map(|y| (1 << 32) - y)] {
            let points = std::array::from_fn(|i| [0x1734_0011 + i as u64 * 0x2000_0000, ys[i]]);
            check_four_one_bit_guards(32, points, 14_336);
        }
    }
}

#[test]
fn one_bit_staggers_flat_cuts_in_opposite_blocks() {
    for width in [16, 32, 64] {
        let step = 1u64 << (width - 11);
        // The last of eight blocks probes 21/32 in its second cell.
        // Check its reflection and two unchanged neighboring blocks.
        for (cell, part) in [(1209, 21), (838, 11), (1201, 25), (846, 7)] {
            let center = cell * step + part * (step / 32);
            let radius = (step / 256).max(1);
            let (a, b) = (center - radius, center + radius);
            let mut seen = std::collections::HashSet::new();
            bit::probe(&[width], QUERY_LIMIT, false, |row| {
                assert!(seen.insert(row[0]));
                let bit = (a..b).contains(&row[0]);
                Ok(Some((feedback::Trace::from_bit(Some(bit)), false)))
            })
            .unwrap();
            for x in [a - 1, a, b - 1, b] {
                assert!(seen.contains(&x), "{width} {cell} {x}");
            }
            assert!(seen.len() <= 34_816);
        }
    }
}

#[test]
fn one_bit_stops_a_flat_retry_after_two_distinct_brackets() {
    let step = 1u64 << (32 - 11);
    // The first interval flips both probes. They reveal only one
    // pair. Continue to the second interval before stopping the retry.
    let xs = [
        201 * step + step / 4,
        201 * step + 3 * step / 4,
        421 * step + 10 * step / 16,
        421 * step + 12 * step / 16,
    ];
    for axis in 0..2 {
        let mut seen = std::collections::HashSet::new();
        let mut attempts = 0;
        bit::probe(&[32; 2], QUERY_LIMIT, false, |row| {
            let x = row[axis];
            seen.insert(x);
            attempts += 1;
            let bit = xs.iter().fold(false, |v, &t| v ^ (x < t));
            Ok(Some((feedback::Trace::from_bit(Some(bit)), false)))
        })
        .unwrap();
        for x in xs {
            assert!(seen.contains(&x) && seen.contains(&(x - 1)));
        }
        assert!(attempts < 10_000, "{attempts}");
    }
}

#[test]
fn one_bit_bisects_the_eighth_next_to_the_midpoint_after_an_early_retry() {
    // The second pair contains the 9/16 cut but neither neighbor at
    // 1/2 or 4/7. The first pair appears after one flat sweep.
    let points = [
        [0x1234_5678, 0x4240_0011],
        [0x3344_5566, 0x43c0_2203],
        [0xa739_2997, 0x5311_d000],
        [0x8427_1911, 0x5312_2000],
    ];
    check_four_one_bit_guards(32, points, 26_624);
}

#[test]
fn one_bit_staggers_cuts_after_two_or_more_flat_sweeps() {
    // The first pair becomes visible at depth ten. The second pair
    // contains 7/16 of its fine cell, just beyond the 3/7 cut.
    let points = [
        [0x1234_5678, 0x410a_ba21],
        [0x3344_5566, 0x416a_f441],
        [0xa739_2997, 0x530d_f000],
        [0x8427_1911, 0x530f_0000],
    ];
    check_four_one_bit_guards(32, points, 26_624);
}

#[test]
fn one_bit_staggers_the_first_retry_at_both_ends_and_near_quarters() {
    // The first pair appears only after the initial grid. The second
    // straddles 1/32, 1/16, 25/128 or 97/128 of an even fine cell. Reflect
    // it into an odd cell and require both orientations to work.
    for cut in [0x5341_0000, 0x5302_0000, 0x5306_4000, 0x5318_4000] {
        for center in [cut, (1u64 << 32) - cut] {
            let points = [
                [0x1234_5678, 0x4240_0011],
                [0x3344_5566, 0x43c0_2203],
                [0xa739_2997, center - 0x1000],
                [0x8427_1911, center + 0x1000],
            ];
            check_four_one_bit_guards(32, points, 34_816);
        }
    }
}

#[test]
fn one_bit_staggers_the_last_binary_retry() {
    // The first pair straddles a depth-eleven boundary. In the other
    // cell only the cut at 11/12 (or its reflection) reveals the pair.
    for center in [0x531d_5555, (1u64 << 32) - 0x531d_5555] {
        let points = [
            [0x1234_5678, 0x411c_0011],
            [0x3344_5566, 0x4124_2233],
            [0xa739_2997, center - 0x1000],
            [0x8427_1911, center + 0x1000],
        ];
        check_four_one_bit_guards(32, points, 34_816);
    }
}

#[test]
fn one_bit_reaches_the_first_quarter_of_an_outer_eighth() {
    for center in [0x3410_0000, (1u64 << 32) - 0x3410_0000] {
        let points = [
            [0x1234_5678, 0x1304_0311],
            [0x3344_5566, 0x854a_a211],
            [0xa739_2997, center - 0x1000],
            [0x8427_1911, center + 0x1000],
        ];
        check_four_one_bit_guards(32, points, 2_048);
    }
}

#[test]
fn one_bit_staggers_short_and_deep_cuts_in_reflected_cells() {
    // One pair is initially visible or straddles a later grid line.
    // The other pair fits tightly around a nonbinary or staggered cut.
    // Reflect the outer guards to check both sides of each block.
    for (depth, phase, part, divisor) in [
        (7, 0, 3, 64),
        (7, 0, 7, 8),
        (7, 4, 1, 8),
        (7, 4, 15, 32),
        (7, 2, 87, 128),
        (7, 3, 239, 256),
        (7, 3, 7, 8),
        // The first quarter of the gap from 128 to 205 in 512ths.
        (7, 4, 589, 2048),
        // The next group splits the same gap from the other end.
        (7, 20, 743, 2048),
        (7, 6, 45, 128),
        (7, 7, 9, 32),
        (7, 7, 179, 256),
        (7, 0, 3, 32),
        (7, 1, 205, 512),
        (7, 1, 9, 32),
        (7, 3, 51, 256),
        (7, 3, 49, 128),
        (7, 3, 29, 64),
        (7, 5, 5, 16),
        (7, 5, 11, 32),
        (7, 5, 51, 256),
        (7, 5, 27, 128),
        (7, 2, 23, 256),
        (7, 2, 13, 128),
        // First third of the gap from 307/512 to 3/4.
        (7, 3, 499, 768),
        (7, 2, 9, 64),
        (7, 2, 23, 128),
        (7, 2, 7, 32),
        (7, 2, 7, 16),
        (7, 2, 15, 32),
        (7, 2, 443, 512),
        (7, 3, 3, 64),
        (7, 3, 1, 16),
        (7, 4, 57, 128),
        (7, 1, 19, 32),
        (7, 4, 19, 32),
        (7, 5, 7, 8),
        (7, 6, 3, 64),
        (7, 7, 7, 64),
        (7, 4, 205, 512),
        (7, 7, 41, 256),
        (8, 0, 109, 112),
        (8, 1, 3, 40),
        (8, 5, 3, 40),
        (8, 3, 27, 32),
        (8, 6, 47, 128),
        (8, 1, 11, 64),
        (8, 2, 11, 64),
        (8, 4, 31, 32),
        (8, 1, 25, 64),
        (8, 5, 9, 32),
        (8, 5, 31, 128),
        (9, 6, 3, 64),
        (9, 0, 5, 64),
        (9, 3, 3, 64),
        (9, 1, 43, 128),
        (9, 6, 11, 25),
        (9, 6, 31, 64),
        (9, 1, 91, 256),
        (9, 6, 165, 256),
        (10, 3, 3, 16),
        (10, 5, 1, 48),
        (10, 2, 2, 5),
        (10, 6, 3, 5),
        (10, 1, 1, 8),
        (10, 0, 5, 12),
    ] {
        for width in [32, 64] {
            let grid = 1u64 << (width - depth);
            let pivot = (1u64 << (width - 2)) + grid;
            let (block, cell, radius, limit) = if depth == 7 {
                (80, grid, 5 * grid, 3_072)
            } else if depth == 8 || (depth == 10 && part == 3) {
                // The cuts near 3/16 follow both center probes.
                (1200, 1u64 << (width - 11), grid / 4, 30_720)
            } else if depth == 9 && matches!(part, 31 | 91 | 165) {
                // These cuts follow both probes near 7/16, on
                // the twelfth or thirteenth pass.
                (1200, 1u64 << (width - 11), grid / 4, 29_184)
            } else {
                (1200, 1u64 << (width - 11), grid / 4, 26_624)
            };
            let center =
                (block + phase) * cell + ((u128::from(cell) * part + divisor / 2) / divisor) as u64;
            let targets = [
                pivot - radius,
                pivot + radius,
                center - cell / 4096,
                center + cell / 4096,
            ];
            let max = u64::MAX >> (64 - width);
            for ys in [targets, targets.map(|y| max - y)] {
                let points = std::array::from_fn(|i| [0x1734_0011 + i as u64 * 0x2000_0000, ys[i]]);
                check_four_one_bit_guards(width, points, limit);
            }
        }
    }
}

#[test]
fn one_bit_staggers_end_cells_after_the_last_flat_pass() {
    // Neither pair crosses a binary grid line. The first straddles
    // the flat cut near 1/3. The second needs a later cut.
    for width in [32, 64] {
        let step = 1u64 << (width - 11);
        let a = 201 * step + 10 * step / 32;
        for (cell, part, limit) in [(1207, 104, 20_480), (1200, 42, 24_576), (1207, 35, 24_576)] {
            let b = cell * step + part * step / 128;
            let d = step / 256;
            let targets = [a - d, a + d, b - d, b + d];
            let max = u64::MAX >> (64 - width);
            for ys in [targets, targets.map(|y| max - y)] {
                let points = std::array::from_fn(|i| [0x1734_0011 + i as u64 * 0x2000_0000, ys[i]]);
                check_four_one_bit_guards(width, points, limit);
            }
        }
    }
}

#[test]
fn one_bit_finds_a_pair_near_an_edge_and_another_at_the_midpoint() {
    // Neither pair changes a bit at a binary grid line. The first is
    // near an edge of a fine cell, the second is midway through another.
    let step = 1u64 << (64 - 11);
    let a = 327 * step + 3 * (step / 32);
    let b = 882 * step + step / 2;
    let ys = [
        a - step / 512,
        a + step / 512,
        b - step / 512,
        b + step / 512,
    ];
    for values in [ys, ys.map(|y| u64::MAX - y)] {
        let points = std::array::from_fn(|i| [0x1734_0011 + i as u64 * 0x2000_0000, values[i]]);
        check_four_one_bit_guards(64, points, 23_000);
    }
}

#[test]
fn one_bit_tries_rounded_thirds_after_a_flat_sweep() {
    // Only the cut near two thirds lands inside the second pair.
    let points = [
        [0x1234_5678, 0x4240_0011],
        [0x3344_5566, 0x43c0_2203],
        [0xa739_2997, 0x5315_4000],
        [0x8427_1911, 0x5315_f000],
    ];
    check_four_one_bit_guards(32, points, 34_816);
    // Both sides of the cell, between the exact third and its
    // nearest 64th. Neither exact thirds nor the adjacent eighths work.
    for [a, b] in [[0x530a_1000, 0x530a_9000], [0x5315_7000, 0x5315_f000]] {
        let mut shifted = points;
        shifted[2][1] = a;
        shifted[3][1] = b;
        check_four_one_bit_guards(32, shifted, 34_816);
    }
}

#[test]
fn one_bit_keeps_sevenths_for_deeper_retries() {
    // The first pair appears at depth ten. The second fits between
    // the quarter and the third, straddling the two-sevenths cut.
    let points = [
        [0x1234_5678, 0x410a_ba21],
        [0x3344_5566, 0x416a_f441],
        [0xa739_2997, 0x5308_e000],
        [0x8427_1911, 0x5309_f000],
    ];
    check_four_one_bit_guards(32, points, 34_816);
}

#[test]
fn one_bit_checks_the_inner_quarters_with_two_visible_changes() {
    // The close pair lies in the third quarter of a root cell.
    let points = [
        [0x1234_5678, 0x1304_0311],
        [0x3344_5566, 0x854a_a211],
        [0xa739_2997, 0x334a_0000],
        [0x8427_1911, 0x3351_0000],
    ];
    check_four_one_bit_guards(32, points, 3_072);
    // Retain the boundaries of the eighths as well. Both guards
    // straddle the first one and are missed by quarter points alone.
    let mut across = points;
    across[2][1] = 0x323c_0000;
    across[3][1] = 0x3244_0000;
    check_four_one_bit_guards(32, across, 2_048);
}

#[test]
fn one_bit_separates_inner_guards_in_the_same_binary_cell() {
    check_inner_guards([0x5331_0001, 0x5336_0123, 0xb136_8821]);
}

#[test]
fn one_bit_brackets_the_midpoint_behind_a_shared_guard() {
    check_inner_guards([0x5300_0123, 0x5316_0123, 0xb136_8821]);
    check_inner_guards([0x50ec_0123, 0x50ff_0123, 0xb136_8821]);
}

#[test]
fn one_bit_splits_the_outer_tenths_behind_a_shared_guard() {
    // Two inner thresholds sit between the 80% and 90% cuts. Mirror
    // the interval to check the other edge and the opposite cell parity.
    let ys = [
        0x23ae_3123_4567_89ab,
        0x23b8_abcd_ef01_2345,
        0xb136_8821_89ab_3210,
    ];
    check_inner_budget(64, ys, 896);
    check_inner_budget(64, ys.map(|y| u64::MAX - y), 896);
}

#[test]
fn one_bit_keeps_the_fifth_next_to_the_staggered_cut() {
    // These two changes straddle the one-fifth cut but lie entirely
    // between the new staggered cut and the three-tenths cut.
    let ys = [0x405a_1234, 0x407a_3456, 0xa926_1951];
    check_inner_guards(ys);
    check_inner_guards(ys.map(|y| u32::MAX as u64 - y));
}

#[test]
fn one_bit_checks_just_inside_the_fifths_behind_a_shared_guard() {
    // A narrow pair between one fifth and one quarter. Reflection
    // also swaps the parity of the containing root cell.
    let ys = [0x226e_1000, 0x2271_2000, 0xaa54_1267];
    check_inner_guards(ys);
    check_inner_guards(ys.map(|y| u32::MAX as u64 - y));
}

#[test]
fn one_bit_staggers_quarters_and_fifths_behind_a_shared_guard() {
    let step = 1u64 << (64 - 7);
    for offset in [step / 4, step * 29 / 48] {
        let cut = 42 * step + offset;
        let ys = [cut - step / 1024, cut + step / 1024, 91 * step + 71];
        check_inner_budget(64, ys, 1_024);
        check_inner_budget(64, ys.map(|y| u64::MAX - y), 1_024);
    }
}

#[test]
fn one_bit_brackets_the_quarter_without_losing_the_nearby_tenth() {
    // In the reflected cell the two pairs straddle 9/32 and 3/10.
    // Neither pair straddles the other's cut.
    for width in [32, 64] {
        let step = 1u64 << (width - 7);
        let max = u64::MAX >> (64 - width);
        for (offset, limit) in [(step * 23 / 32, 1_280), (step * 7 / 10, 1_984)] {
            let cut = 32 * step + offset;
            let ys = [cut - step / 512, cut + step / 512, 91 * step + 71];
            check_inner_budget(width, ys, limit);
            check_inner_budget(width, ys.map(|y| max - y), limit);
        }
    }
}

#[test]
fn one_bit_splits_narrow_pairs_across_a_shared_block() {
    for width in [32, 64] {
        let step = 1u64 << (width - 7);
        let max = u64::MAX >> (64 - width);
        // One cut from each changed part of a block. At 64 bits the
        // numerator for 205/256 needs more than a word before division.
        for (cell, p, q) in [
            (48, 7u128, 12),
            (48, 7, 8),
            (48, 2, 3),
            (54, 1, 16),
            (54, 31, 64),
            (50, 9, 16),
            (50, 15, 16),
            (58, 25, 64),
            (50, 3, 4),
            (54, 5, 6),
            (54, 63, 64),
            (48, 1, 2),
            (54, 1, 3),
            (55, 53, 64),
            (55, 47, 60),
            (55, 13, 18),
            (52, 6, 25),
            (52, 11, 24),
            (52, 205, 256),
        ] {
            let cut = cell * step + (u128::from(step) * p / q) as u64;
            let ys = [cut - step / 1024, cut + step / 1024, 91 * step + 5];
            check_inner_budget(width, ys, 1_792);
            check_inner_budget(width, ys.map(|y| max - y), 1_792);
        }
    }
}

#[test]
fn one_bit_splits_narrow_pairs_next_to_an_inner_grid_line() {
    let step = 1u64 << (64 - 7);
    // Probing the grid line must keep the three-tenths cut in the
    // same cell. Both pairs are narrower than the old interior gaps.
    for offset in [step / 128, step * 3 / 10] {
        let cut = 20 * step + offset;
        let ys = [cut - step / 512, cut + step / 512, 93 * step + 71];
        check_inner_budget(64, ys, 1_984);
        check_inner_budget(64, ys.map(|y| u64::MAX - y), 1_984);
    }
}

#[test]
fn one_bit_stops_on_well_separated_inner_changes() {
    check_inner_budget(32, [0x1256_7711, 0x5a22_12cd, 0xb136_8821], 192);
}

#[test]
fn one_bit_resumes_outer_search_before_refining_a_single_inner_change() {
    let step = 1u64 << (32 - 7);
    // The two close guards straddle a 1/128 cut but share a 1/32
    // interval. Only the distant singleton is visible initially.
    let xs = [70 * step + 13, 101 * step - 7, 101 * step + 11];
    let ys = [11 * step + 5, 50 * step + 11, 91 * step + 5];
    for axis in 0..2 {
        for cached in [None, Some(69 * step), Some(70 * step + step / 2)] {
            let mut seen = std::collections::HashSet::new();
            let mut found = 0;
            bit::probe(&[32; 2], QUERY_LIMIT, false, |row| {
                assert!(seen.insert([row[0], row[1]]));
                let (a, b) = (row[axis], row[1 - axis]);
                let mut parity = false;
                let mut wrong = false;
                for (x, y) in xs.into_iter().zip(ys) {
                    parity ^= (a < x) ^ (a == x && b < y);
                    wrong |= (a, b) == (x, y);
                }
                found += usize::from(wrong);
                // A cached quarter or bisection point may lack a bit.
                let bit = (Some(a) != cached).then_some(parity);
                Ok(Some((feedback::Trace::from_bit(bit), wrong)))
            })
            .unwrap();
            assert_eq!(found, 3);
            assert!(seen.len() <= 512, "{}", seen.len());
        }
    }
}

#[test]
fn one_bit_limits_the_cost_of_a_single_nested_change() {
    // No second pair to uncover. The entire inner grid must fit.
    let (x, y) = (0x6419_8221, 0x3476_fabe);
    let mut seen = std::collections::HashSet::new();
    bit::probe(&[32; 2], QUERY_LIMIT, false, |r| {
        assert!(seen.insert([r[0], r[1]]));
        let parity = (r[0] < x) ^ (r[0] == x && r[1] < y);
        Ok(Some((feedback::Trace::from_bit(Some(parity)), r == [x, y])))
    })
    .unwrap();
    assert!(seen.contains(&[x, y]) && seen.contains(&[x, y - 1]));
    assert!(seen.len() <= 1_792, "{}", seen.len());
}

fn check_inner_guards(ys: [u64; 3]) {
    check_inner_budget(32, ys, 1_984);
}

fn check_inner_budget(width: u32, ys: [u64; 3], bit_limit: usize) {
    let x = 0x6419_8221u64 << (width - 32);
    let rows = [vec![31, 48], vec![77, 98], vec![233, 91]];
    let mut seen: std::collections::HashSet<_> = rows.iter().cloned().collect();
    let mut stats = Stats::default();
    let model = learn_with_bit(
        &rows,
        &[width; 2],
        &[0; 3],
        8,
        |r, request| {
            assert!(seen.insert(r.to_vec()));
            let mut bit = r[0] < x;
            let mut label = 0;
            if r[0] == x {
                for (i, &y) in ys.iter().enumerate() {
                    bit ^= r[1] < y;
                    if r[1] == y {
                        label = i as u64 + 1;
                        break;
                    }
                }
            }
            Ok((label, request.then_some(bit)))
        },
        Ranking::Size,
        WORK_LIMIT,
        &[],
        QUERY_LIMIT,
        &mut stats,
    )
    .unwrap();
    let c = stats.coverage;
    assert_eq!((c.feedback_found, c.corrections), (3, 3));
    assert_eq!(c.feedback_bits, c.feedback_queries);
    assert!(c.feedback_bits <= bit_limit, "{}", c.feedback_bits);
    assert_eq!(seen.len(), rows.len() + stats.queries);
    assert_eq!((c.probe_values, c.guidance_values), (0, 0));
    for (i, y) in ys.into_iter().enumerate() {
        assert_eq!(model.predict(&[x, y]), Some(i as u64 + 1));
        assert_eq!(model.predict(&[x, y - 1]), Some(0));
        assert_eq!(model.predict(&[x + 1, y]), Some(0));
    }
}

#[test]
fn one_bit_flat_sweep_hands_a_new_disagreement_to_interval_search() {
    let (lo, hi) = (0x4d32_1421, 0x4d72_1420);
    let mut stats = Stats::default();
    let model = learn_with_bit(
        &[vec![31, 48], vec![77, 98], vec![233, 91]],
        &[32; 2],
        &[0; 3],
        8,
        |r, request| {
            Ok((
                u64::from((lo..=hi).contains(&r[0])),
                request.then_some(false),
            ))
        },
        Ranking::Size,
        WORK_LIMIT,
        &[],
        QUERY_LIMIT,
        &mut stats,
    )
    .unwrap();
    let c = stats.coverage;
    assert_eq!((c.feedback_found, c.range_guards, c.corrections), (1, 1, 0));
    assert!(c.feedback_bits <= 2 * (128 + 1023));
    for x in [lo - 1, lo, hi, hi + 1] {
        assert_eq!(
            model.predict(&[x, 1234]),
            Some(u64::from((lo..=hi).contains(&x)))
        );
    }
}

// Each x comparison is hidden until the corresponding y matches.
fn check_four_one_bit_guards(width: u32, points: [[u64; 2]; 4], bit_limit: usize) {
    let rows = [vec![31, 48], vec![77, 98], vec![233, 91]];
    let mut seen: std::collections::HashSet<_> = rows.iter().cloned().collect();
    let mut bits = 0;
    let mut stats = Stats::default();
    let model = learn_with_bit(
        &rows,
        &[width; 2],
        &[0; 3],
        8,
        |r, request| {
            assert!(seen.insert(r.to_vec()));
            let mut parity = false;
            let mut label = 0;
            for (i, &[x, y]) in points.iter().enumerate() {
                parity ^= r[1] < y;
                if r[1] == y {
                    parity ^= x < r[0];
                    if x == r[0] {
                        label = i as u64 + 1;
                        break;
                    }
                }
            }
            bits += usize::from(request);
            Ok((label, request.then_some(parity)))
        },
        Ranking::Size,
        WORK_LIMIT,
        &[],
        QUERY_LIMIT,
        &mut stats,
    )
    .unwrap();
    let c = stats.coverage;
    assert_eq!((c.feedback_found, c.found, c.corrections), (4, 4, 4));
    assert_eq!((c.probe_values, c.guidance_values, c.refits), (0, 0, 0));
    assert_eq!((c.feedback_bits, c.feedback_queries), (bits, bits));
    assert!(
        bits <= bit_limit && stats.queries <= QUERY_LIMIT,
        "{bits} bit requests at width {width} for {points:?}"
    );
    assert_eq!(seen.len(), rows.len() + stats.queries);
    for (i, &[x, y]) in points.iter().enumerate() {
        assert_eq!(model.predict(&[x, y]), Some(i as u64 + 1));
        for a in x - 1..=x + 1 {
            for b in y - 1..=y + 1 {
                assert!(seen.contains(&[a, b][..]));
                if [a, b] != [x, y] {
                    assert_eq!(model.predict(&[a, b]), Some(0));
                }
            }
        }
    }
}

#[test]
fn one_bit_flat_retry_reuses_the_grid_and_respects_remaining_attempts() {
    // Each optional flat pass requires a full level beyond the reserve.
    for limit in [
        511,
        656,
        1800,
        4096,
        5119,
        5120,
        6144,
        10_239,
        10_240,
        14_335,
        14_336,
        QUERY_LIMIT,
    ] {
        let mut seen = std::collections::HashSet::new();
        bit::probe(&[32, 64], limit, false, |row| {
            assert!(seen.insert(row.to_vec()));
            Ok(Some((feedback::Trace::from_bit(Some(false)), false)))
        })
        .unwrap();
        let levels = (limit.saturating_sub(4096) / 1024).min(2);
        let last = (limit.saturating_sub(6144) / 4096).min(2);
        assert_eq!(
            seen.len(),
            limit.min(2 * (128 + 1023)) + levels * 1024 + last * 4096
        );
    }
}

#[test]
fn one_bit_fills_the_word_edges_on_flat_and_boundary_changes() {
    // The sparse edge samples agree across both adjacent changes.
    // A flat sweep or a separate change at the far end triggers a
    // dense check, even if another change lies in the interior.
    for other in [None, Some([0x3812_3456, u32::MAX as u64 - 37])] {
        let mut seen = std::collections::HashSet::new();
        bit::probe(&[32], QUERY_LIMIT, false, |row| {
            assert!(seen.insert(row[0]));
            let mut bit = row[0] == 5;
            if let Some([lo, hi]) = other {
                bit ^= (lo..hi).contains(&row[0]);
            }
            Ok(Some((feedback::Trace::from_bit(Some(bit)), false)))
        })
        .unwrap();
        assert!((4..=6).all(|x| seen.contains(&x)));
    }
}

#[test]
fn one_bit_follows_nested_guards_near_either_word_edge() {
    // Three outer changes share one sparse edge interval. After
    // resolving it, check the opposite end of the inner field too.
    for flip_x in [false, true] {
        for flip_y in [false, true] {
            let points = [[6, 11], [10, 22], [14, 62]].map(|[x, y]| {
                [
                    if flip_x { u64::MAX - x } else { x },
                    if flip_y { u64::MAX - y } else { y },
                ]
            });
            check_boundary_pair(points, 200, 3);
        }
    }
}

#[test]
fn one_bit_resolves_three_edge_changes_before_interior_refinement() {
    let mut seen = std::collections::HashSet::new();
    bit::probe(&[32], QUERY_LIMIT, false, |r| {
        let x = r[0];
        assert!(seen.insert(x));
        let bit = (x < 6) ^ (x < 9) ^ (x < 12);
        Ok(Some((feedback::Trace::from_bit(Some(bit)), false)))
    })
    .unwrap();
    assert!((0..64).all(|x| seen.contains(&x)));
    assert!(seen.len() <= 160);
}

#[test]
fn one_bit_bisects_three_visible_changes_without_filling_both_edges() {
    for xs in [[6, 19, 35], [6, 0x2410_0000, 0x2910_0000]] {
        let mut seen = std::collections::HashSet::new();
        bit::probe(&[32], QUERY_LIMIT, false, |r| {
            assert!(seen.insert(r[0]));
            let bit = xs.iter().fold(false, |b, &x| b ^ (r[0] < x));
            Ok(Some((feedback::Trace::from_bit(Some(bit)), false)))
        })
        .unwrap();
        for x in xs {
            assert!(seen.contains(&x) && seen.contains(&(x - 1)));
        }
        assert!(seen.len() < 112);
    }
}

#[test]
fn one_bit_skips_flat_edge_fill_when_another_field_changes() {
    for axis in 0..2 {
        let mut seen = std::collections::HashSet::new();
        let x = 0x6419_8221;
        bit::probe(&[32; 2], QUERY_LIMIT, false, |row| {
            assert!(seen.insert(row.to_vec()));
            Ok(Some((
                feedback::Trace::from_bit(Some(row[axis] < x)),
                false,
            )))
        })
        .unwrap();
        assert!(seen.len() <= 210);
        assert!(seen.iter().any(|row| row[axis] == x));
        assert!(seen.iter().any(|row| row[axis] == x - 1));
    }
}

#[test]
fn one_bit_checks_flat_midpoints_before_filling_edges() {
    // Both changes fit between adjacent sixteenths. The first field
    // should still have sparse edges when the second field separates.
    for axis in 0..2 {
        let mut seen = std::collections::HashSet::new();
        let (lo, hi) = (0x2412_3456, 0x2912_3456);
        bit::probe(&[32; 2], QUERY_LIMIT, false, |row| {
            assert!(seen.insert(row.to_vec()));
            let bit = (lo..hi).contains(&row[axis]);
            Ok(Some((feedback::Trace::from_bit(Some(bit)), false)))
        })
        .unwrap();
        for x in [lo - 1, lo, hi - 1, hi] {
            assert!(seen.iter().any(|row| row[axis] == x));
        }
        assert!(!seen.iter().any(|row| row[1 - axis] == 2));
        assert!(seen.len() <= 2_480);
    }
}

#[test]
fn one_bit_bisects_four_inner_guards_from_their_endpoints() {
    for width in [16, 32, 64] {
        let max = u64::MAX >> (64 - width);
        let step = 1u64 << (width - 3);
        let xs = [1, 3, 5, 7].map(|i| i * step + 17);
        let ys = [4, 2, 6, 1].map(|i| i * step + 3);
        for cached in [false, true] {
            let mut seen = std::collections::HashSet::new();
            let mut inner = 0;
            bit::probe(&[width; 2], QUERY_LIMIT, false, |row| {
                let (x, y) = (row[0], row[1]);
                assert!(seen.insert((x, y)));
                let mut bit = false;
                let mut hit = false;
                for (&a, &b) in xs.iter().zip(&ys) {
                    bit ^= x < a;
                    if x == a {
                        bit ^= y < b;
                        hit = y == b;
                    }
                }
                // All root sweeps hold one field at the same background.
                let nested = x != max / 7 && y != max / 7;
                inner += usize::from(nested);
                let missing = cached && nested && (y == 0 || y == max);
                Ok(Some((
                    feedback::Trace::from_bit((!missing).then_some(bit)),
                    hit,
                )))
            })
            .unwrap();
            for (&a, &b) in xs.iter().zip(&ys) {
                assert!(seen.contains(&(a, b)) && seen.contains(&(a, b - 1)));
            }
            // Each real guard and its neighbor need two endpoints.
            // Missing bits cost at most one more attempt per endpoint.
            let overhead = if cached { 8 } else { 4 };
            assert!(inner <= 4 * (width as usize + overhead), "{inner}");
        }
    }
}

#[test]
fn one_bit_skips_redundant_quarters_between_close_landmarks() {
    for width in [16, 32, 64] {
        let step = 1u64 << (width - 7);
        let unit = step / 512;
        let mut seen = std::collections::HashSet::new();
        bit::probe(&[width], QUERY_LIMIT, false, |row| {
            assert!(seen.insert(row[0]));
            let bit = (7 * step + 3..55 * step + 5).contains(&row[0]);
            Ok(Some((feedback::Trace::from_bit(Some(bit)), false)))
        })
        .unwrap();
        // The neighbors bracketing the omitted quarter remain in
        // both halves of the block, even without the extra cuts.
        for block in (0..128).step_by(16) {
            for (lane, lo) in [(2, 348), (4, 352)] {
                let start = (block + lane) * step;
                let end = (block + 16 - lane) * step;
                for part in [lo, 384, 410] {
                    let expected = part != 384;
                    assert_eq!(seen.contains(&(start + part * unit)), expected);
                    assert_eq!(seen.contains(&(end - part * unit)), expected);
                }
            }
        }
        assert!(seen.len() <= 1_768);
    }
}

#[test]
fn one_bit_checks_both_short_edge_offsets_in_reflected_blocks() {
    for width in [16, 32, 64] {
        let step = 1u64 << (width - 7);
        // After two obvious changes, only the cut near the edge
        // can reveal the pair. Test both halves of each block.
        for (cell, part) in [
            (3, 13),
            (12, 3),
            (19, 14),
            (28, 2),
            (35, 14),
            (108, 2),
            (51, 13),
            (60, 3),
        ] {
            let center = cell * step + part * (step / 16);
            let radius = (step / 4096).max(1);
            let xs = [
                7 * step + 3,
                71 * step + 7,
                center - radius,
                center + radius,
            ];
            let mut seen = std::collections::HashSet::new();
            bit::probe(&[width], QUERY_LIMIT, false, |row| {
                assert!(seen.insert(row[0]));
                let bit = xs.iter().fold(false, |v, &x| v ^ (row[0] < x));
                Ok(Some((feedback::Trace::from_bit(Some(bit)), false)))
            })
            .unwrap();
            for x in xs {
                assert!(
                    seen.contains(&x) && seen.contains(&(x - 1)),
                    "{width} {cell} {x}"
                );
            }
            assert!(seen.len() <= 1_768);
        }
    }
}

#[test]
fn one_bit_alternates_quarter_splits_across_short_groups() {
    for width in [16, 32, 64] {
        let step = 1u64 << (width - 7);
        let mut seen = std::collections::HashSet::new();
        bit::probe(&[width], QUERY_LIMIT, false, |row| {
            assert!(seen.insert(row[0]));
            let bit = (7 * step + 3..55 * step + 5).contains(&row[0]);
            Ok(Some((feedback::Trace::from_bit(Some(bit)), false)))
        })
        .unwrap();
        // The gap spans 77 units. On a 16-bit word, take the
        // rounded-down quarter from the chosen end.
        let unit = step / 512;
        let from_low = 128 * unit + 77 * unit / 4;
        let from_high = 205 * unit - 77 * unit / 4;
        for block in (0..128).step_by(64) {
            for (lane, offset) in [
                (4, from_low),
                (20, from_low),
                (36, from_high),
                (52, from_high),
            ] {
                let x = lane * step + offset;
                assert!(seen.contains(&(block * step + x)));
                assert!(seen.contains(&((block + 64) * step - x)));
            }
        }
    }
}

#[test]
fn one_bit_subdivides_the_observed_gap_with_label_only_rows() {
    for width in [16, 32, 64] {
        let step = 1u64 << (width - 7);
        let unit = step / 512;
        // A cached endpoint moves the midpoint from 443 to 449.
        // In the next cell, losing 307 moves the lower endpoint of
        // the one-third split back to 284. Round after scaling.
        for (cell, missing, split) in [
            // In the outer blocks, split the same gap at a quarter.
            // An absent upper endpoint still changes the split.
            (114, 0, 410 * unit + 66 * unit / 4),
            (114, 476, 410 * unit + 78 * unit / 4),
            (13, 0, 102 * unit - 66 * unit / 4),
            (13, 36, 102 * unit - 78 * unit / 4),
            (82, 0, 443 * unit),
            (82, 476, 449 * unit),
            (82, 443, 443 * unit),
            (83, 0, 307 * unit + 77 * unit / 3),
            (83, 307, 284 * unit + 100 * unit / 3),
        ] {
            let start = cell * step;
            let center = start + split;
            let radius = 4 * unit;
            let xs = [
                12 * step + 3,
                31 * step + 7,
                center - radius,
                center + radius,
            ];
            let mut seen = std::collections::HashSet::new();
            bit::probe(&[width], QUERY_LIMIT, false, |row| {
                let x = row[0];
                let cached = missing != 0 && x == start + missing * unit;
                assert!(seen.insert(x) || cached);
                let parity = xs.iter().fold(false, |b, &y| b ^ (x < y));
                Ok(Some((
                    feedback::Trace::from_bit((!cached).then_some(parity)),
                    false,
                )))
            })
            .unwrap();
            if missing != 0 {
                assert!(seen.contains(&(start + missing * unit)));
            }
            assert!(seen.contains(&center));
            if missing == 443 {
                assert!(seen.contains(&(center - 1)));
            }
            for x in xs {
                assert!(
                    seen.contains(&x) && seen.contains(&(x - 1)),
                    "{width} {missing} {x}"
                );
            }
        }
    }
}

#[test]
fn one_bit_refines_thirds_on_retry_and_behind_a_shared_guard() {
    for width in [32, 64] {
        let step = 1u64 << (width - 11);
        let root = 16 * step;
        let pivot = (1u64 << (width - 2)) + root / 2;
        let max = u64::MAX >> (64 - width);
        for (a, b, center) in [
            (
                pivot - root / 8,
                pivot + root / 8,
                1202 * step + step * 37 / 128,
            ),
            (
                201 * step + step / 4,
                201 * step + step * 3 / 8,
                1201 * step + step * 25 / 32,
            ),
        ] {
            let targets = [a, b, center - step / 4096, center + step / 4096];
            for ys in [targets, targets.map(|y| max - y)] {
                let points = std::array::from_fn(|i| [0x1734_0011 + i as u64 * 0x2000_0000, ys[i]]);
                check_four_one_bit_guards(width, points, 34_816);
            }
        }
        let cut = 52 * root + root * 27 / 80;
        let ys = [cut - root / 1024, cut + root / 1024, 91 * root + 5];
        check_inner_budget(width, ys, 1_984);
        check_inner_budget(width, ys.map(|y| max - y), 1_984);
    }
}

#[test]
fn one_bit_limits_the_fine_grid_when_both_changes_are_visible() {
    check_pair_budget(32, [0x2812_3456, 0x93ab_cdef], 1_656);
    check_pair_budget(16, [0x2812, 0x93ab], 1_624);
}

#[test]
fn one_bit_cancelled_pair_keeps_the_bisection_reserve() {
    check_pair_budget(32, [0x2812_3456, 0x29ab_cdef], 34_816);
}

#[test]
fn one_bit_fine_grid_uses_distinct_cuts_on_short_words() {
    check_pair_budget(16, [0x2812, 0x29ab], 34_816);
    // After two flat grids, rounding the 31/64 cut to half a
    // 32-value cell would repeat the midpoint.
    check_pair_budget(16, [0x2812, 0x2895], 34_816);
    // Reach the final flat retry. Reusing its cuts during the fine
    // sweep would repeat an input even with rounding to 16 bits.
    let mut seen = std::collections::HashSet::new();
    bit::probe(&[16], QUERY_LIMIT, false, |row| {
        assert!(seen.insert(row[0]));
        let bit = (0x2807..0x280b).contains(&row[0]);
        Ok(Some((feedback::Trace::from_bit(Some(bit)), false)))
    })
    .unwrap();
    assert!(seen.contains(&0x2807) && seen.contains(&0x280b));
    assert!(seen.len() <= 34_816);
}

fn check_pair_budget(width: u32, points: [u64; 2], max_attempts: usize) {
    let mut counts = Vec::new();
    for limit in [4096, 4099, 12_000, QUERY_LIMIT] {
        let mut seen = std::collections::HashSet::new();
        bit::probe(&[width], limit, false, |row| {
            assert!(seen.insert(row[0]));
            let bit = (row[0] < points[0]) ^ (row[0] < points[1]);
            Ok(Some((feedback::Trace::from_bit(Some(bit)), false)))
        })
        .unwrap();
        // There is no hidden pair. Even an incomplete fine pass must
        // leave enough attempts to locate both visible changes.
        for x in points {
            assert!(seen.contains(&x) && seen.contains(&(x - 1)));
        }
        assert!(seen.len() <= limit.min(max_attempts));
        counts.push(seen.len());
    }
    assert_eq!(counts[1], counts[0] + 3);
    if max_attempts > 4096 {
        assert!(counts[3] > 4096);
    } else {
        // 352 optional landmarks and up to 160 gap splits.
        // Word edges and visible changes can save some attempts.
        assert!((504..=512).contains(&(counts[3] - counts[0])));
    }
    assert_eq!(counts[2] == counts[3], max_attempts <= 12_000);
}

#[test]
fn one_bit_confirms_an_early_shift_before_requesting_bits() {
    let rows: Vec<_> = (0..8)
        .map(|i| vec![0x1432_0000 + 4097 * i, 0xb1ab_0000 + 17 * i])
        .collect();
    let mut stats = Stats::default();
    let model = learn_with_bit(
        &rows,
        &[32; 2],
        &[0; 8],
        32,
        |r, request| {
            let shifted = r[0] >> 2;
            let label = if r[1] == shifted { r[1] } else { 0 };
            Ok((label, request.then_some(r[1] < shifted)))
        },
        Ranking::Size,
        WORK_LIMIT,
        &[],
        QUERY_LIMIT,
        &mut stats,
    )
    .unwrap();
    assert_eq!(stats.coverage.feedback_bits, 0);
    assert_eq!(stats.coverage.shift_guards, 1);
    assert_eq!(model.predict(&[72, 18]), Some(18));
    assert_eq!(model.predict(&[72, 19]), Some(0));
}

#[test]
fn one_bit_finishes_training_neighbors_while_point_slots_remain() {
    let rows: Vec<_> = (0..64)
        .map(|i| vec![0x1432_0000 + 4097 * i, 0xb1ab_0000 + 17 * i])
        .collect();
    let neighbor = [rows[63][0] + 1, rows[63][1]];
    let related = [rows[7][0], rows[7][0] >> 4];
    let points = [
        [0x2812_3456, 0x53ab_cdef],
        [0x9786_4321, 0xc864_3210],
        [0x5a65_4123, 0x9412_3456],
        [0xce43_5712, 0x1264_5432],
    ];
    for (n, late) in (1..=4).flat_map(|n| [(n, neighbor), (n, related), (n, [1 << 25, 0])]) {
        // Late contexts and powers can have label-only exceptions even
        // after one, two or three parity discoveries.
        let visible = &points[..n];
        let hidden = (n < 4).then_some(late);
        let mut seen: std::collections::HashSet<_> = rows.iter().cloned().collect();
        let mut stats = Stats::default();
        let model = learn_with_bit(
            &rows,
            &[32; 2],
            &[0; 64],
            8,
            |r, request| {
                assert!(seen.insert(r.to_vec()));
                let bit = visible
                    .iter()
                    .fold(false, |v, &[x, y]| v ^ (r[0] < x) ^ (r[0] == x && r[1] < y));
                let hit = visible.iter().chain(&hidden).any(|p| r == p);
                Ok((u64::from(hit), request.then_some(bit)))
            },
            Ranking::Size,
            WORK_LIMIT,
            &[],
            QUERY_LIMIT,
            &mut stats,
        )
        .unwrap();
        let c = stats.coverage;
        let count = n + usize::from(hidden.is_some());
        assert_eq!((c.found, c.corrections), (count, count));
        assert_eq!(c.feedback_found, n);
        assert_eq!(seen.len(), stats.queries + rows.len());
        assert_eq!(c.feedback_bits, c.feedback_queries);
        assert_eq!((c.probe_values, c.guidance_values), (0, 0));
        if hidden.is_none() {
            assert!(stats.queries - c.feedback_bits < 200);
        }
        for point in visible.iter().chain(&hidden) {
            assert_eq!(model.predict(point), Some(1));
            assert_eq!(model.predict(&[point[0] - 1, point[1]]), Some(0));
        }
    }
}

#[test]
fn one_bit_requires_the_requested_signal_and_no_others() {
    let rows = [vec![23, 47], vec![69, 34], vec![512, 401]];
    let mut stats = Stats::default();
    let err = learn_checked(
        &rows,
        &[64; 2],
        &[0; 3],
        8,
        |_| unreachable!(),
        Ranking::Size,
        WORK_LIMIT,
        Counterexamples::Bit,
        &mut stats,
    )
    .unwrap_err();
    assert!(err.contains("comparison teacher"));
    for signal in [None, Some(false)] {
        let err = learn_with_bit(
            &rows,
            &[64; 2],
            &[0; 3],
            8,
            |_, _| Ok((0, signal)),
            Ranking::Size,
            WORK_LIMIT,
            &[],
            QUERY_LIMIT,
            &mut stats,
        )
        .unwrap_err();
        assert!(err.contains("exactly one feedback bit"), "{err}");
    }
}

#[test]
fn changing_bits_cannot_override_labels_or_exhaust_the_query_budget() {
    let mut stats = Stats::default();
    let fit = learn_with_bit(
        &[vec![5, 13], vec![72, 54]],
        &[32, 32],
        &[0, 0],
        8,
        |r, request| Ok((0, request.then_some((r[0] ^ r[1]) & 1 == 0))),
        Ranking::Size,
        WORK_LIMIT,
        &[],
        QUERY_LIMIT,
        &mut stats,
    )
    .unwrap();
    let c = stats.coverage;
    assert_eq!((c.found, c.corrections, c.refits), (0, 0, 0));
    assert_eq!(fit.predict(&[u32::MAX.into(), 42]), Some(0));
    assert!((1..=4096).contains(&c.feedback_bits) && stats.queries <= QUERY_LIMIT);
}

#[test]
fn comparison_feedback_reaches_nested_guards_with_reversed_operands_and_no_repeats() {
    // None of the three fields affects any training answer. Start with
    // a cached origin (no trace) and a comparison unrelated to the guard.
    let rows = [vec![0, 0, 0], vec![98, 201, 42], vec![76, 1, 33]];
    let target = [0xa14c_9377, 0xded1_0003_1938_4832, 0x9dd7];
    let mut seen: std::collections::HashSet<_> = rows.iter().cloned().collect();
    let mut stats = Stats::default();
    let model = learn_with_feedback(
        &rows,
        &[32, 64, 16],
        &[0; 3],
        8,
        |r| {
            assert!(seen.insert(r.to_vec()));
            let mut trace = vec![std::cmp::Ordering::Greater, target[1].cmp(&r[1])];
            if r[1] == target[1] {
                trace.push(r[2].cmp(&target[2]));
                if r[2] == target[2] {
                    trace.push(target[0].cmp(&r[0]));
                }
            }
            Ok((if r == target { 23 } else { 0 }, trace))
        },
        Ranking::Size,
        WORK_LIMIT,
        &[],
        QUERY_LIMIT,
        &mut stats,
    )
    .unwrap();
    let c = stats.coverage;
    assert_eq!((c.feedback_found, c.found, c.corrections), (1, 1, 1));
    assert_eq!((c.probe_values, c.guidance_values, c.refits), (0, 0, 0));
    assert!((1..=4096).contains(&c.feedback_queries));
    assert_eq!(stats.queries + rows.len(), seen.len());
    assert_eq!(c.checked, seen.len());
    assert!(!c.exhaustive && stats.queries <= QUERY_LIMIT);
    for row in &seen {
        assert_eq!(
            model.predict(row),
            Some(if row == &target { 23 } else { 0 })
        );
    }
    assert!(seen.contains(&target[..]));
    assert!(seen.contains(&[target[0] + 1, target[1] - 1, target[2] + 1][..]));
}

#[test]
fn feedback_is_advisory_and_a_label_only_teacher_cannot_reveal_an_unqueried_exception() {
    let rows = [vec![11, 27], vec![158, 1]];
    let target = [0x4c83_4d98_42c5_0071, 0x8da4_42ad_91f2_7051];
    // Compare entire query transcripts against an ordinary constant teacher.
    let mut plain = Vec::new();
    let mut stats = Stats::default();
    let base = learn_opaque(
        &rows,
        &[64; 2],
        &[0; 2],
        8,
        |r| {
            plain.push([r[0], r[1]]);
            Ok(0)
        },
        Ranking::Size,
        WORK_LIMIT,
        &[],
        &[],
        QUERY_LIMIT,
        &mut stats,
    )
    .unwrap();
    for empty in [true, false] {
        let mut calls = 0;
        let model = learn_with_feedback(
            &rows,
            &[64; 2],
            &[0; 2],
            8,
            |r| {
                let trace = if empty {
                    assert_eq!(r, plain[calls]);
                    vec![]
                } else {
                    // Even an exact crossing cannot supply a positive label.
                    let mut orders = vec![r[0].cmp(&target[0]); 32];
                    orders.push(r[1].cmp(&target[1]));
                    orders
                };
                calls += 1;
                Ok((u64::from(r == target), trace))
            },
            Ranking::Size,
            WORK_LIMIT,
            &[],
            QUERY_LIMIT,
            &mut stats,
        )
        .unwrap();
        if empty {
            assert_eq!(calls, plain.len());
        }
        assert_eq!(stats.queries, calls);
        assert!(stats.coverage.feedback_queries <= 4096 && calls <= QUERY_LIMIT);
        assert_eq!(stats.coverage.corrections, 0);
        assert_eq!(stats.coverage.found, 0);
        assert_eq!(model.predict(&target), base.predict(&target));
        assert_eq!(model.predict(&target), Some(0));
    }
}

#[test]
fn feedback_requires_an_explicit_channel_and_checks_every_answer() {
    let rows = [vec![123, 12], vec![22, 737]];
    let mut stats = Stats::default();
    let err = learn_checked(
        &rows,
        &[32, 32],
        &[0; 2],
        8,
        |_| panic!(),
        Ranking::Size,
        WORK_LIMIT,
        Counterexamples::Feedback,
        &mut stats,
    )
    .unwrap_err();
    assert!(err.contains("comparison teacher"));
    let err = learn_with_feedback(
        &rows,
        &[32, 32],
        &[0; 2],
        8,
        |_| panic!(),
        Ranking::Size,
        WORK_LIMIT,
        &[],
        MAX_OPAQUE_QUERIES + 1,
        &mut stats,
    )
    .unwrap_err();
    assert!(err.contains("query limit"));
    assert_eq!(stats, Stats::default());
    for fail in [true, false] {
        let err = learn_with_feedback(
            &rows,
            &[32, 32],
            &[0; 2],
            8,
            |r| {
                if r == [0x8aae_f142, 0] {
                    if fail {
                        return Err("teacher unavailable".into());
                    }
                    return Ok((256, vec![]));
                }
                Ok((0, vec![r[0].cmp(&0x8aae_f142)]))
            },
            Ranking::Size,
            WORK_LIMIT,
            &[],
            QUERY_LIMIT,
            &mut stats,
        )
        .unwrap_err();
        assert_eq!(
            err,
            if fail {
                "teacher unavailable"
            } else {
                "counterexample exceeded the result type"
            }
        );
        assert!((1..=32).contains(&stats.coverage.feedback_queries));
    }
}

fn check_isolated_points(
    points: &[[u64; 2]],
    trace: Option<impl Fn(&[u64]) -> Vec<std::cmp::Ordering>>,
) -> Coverage {
    // None of the points is in training. Distinct labels catch any mix-up
    // between successive guards, including points with a shared coordinate.
    let rows = [vec![23, 47], vec![69, 34], vec![512, 401]];
    let mut seen: std::collections::HashSet<_> = rows.iter().cloned().collect();
    let answer = |r: &[u64]| {
        points
            .iter()
            .position(|p| p == r)
            .map_or(0, |i| 31 + i as u64)
    };
    let mut query = |r: &[u64]| {
        assert!(seen.insert(r.to_vec()), "queried twice: {r:?}");
        Ok(answer(r))
    };
    let mut stats = Stats::default();
    let fit = if let Some(trace) = trace {
        learn_with_feedback(
            &rows,
            &[64; 2],
            &[0; 3],
            8,
            |r| Ok((query(r)?, trace(r))),
            Ranking::Size,
            WORK_LIMIT,
            &[],
            QUERY_LIMIT,
            &mut stats,
        )
    } else {
        learn_opaque(
            &rows,
            &[64; 2],
            &[0; 3],
            8,
            query,
            Ranking::Size,
            WORK_LIMIT,
            &[],
            &[],
            QUERY_LIMIT,
            &mut stats,
        )
    }
    .unwrap();
    let c = stats.coverage;
    assert_eq!((c.found, c.corrections), (points.len(), points.len()));
    assert_eq!((c.refits, c.range_guards, c.shift_guards), (0, 0, 0));
    assert_eq!((c.guidance_values, c.probe_values), (0, 0));
    assert_eq!(c.checked, seen.len());
    assert_eq!(stats.queries + rows.len(), seen.len());
    assert_eq!(fit.queries, stats.queries);
    assert!(c.feedback_queries + c.opaque_queries <= c.queries);
    assert!(c.queries <= stats.queries && stats.queries <= QUERY_LIMIT);
    assert!(stats.work <= WORK_LIMIT && !c.exhaustive);
    for &[x, y] in points {
        for a in x.saturating_sub(1)..=x.saturating_add(1) {
            for b in y.saturating_sub(1)..=y.saturating_add(1) {
                assert!(seen.contains(&[a, b][..]), "unchecked neighbor [{a}, {b}]");
            }
        }
        for &[_, b] in points {
            assert_eq!(fit.predict(&[x, b]), Some(answer(&[x, b])));
        }
    }
    for row in &seen {
        assert_eq!(fit.predict(row), Some(answer(row)));
    }
    c
}

#[test]
fn feedback_continues_past_boundary_and_bisected_exceptions() {
    let points = [
        [0x5ab6_6822_ab9c_d0a1, 0x9ba1_34d1_a245_6db5],
        [0xb88e_e940_4371_339c, 0x5f6c_d2c8_07eb_c0be],
        [0x07e4_d891_b3c7_d71c, 0xc812_9aa3_ee71_40bf],
        [0xf913_eb02_c934_3427, 0x70d4_9ca1_d35e_f055],
    ];
    for targets in [&points[..], &[points[0], points[1], [u64::MAX; 2]]] {
        // Model an if/else chain of short-circuit tests, with the
        // constant on the left in each first comparison.
        let c = check_isolated_points(
            targets,
            Some(|r: &[u64]| {
                let mut orders = Vec::new();
                for &[x, y] in targets {
                    orders.push(x.cmp(&r[0]));
                    if r[0] == x {
                        orders.push(r[1].cmp(&y));
                        if r[1] == y {
                            break;
                        }
                    }
                }
                orders
            }),
        );
        assert_eq!(c.feedback_found, if targets.len() == 4 { 4 } else { 2 });
        assert!((1..=4096).contains(&c.feedback_queries));
    }
}

#[test]
fn feedback_reuses_one_equality_for_several_nested_matches() {
    let a = 0x8e54_05b1_13a7_9861;
    let points = [
        [a, 0x935b_13b1_fc67_8400],
        [a, 0x3d27_bbe9_2991_d665],
        [a, 0xa432_356a_61fe_7329],
    ];
    let c = check_isolated_points(
        &points,
        Some(|r: &[u64]| {
            let mut orders = vec![r[0].cmp(&a)];
            if r[0] == a {
                for &[_, y] in &points {
                    orders.push(y.cmp(&r[1]));
                    if r[1] == y {
                        break;
                    }
                }
            }
            orders
        }),
    );
    assert_eq!(c.feedback_found, 3);
}

#[test]
fn opaque_probes_follow_multiple_near_maximum_points_using_only_labels() {
    let m = u64::MAX;
    let points = [[m - 7, m - 36], [m - 49, m - 63], [m - 54, m - 11]];
    let c = check_isolated_points(&points, None::<fn(&[u64]) -> Vec<std::cmp::Ordering>>);
    assert_eq!((c.feedback_queries, c.feedback_found), (0, 0));
    assert_eq!(c.opaque_found, 3);
}

#[test]
fn opaque_power_hit_releases_the_unused_small_grid_budget() {
    // A high power comes early in the sweep. The last two pairs are
    // beyond the initial three-fifths allocation on a pair of u64s.
    let points = [
        [(1 << 60) - 1, 1 << 57],
        [1 << 12, (1 << 10) + 1],
        [(1 << 9) + 1, (1 << 11) - 1],
    ];
    let c = check_isolated_points(&points, None::<fn(&[u64]) -> Vec<std::cmp::Ordering>>);
    assert_eq!((c.opaque_found, c.grid_side), (3, 0));
    assert!(c.opaque_queries > QUERY_LIMIT * 3 / 5);
    assert!(c.opaque_queries <= 46_000 + 2 + 8 * points.len());
}

#[test]
fn feedback_rejects_a_second_disagreement_at_a_diagonal_neighbor() {
    let (x, y) = (0x4a76_68b3_dd19_53b8, 0x9e1b_a243_bafe_0893);
    let mut stats = Stats::default();
    let result = learn_with_feedback(
        &[vec![21, 77], vec![980, 214]],
        &[64; 2],
        &[0; 2],
        8,
        |r| {
            // The second mismatch has no comparison feedback. Only
            // checking diagonals around the first can expose it.
            let mut trace = vec![r[0].cmp(&x)];
            if r[0] == x {
                trace.push(r[1].cmp(&y));
            }
            Ok((u64::from(r == [x, y] || r == [x + 1, y - 1]), trace))
        },
        Ranking::Size,
        1,
        &[],
        QUERY_LIMIT,
        &mut stats,
    );
    assert_eq!(result.unwrap_err(), search::OUT_OF_WORK);
    let c = stats.coverage;
    assert_eq!((c.found, c.corrections, c.refits), (2, 0, 1));
}

#[test]
fn feedback_handles_an_earlier_guard_at_the_midpoint_or_endpoint() {
    // At the midpoint the second trace entry is a comparison on y, with
    // the opposite ordering to the displaced second comparison on x.
    let mid = u64::MAX / 2;
    for edge in [mid, u64::MAX] {
        let points = [[edge, 0x1679], [mid - 11, 0x1532], [mid + 29, 0x4691]];
        check_isolated_points(
            &points,
            Some(|r: &[u64]| {
                let mut orders = vec![];
                for [x, y] in points {
                    orders.push(r[0].cmp(&x));
                    if r[0] == x {
                        orders.push(r[1].cmp(&y));
                        if r[1] == y {
                            break;
                        }
                    }
                }
                orders
            }),
        );
    }
}

#[test]
fn five_observed_exceptions_do_not_publish_a_partial_repair() {
    let mut stats = Stats::default();
    let result = learn_with_feedback(
        &[vec![19, 71], vec![91, 30]],
        &[64; 2],
        &[0; 2],
        8,
        |r| {
            let mut orders = vec![r[0].cmp(&789_456)];
            if r[0] == 789_456 {
                for y in [371, 1711, 671, 8199, 9045] {
                    orders.push(r[1].cmp(&y));
                    if r[1] == y {
                        return Ok((1, orders));
                    }
                }
            }
            Ok((0, orders))
        },
        Ranking::Size,
        1,
        &[],
        QUERY_LIMIT,
        &mut stats,
    );
    assert_eq!(result.unwrap_err(), search::OUT_OF_WORK);
    let c = stats.coverage;
    assert_eq!(
        (c.feedback_found, c.found, c.corrections, c.refits),
        (5, 5, 0, 1)
    );
    assert!(stats.queries < QUERY_LIMIT);
}
