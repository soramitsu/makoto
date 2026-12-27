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
    assert_eq!((c.found, c.feedback_found, c.corrections), (3, 2, 3));
    assert_eq!((c.feedback_bits, c.feedback_queries), (bits, bits));
    assert!(bits <= 4096 && bits < stats.queries && stats.queries <= QUERY_LIMIT);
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
    assert!(bits <= bit_limit && stats.queries <= QUERY_LIMIT);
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
    for limit in [511, 656, 1800, 4096, 5119, 5120, 6144, QUERY_LIMIT] {
        let mut seen = std::collections::HashSet::new();
        bit::probe(&[32, 64], limit, false, |row| {
            assert!(seen.insert(row.to_vec()));
            Ok(Some(feedback::Trace::from_bit(Some(false))))
        })
        .unwrap();
        let levels = (limit.saturating_sub(4096) / 1024).min(2);
        assert_eq!(seen.len(), limit.min(2 * (128 + 1023)) + levels * 1024);
    }
}

#[test]
fn one_bit_limits_the_fine_grid_when_both_changes_are_visible() {
    check_pair_budget(32, [0x2812_3456, 0x93ab_cdef], 6144);
}

#[test]
fn one_bit_cancelled_pair_keeps_the_bisection_reserve() {
    check_pair_budget(32, [0x2812_3456, 0x29ab_cdef], 34_816);
}

#[test]
fn one_bit_fine_grid_uses_distinct_cuts_on_short_words() {
    check_pair_budget(16, [0x2812, 0x29ab], 34_816);
}

fn check_pair_budget(width: u32, points: [u64; 2], max_attempts: usize) {
    let mut counts = Vec::new();
    for limit in [4096, 4099, 12_000, QUERY_LIMIT] {
        let mut seen = std::collections::HashSet::new();
        bit::probe(&[width], limit, false, |row| {
            assert!(seen.insert(row[0]));
            let bit = (row[0] < points[0]) ^ (row[0] < points[1]);
            Ok(Some(feedback::Trace::from_bit(Some(bit))))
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
    assert!(counts[3] > 4096);
    assert_eq!(counts[2] == counts[3], max_attempts <= 12_000);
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
