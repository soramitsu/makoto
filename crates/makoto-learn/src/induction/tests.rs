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
