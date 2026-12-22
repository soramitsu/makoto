use super::*;
use Feature::{Channel, Constant, Context as Encoder, Index};
use Predicate::{Branch, Leaf};
use Test::{Bit, Eq, Le};

fn guard(test: Test) -> Predicate {
    Branch {
        test,
        yes: Box::new(Leaf(true)),
        no: Box::new(Leaf(false)),
    }
}

fn graph(x: u8) -> Graph {
    Graph {
        nodes: vec![vec![x]],
        edges: vec![[0, 0]],
        edge_features: vec![],
        root: 0,
    }
}

fn leaf(x: u8, y: u8) -> Node {
    Node {
        payload: vec![x.into(), y.into()],
        children: vec![None, None],
    }
}

fn countdown(x: u8, cap: usize) -> Vec<u8> {
    (0..cap)
        .map(|i| x.saturating_sub(i.min(255) as u8))
        .take_while(|&v| v != 3 && v != 7)
        .collect()
}

fn graph_model() -> GraphModel {
    let mut cases: Vec<_> = (0..=12).map(|x| (x, 16)).collect();
    cases.extend([(12, 0), (12, 1), (12, 2), (0, 257), (255, 257), (254, 255)]);
    let graphs: Vec<_> = cases.iter().map(|&(x, _)| graph(x)).collect();
    let labels: Vec<_> = cases
        .iter()
        .map(|&(x, n)| countdown(x, n).into_iter().map(|v| vec![v]).collect())
        .collect();
    let limits: Vec<_> = cases.iter().map(|&(_, n)| n).collect();
    fit_graph(&graphs, &labels, 1, 0, 1, 1, 1, Some(&limits))
        .unwrap()
        .remove(0)
}

#[test]
fn graph_learns_two_distinct_stop_bytes_and_never_hits_below_both() {
    let model = graph_model();
    assert_eq!(
        model.predicate.any_of(),
        Some(vec![
            Eq(Channel(0), Constant(7)),
            Eq(Channel(0), Constant(3))
        ])
    );
    for x in 0..=255 {
        let input = graph(x);
        for cap in [0, 1, 8, 257] {
            let expected = countdown(x, cap);
            assert_eq!(model.predict_flat(&input, Some(cap)).unwrap(), expected);
            assert_eq!(
                model
                    .stream(&input, Some(cap))
                    .unwrap()
                    .try_collect_flat()
                    .unwrap(),
                expected
            );
        }
    }
    let mut g = graph(5);
    g.edges.push([0, 0]);
    assert_eq!(
        model.predict(&g, None).unwrap(),
        [vec![10], vec![9], vec![8]]
    );
    assert_eq!(
        model.predict_flat(&graph(1), None).unwrap().len(),
        DEFAULT_LIMIT
    );
    assert_eq!(
        model.predict_flat(&graph(2), Some(65537)).unwrap(),
        countdown(2, 65537)
    );
    assert_eq!(model.predict_flat(&graph(2), Some(usize::MAX)), None);
    assert_eq!(
        model
            .predict_flat(&graph(255), Some(usize::MAX))
            .unwrap()
            .len(),
        248
    );
}

fn transfer(a: u8, b: u8, cap: usize) -> Vec<Vec<u8>> {
    let n = a.saturating_sub(2).min(9u8.saturating_sub(b));
    (0..n).take(cap).map(|i| vec![a - i, b + i]).collect()
}

#[test]
fn tree_learns_disjunction_and_restarts_in_forests() {
    // The example's clipped root totals, including three truncated runs.
    let cases = [
        (0, 0),
        (1, 0),
        (2, 0),
        (3, 0),
        (4, 0),
        (6, 1),
        (7, 4),
        (9, 4),
        (10, 0),
        (16, 0),
        (30, 6),
        (3, 8),
        (2, 8),
        (2, 9),
        (4, 9),
        (20, 10),
        (255, 8),
        (255, 9),
        (14, 2),
        (14, 2),
        (14, 2),
        (15, 4),
        (9, 3),
        (255, 7),
        (20, 255),
        (51, 6),
    ];
    let mut limits = [16; 26];
    limits[18..].copy_from_slice(&[0, 1, 2, 12, 8, 257, 255, 1025]);
    let nodes = cases.map(|(a, b)| leaf(a, b));
    let roots: Vec<_> = (0..nodes.len()).collect();
    let labels: Vec<_> = cases
        .into_iter()
        .zip(limits)
        .map(|((a, b), n)| transfer(a, b, n))
        .collect();
    let model = fit_tree(&nodes, &roots, &labels, 2, 2, Some(&limits))
        .unwrap()
        .remove(0);
    assert_eq!(
        model.predicate.any_of(),
        Some(vec![
            Le(Constant(9), Channel(1)),
            Le(Channel(0), Constant(2))
        ])
    );
    for a in 0..=255 {
        for b in 0..=255 {
            let input = [leaf(a, b)];
            let expected = transfer(a, b, 16).concat();
            assert_eq!(model.predict_flat(&input, None).unwrap(), expected);
            assert_eq!(
                model
                    .stream(&input, None)
                    .unwrap()
                    .try_collect_flat()
                    .unwrap(),
                expected
            );
        }
    }
    let mut branch = leaf(3, 1);
    branch.children[1] = Some(0);
    let forest = [leaf(10, 0), branch, leaf(8, 1), leaf(2, 8)];
    assert_eq!(
        model
            .predict_forest_flat(&forest, &[1, 2, 3], Some(&[1, 12, 9]))
            .unwrap(),
        [vec![13, 1], transfer(8, 1, 12).concat(), vec![]]
    );
    assert_eq!(
        model.predict_forest_flat(&forest, &[1, 2, 3], Some(&[1, 12])),
        None
    );
    assert_eq!(
        model
            .stream_until(&forest[..2], Some(1024), |row, x, i| {
                assert_eq!(x, [13, 1]);
                assert_eq!(row, [13 - i as u8, 1 + i as u8]);
                i == 4
            })
            .unwrap()
            .count(),
        4
    );
}

#[test]
fn capped_sequences_do_not_imply_terminal_states() {
    let fit = |labels: &[Vec<Vec<u8>>], limits: &[usize]| {
        fit_graph(&[graph(7), graph(7)], labels, 1, 0, 1, 1, 1, Some(limits))
    };
    let ys = [vec![], vec![vec![7]]];
    assert!(fit(&ys, &[0, 1]).unwrap().is_empty());
    assert!(fit(&ys, &[1, 2]).unwrap().is_empty());
    assert!(!fit(&ys, &[0, 2]).unwrap().is_empty());
    assert!(fit(&ys, &[0, 0]).is_err());
    assert!(fit(&ys, &[0]).is_err());
    let empty = fit(&[vec![], vec![]], &[0, 1]).unwrap().remove(0);
    assert_eq!(empty.predicate, Leaf(true));
    assert!(empty
        .predict_flat(&graph(64), Some(usize::MAX))
        .unwrap()
        .is_empty());
}

#[test]
fn arbitrary_callback_sees_full_index_and_runs_exactly_once_per_checked_row() {
    let model = graph_model();
    let mut calls = 0usize;
    let input = graph(7);
    let accepted = model
        .stream_until(&input, None, |row, x, i| {
            assert_eq!(calls, i);
            assert_eq!(x, [7]);
            assert_eq!(row, [7u8.saturating_sub(i.min(255) as u8)]);
            calls += 1;
            i == 300
        })
        .unwrap()
        .count();
    assert_eq!((accepted, calls), (300, 301));
    assert_eq!(
        model
            .stream_until(&input, Some(0), |_, _, _| panic!())
            .unwrap()
            .count(),
        0
    );
    assert_eq!(
        model
            .stream_until(&input, Some(2), |_, _, _| false)
            .unwrap()
            .count(),
        2
    );
}

#[test]
fn every_three_input_truth_table_and_byte_parity() {
    let data: [[u8; 3]; 8] = std::array::from_fn(|i| [i as u8 & 1, i as u8 >> 1 & 1, i as u8 >> 2]);
    for truth in 0..=255u8 {
        let mut samples: Vec<_> = data
            .iter()
            .enumerate()
            .map(|(i, row)| Decision {
                row,
                context: &[],
                index: 0,
                stop: truth & (1 << i) != 0,
            })
            .collect();
        let p = Predicate::fit(&samples).unwrap();
        for d in &samples {
            assert_eq!(p.evaluate(d.row, d.context, d.index), Some(d.stop));
        }
        samples.reverse();
        assert_eq!(Predicate::fit(&samples).unwrap(), p);
    }
    let bytes: [[u8; 1]; 256] = std::array::from_fn(|i| [i as u8]);
    let samples = bytes.each_ref().map(|row| Decision {
        row,
        context: &[],
        index: 0,
        stop: row[0].count_ones() % 2 == 1,
    });
    let p = Predicate::fit(&samples).unwrap();
    for d in &samples {
        assert_eq!(p.evaluate(d.row, d.context, d.index), Some(d.stop));
    }
}

#[test]
fn bits_context_comparisons_and_wrapping_positions() {
    let bytes: [[u8; 1]; 256] = std::array::from_fn(|i| [i as u8]);
    let samples = bytes.each_ref().map(|row| Decision {
        row,
        context: &[],
        index: 0,
        stop: row[0] & 8 != 0,
    });
    assert_eq!(Predicate::fit(&samples).unwrap(), guard(Bit(Channel(0), 3)));
    for equal in [true, false] {
        let mut data = vec![];
        for row in &bytes[..16] {
            for context in &bytes[..16] {
                data.push(Decision {
                    row,
                    context,
                    index: 0,
                    stop: if equal {
                        row == context
                    } else {
                        row <= context
                    },
                });
            }
        }
        let test = if equal {
            Eq(Channel(0), Encoder(0))
        } else {
            Le(Channel(0), Encoder(0))
        };
        assert_eq!(Predicate::fit(&data).unwrap(), guard(test));
    }
    let mut data: Vec<_> = (0..512)
        .map(|index| Decision {
            row: &[0],
            context: &[],
            index,
            stop: index % 256 == 17,
        })
        .collect();
    let mut model = graph_model();
    model.predicate = Predicate::fit(&data).unwrap();
    assert_eq!(model.predicate, guard(Eq(Index, Constant(17))));
    assert_eq!(model.predicate.evaluate(&[0], &[], 273), Some(true));
    assert_eq!(
        model.predict_flat(&graph(0), Some(usize::MAX)).unwrap(),
        vec![0; 17]
    );
    data[273].stop = false;
    assert!(Predicate::fit(&data).is_err());
    // The same position byte occurs twice on a trajectory. Check the
    // row too before stopping, and require a real position wrap.
    model.predicate = Branch {
        test: Eq(Channel(0), Constant(0)),
        yes: Box::new(guard(Eq(Index, Constant(17)))),
        no: Box::new(Leaf(false)),
    };
    assert_eq!(
        model.predict_flat(&graph(200), Some(65537)).unwrap().len(),
        273
    );
    model.predicate = guard(Bit(Encoder(0), 0));
    assert_eq!(
        model.predict_flat(&graph(2), Some(65537)).unwrap(),
        countdown(2, 65537)
    );
}

#[test]
fn malformed_predicates_and_mismatched_samples_are_rejected() {
    let d = Decision {
        row: &[5],
        context: &[],
        index: 0,
        stop: true,
    };
    assert!(Predicate::fit(&[]).is_err());
    assert!(Predicate::fit(&[d, Decision { row: &[5, 6], ..d }]).is_err());
    assert!(Predicate::fit(&[d, Decision { context: &[0], ..d }]).is_err());
    assert!(Predicate::fit(&[Decision { row: &[], ..d }]).is_err());
    assert_eq!(guard(Bit(Index, 8)).evaluate(&[0], &[], 0), None);
    let mut p = guard(Le(Encoder(1), Channel(0)));
    p = Branch {
        test: Bit(Index, 0),
        yes: Box::new(Leaf(true)),
        no: Box::new(p),
    };
    assert_eq!(p.evaluate(&[0], &[0], 1), None);
    let mut model = graph_model();
    model.predicate = guard(Eq(Channel(1), Constant(3)));
    assert!(!model.valid());
    assert_eq!(model.predict_flat(&graph(4), None), None);
    let mut p = Leaf(false);
    for _ in 0..MAX_DEPTH {
        p = Branch {
            test: Bit(Index, 0),
            yes: Box::new(Leaf(true)),
            no: Box::new(p),
        };
    }
    assert!(p.valid(0, 1));
    p = Branch {
        test: Bit(Index, 0),
        yes: Box::new(Leaf(true)),
        no: Box::new(p),
    };
    assert!(!p.valid(0, 1));
    let mut p = Leaf(false);
    for _ in 0..9 {
        p = Branch {
            test: Bit(Index, 0),
            yes: Box::new(p.clone()),
            no: Box::new(p),
        };
    }
    assert!(!p.valid(0, 1));
}

#[test]
fn fitting_uses_custom_stop_on_predictions_and_full_index() {
    // The unchanging row and low byte of the index alias on positions 1
    // and 257. A learned byte predicate cannot tell these apart.
    let inputs = [graph(0), graph(7), graph(12)];
    let labels = [vec![], vec![vec![7]; 257], vec![vec![12]; 3]];
    let mut calls = 0;
    let (network, decoder, ys) = fit_graph_until(
        &inputs,
        &labels,
        1,
        0,
        1,
        1,
        1,
        Some(&[1, 300, 3]),
        |row, x, i| {
            assert_eq!(row, x);
            assert_eq!(x.len(), 1);
            if x[0] == 12 {
                assert!(i < 3);
            }
            calls += 1;
            Some(x[0] == 0 || i == 257)
        },
    )
    .unwrap()
    .remove(0);
    assert_eq!(calls, 1 + 258 + 3);
    assert_eq!(ys, [vec![], vec![7; 257], vec![12; 3]]);
    let model = GraphModel {
        network,
        decoder,
        predicate: Leaf(false),
    };
    assert_eq!(
        model
            .stream_until(&graph(3), None, |_, _, i| i == 257)
            .unwrap()
            .count(),
        257
    );

    for decision in [None, Some(true), Some(false)] {
        let fit = fit_graph_until(
            &[graph(2)],
            &[vec![vec![2]]],
            1,
            0,
            1,
            1,
            1,
            None,
            |_, _, _| decision,
        )
        .unwrap();
        assert!(fit.is_empty());
    }
}

#[test]
fn custom_tree_fit_accepts_censored_runs_including_zero_limits() {
    let inputs = [leaf(3, 6), leaf(7, 4), leaf(20, 1)];
    let labels = [vec![], transfer(7, 4, 2), transfer(20, 1, 4)];
    let mut checked = vec![];
    let (_, _, ys) = fit_tree_until(
        &inputs,
        &[0, 1, 2],
        &labels,
        2,
        2,
        Some(&[0, 2, 4]),
        |row, x, i| {
            assert_eq!(row, [x[0] - i as u8, x[1] + i as u8]);
            checked.push(i);
            Some(false)
        },
    )
    .unwrap()
    .remove(0);
    assert_eq!(checked, [0, 1, 0, 1, 2, 3]);
    assert_eq!(ys, labels.map(|ys| ys.concat()));
    let labels = [vec![], vec![], vec![]];
    let (_, _, ys) = fit_tree_until(
        &inputs,
        &[0, 1, 2],
        &labels,
        2,
        2,
        Some(&[0; 3]),
        |_, _, _| panic!(),
    )
    .unwrap()
    .remove(0);
    assert_eq!(ys, [Vec::<u8>::new(), vec![], vec![]]);
    assert!(fit_tree_until(
        &inputs,
        &[0, 1, 2],
        &labels,
        2,
        2,
        Some(&[0]),
        |_, _, _| panic!()
    )
    .is_err());
}

#[test]
fn translated_bounds_include_the_last_reachable_phase_and_fall_back_on_swaps() {
    let mut model = graph_model();
    let input = graph(255);
    model.predicate = Branch {
        test: Eq(Channel(0), Constant(0)),
        yes: Box::new(guard(Eq(Index, Constant(254)))),
        no: Box::new(Leaf(false)),
    };
    for n in [254, 255, 256, 509, 510, 511, usize::MAX] {
        let predicted = model.predict_flat(&input, Some(n)).unwrap();
        assert_eq!(predicted.len(), n.min(510));
        assert_eq!(
            model
                .stream(&input, Some(n))
                .unwrap()
                .try_collect_flat()
                .unwrap(),
            predicted
        );
    }
    // A decrement of two can jump over an equality target.
    model.decoder.transition[0].bias = -2;
    model.predicate = guard(Eq(Channel(0), Constant(6)));
    assert_eq!(model.predict_flat(&input, Some(4096)).unwrap().len(), 4096);
    assert_eq!(model.predict_flat(&graph(10), None).unwrap(), [10, 8]);
    // Recurrence x' = 255 - x requires the full state and position.
    model.decoder.transition[0].bias = 255;
    model.decoder.transition[0].weights[1] = -1;
    model.predicate = guard(Eq(Index, Constant(5)));
    assert_eq!(
        model.predict_flat(&input, None).unwrap(),
        [255, 0, 255, 0, 255]
    );
    model.predicate = guard(Eq(Channel(0), Constant(19)));
    let expected: Vec<_> = [255, 0].into_iter().cycle().take(65537).collect();
    assert_eq!(model.predict_flat(&input, Some(65537)).unwrap(), expected);
}
