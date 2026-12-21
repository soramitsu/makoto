use super::*;

fn g(x: u8) -> Graph {
    Graph {
        nodes: vec![vec![x]],
        edges: vec![[0, 0]],
        root: 0,
        edge_features: vec![],
    }
}

fn leaf(a: u8, b: u8) -> Node {
    Node {
        payload: vec![a.into(), b.into()],
        children: vec![None, None],
    }
}

fn countdown(n: u8, limit: usize) -> Vec<Vec<u8>> {
    (4..=n).rev().take(limit).map(|x| vec![x]).collect()
}

fn transfer(a: u8, b: u8, limit: usize) -> Vec<Vec<u8>> {
    (0..a.saturating_sub(b).div_ceil(2))
        .take(limit)
        .map(|i| vec![a - i, b + i])
        .collect()
}

fn graph() -> GraphModel {
    let samples = [(0, 8), (3, 3), (4, 10), (5, 6), (17, 1), (17, 0), (12, 24)];
    let limits = samples.map(|(_, cap)| cap);
    fit_graph(
        &samples.map(|(x, _)| g(x)),
        &samples.map(|(x, n)| countdown(x, n)),
        1,
        0,
        1,
        1,
        1,
        Some(&limits),
    )
    .unwrap()
    .remove(0)
}

fn tree() -> TreeModel {
    let samples = [
        (1, 0),
        (3, 3),
        (7, 9),
        (11, 6),
        (250, 245),
        (255, 1),
        (0, 255),
    ];
    fit_tree(
        &samples.map(|(a, b)| leaf(a, b)),
        &[0, 1, 2, 3, 4, 5, 6],
        &samples.map(|(a, b)| transfer(a, b, 4096)),
        2,
        2,
        None,
    )
    .unwrap()
    .remove(0)
}

#[test]
fn terminal_tests_precede_emission_and_ignore_censored_boundaries() {
    let model = graph();
    assert_eq!(
        model.stop,
        Stop {
            channel: 0,
            op: Op::Le,
            rhs: Operand::Constant(3)
        }
    );
    assert_eq!(model.stop.stride(&model.decoder), Some(1));
    for x in 0..=255u8 {
        let input = g(x);
        for cap in [0, 1, 7, usize::MAX] {
            let expected = countdown(x, cap).concat();
            assert_eq!(
                model.predict_flat(&input, Some(cap)),
                Some(expected.clone())
            );
            let mut rows = model.stream(&input, Some(cap)).unwrap();
            let bytes = rows.by_ref().map(|r| r.as_ref()[0]).collect::<Vec<_>>();
            assert_eq!(bytes, expected);
            assert_eq!(rows.next(), None);
            assert_eq!(rows.next(), None);
        }
    }
    let mut repeated = g(200);
    repeated.edges.push([0, 0]);
    assert_eq!(model.predict(&repeated, None), Some(countdown(255, 4096)));
}

#[test]
fn channel_crossing_is_exact_for_every_byte_pair() {
    let model = tree();
    assert_eq!(
        model.stop,
        Stop {
            channel: 0,
            op: Op::Le,
            rhs: Operand::Channel(1)
        }
    );
    assert_eq!(model.stop.stride(&model.decoder), Some(2));
    for a in 0..=255u8 {
        for b in 0..=255u8 {
            let bytes = model.predict_flat(&[leaf(a, b)], None).unwrap();
            let count = usize::from(a.saturating_sub(b).div_ceil(2));
            assert_eq!(bytes.len(), 2 * count);
            for (i, row) in bytes.chunks_exact(2).enumerate() {
                assert_eq!(row, [a - i as u8, b + i as u8]);
                assert!(row[0] > row[1]);
            }
        }
    }
}

#[test]
fn reverse_comparison_and_context_dependent_termination() {
    // The first channel starts at x and increments until reaching the
    // second encoder feature. This threshold varies between inputs.
    let cases = [
        (0, 5),
        (8, 3),
        (1, 3),
        (0, 11),
        (50, 59),
        (10, 11),
        (255, 255),
    ];
    let labels = cases.map(|(x, end)| (x..end).map(|v| vec![v]).collect());
    let model = fit_tree(
        &cases.map(|(a, b)| leaf(a, b)),
        &[0, 1, 2, 3, 4, 5, 6],
        &labels,
        2,
        1,
        None,
    )
    .unwrap()
    .remove(0);
    assert_eq!(
        model.stop,
        Stop {
            channel: 0,
            op: Op::Ge,
            rhs: Operand::Context(1)
        }
    );
    assert_eq!(model.stop.stride(&model.decoder), Some(1));
    assert_eq!(
        model.predict_flat(&[leaf(250, 255)], None),
        Some(vec![250, 251, 252, 253, 254])
    );
    assert_eq!(model.predict_flat(&[leaf(20, 18)], None), Some(vec![]));
}

#[test]
fn missing_initial_states_are_inferred_from_the_observed_stops() {
    // Every nonempty sequence starts at four. A constant initial value
    // would wrongly emit at least one row on the empty examples.
    let inputs = [g(0), g(2), g(3), g(4)];
    let labels = [vec![], vec![], vec![], vec![vec![4]]];
    let model = fit_graph(&inputs, &labels, 1, 0, 1, 1, 1, None)
        .unwrap()
        .remove(0);
    assert_eq!(model.decoder.initial[0].weights, [1]);
    assert_eq!(model.stop.rhs, Operand::Constant(3));
    for (x, y) in inputs.iter().zip(labels) {
        assert_eq!(model.predict(x, None), Some(y));
    }
}

#[test]
fn censored_only_and_inconsistent_observations_do_not_produce_rules() {
    let data = [g(3), g(3)];
    let labels = [vec![], vec![vec![3]]];
    assert!(fit_graph(&data, &labels, 1, 0, 1, 1, 1, Some(&[0, 1]))
        .unwrap()
        .is_empty());
    assert!(fit_graph(&data, &labels, 1, 0, 1, 1, 1, None)
        .unwrap()
        .is_empty());
    assert!(fit_graph(&data, &labels, 1, 0, 1, 1, 1, Some(&[1, 0])).is_err());
    assert!(fit_graph(&data, &labels, 1, 0, 1, 1, 1, Some(&[1])).is_err());
    let too_long = [vec![vec![1]; DEFAULT_LIMIT + 1]];
    assert!(fit_graph(&[g(1)], &too_long, 1, 0, 1, 1, 1, None).is_err());
    let model = fit_graph(&data, &[vec![], vec![]], 1, 0, 1, 1, 2, None)
        .unwrap()
        .remove(0);
    assert_eq!(model.predict(&g(55), None), Some(vec![]));
}

#[test]
fn unseen_cycles_are_capped_and_impossible_allocations_return_none() {
    // The training inputs either stop immediately or reach their caps.
    // A new input can repeat the same accepted row forever without a cap.
    let inputs = [g(0), g(1), g(2), g(5)];
    let labels = [vec![], vec![vec![1]; 2], vec![vec![2]; 3], vec![vec![5]; 5]];
    let model = fit_graph(&inputs, &labels, 1, 0, 1, 1, 1, Some(&[1, 2, 3, 5]))
        .unwrap()
        .remove(0);
    assert_eq!(model.stop.stride(&model.decoder), None);
    assert_eq!(
        model.predict_flat(&g(250), None),
        Some(vec![250; DEFAULT_LIMIT])
    );
    assert_eq!(model.predict_flat(&g(3), Some(65537)), Some(vec![3; 65537]));
    assert_eq!(model.predict_flat(&g(0), Some(usize::MAX)), Some(vec![]));
    assert!(model.predict_flat(&g(5), Some(usize::MAX)).is_none());
    assert_eq!(
        model
            .stream(&g(11), Some(usize::MAX))
            .unwrap()
            .take(3)
            .count(),
        3
    );
}

#[test]
fn position_and_state_must_both_repeat_to_skip_rows() {
    let mut model = graph();
    model.decoder.transition[0].weights = vec![0, 0, 1];
    model.decoder.transition[0].bias = 0;
    model.stop = Stop {
        channel: 0,
        op: Op::Ge,
        rhs: Operand::Constant(254),
    };
    assert_eq!(model.stop.stride(&model.decoder), None);
    let bytes = model.predict_flat(&g(3), Some(usize::MAX)).unwrap();
    assert_eq!(bytes.len(), 254);
    assert_eq!(&bytes[..5], &[3, 1, 2, 3, 4]);
    // Starting with the same byte does not imply continuation at zero.
    assert_eq!(model.predict_flat(&g(255), None), Some(vec![]));
}

#[test]
fn malformed_rules_and_forests_fail_closed() {
    let mut model = tree();
    let mut nodes = [leaf(7, 1), leaf(9, 2), leaf(3, 5)];
    nodes[2].children[0] = Some(1);
    assert_eq!(
        model.predict_forest_flat(&nodes, &[0, 2], Some(&[1, 10])),
        Some(vec![vec![7, 1], transfer(12, 7, 10).concat()])
    );
    assert!(model
        .predict_forest_flat(&nodes, &[0, 2], Some(&[1]))
        .is_none());
    assert!(model
        .predict_forest_flat(&nodes, &[0, 1, 2], None)
        .is_none());
    for operand in [
        Operand::Channel(0),
        Operand::Channel(2),
        Operand::Context(2),
    ] {
        model.stop.rhs = operand;
        assert!(!model.valid());
        assert!(model.predict(&nodes[..1], None).is_none());
        assert_eq!(model.stop.stride(&model.decoder), None);
    }
    model.stop.channel = usize::MAX;
    assert!(model.predict_flat(&nodes, None).is_none());
}

#[test]
fn deep_postorder_input_uses_bounded_call_stack() {
    std::thread::Builder::new()
        .stack_size(65536)
        .spawn(|| {
            let model = tree();
            let input = (0usize..262144)
                .map(|i| Node {
                    payload: vec![1, 0],
                    children: vec![i.checked_sub(1), None],
                })
                .collect::<Vec<_>>();
            assert_eq!(
                model.predict_flat(&input, None),
                Some(transfer(255, 0, 4096).concat())
            );
        })
        .unwrap()
        .join()
        .unwrap();
}
