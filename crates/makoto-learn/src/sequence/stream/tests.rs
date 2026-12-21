use super::*;

fn g(x: u8) -> Graph {
    Graph {
        nodes: vec![vec![x]],
        edges: vec![[0, 0]],
        root: 0,
        edge_features: vec![],
    }
}

fn leaf(a: i64, b: i64) -> Node {
    Node {
        payload: vec![a, b],
        children: vec![None, None],
    }
}

fn pulse(x: u8, n: usize) -> Vec<Vec<u8>> {
    (0..n)
        .map(|i| vec![if i % 2 == 0 { x } else { 0 }])
        .collect()
}

fn swap(a: u8, b: u8, n: usize) -> Vec<Vec<u8>> {
    (0..n)
        .map(|i| if i % 2 == 0 { vec![a, b] } else { vec![b, a] })
        .collect()
}

fn graph() -> GraphModel {
    let cases = [(6, 0), (0, 5), (3, 2), (5, 7), (2, 12)];
    fit_graph(
        &cases.map(|(x, _)| g(x)),
        &cases.map(|(x, n)| pulse(x, n)),
        1,
        0,
        1,
        1,
        1,
        Some(&cases.map(|(_, n)| n)),
    )
    .unwrap()
    .remove(0)
}

fn tree() -> TreeModel {
    let cases = [(4, 5, 0), (0, 5, 3), (3, 2, 7), (5, 10, 5)];
    fit_tree(
        &cases.map(|(a, b, _)| leaf(a, b)),
        &[0, 1, 2, 3],
        &cases.map(|(a, b, n)| swap(a as u8, b as u8, n)),
        2,
        2,
        Some(&cases.map(|(_, _, n)| n)),
    )
    .unwrap()
    .remove(0)
}

#[test]
fn learn_and_roll_out_alternating_streams_beyond_the_byte_range() {
    let model = graph();
    assert_eq!(
        model.count,
        Length {
            source: Source::Horizon,
            scale: 1,
            bias: 0
        }
    );
    assert_eq!(model.decoder.transition[0].weights, [1, -1, 0]);
    let mut input = g(170);
    input.edges.push([0, 0]);
    for n in [0, 1, 2, 3, 255, 256, 257, 65_537] {
        let ys = pulse(255, n);
        assert_eq!(model.predict_flat(&input, Some(n)), Some(ys.concat()));
        assert_eq!(model.predict(&input, Some(n)), Some(ys));
    }
    assert!(model.stream(&input, None).is_none());
    let mut model = model;
    model.decoder.length.weights.clear();
    assert_eq!(model.predict_flat(&g(7), Some(3)), Some(vec![7, 0, 7]));
}

#[test]
fn full_machine_horizon_is_lazy_and_checked_collection_rejects_overflow() {
    let model = tree();
    let input = [leaf(6, 9)];
    let mut stream = model.stream(&input, Some(usize::MAX)).unwrap();
    assert_eq!(stream.len(), usize::MAX);
    assert_eq!(stream.next().unwrap().as_ref(), [6, 9]);
    assert_eq!(stream.len(), usize::MAX - 1);
    assert_eq!(stream.nth(usize::MAX - 3).unwrap().as_ref(), [9, 6]);
    assert_eq!(stream.len(), 1);
    assert_eq!(stream.next().unwrap().as_ref(), [6, 9]);
    assert_eq!(stream.next(), None);
    assert_eq!(stream.next(), None);
    assert!(model.predict_flat(&input, Some(usize::MAX)).is_none());
    assert!(model.predict(&input, Some(usize::MAX)).is_none());
    assert!(graph().predict_flat(&g(1), Some(usize::MAX)).is_none());
}

#[test]
fn checked_scaling_and_signed_offset_floor() {
    let observed = [(0, 0), (1, 0), (2, 2), (5, 11), (7, 17)];
    let model = fit_graph(
        &observed.map(|_| g(6)),
        &observed.map(|(_, n)| pulse(6, n)),
        1,
        0,
        1,
        1,
        1,
        Some(&observed.map(|(h, _)| h)),
    )
    .unwrap()
    .remove(0);
    assert_eq!(
        model.count,
        Length {
            source: Source::Horizon,
            scale: 3,
            bias: -4
        }
    );
    assert_eq!(model.predict_flat(&g(6), Some(1)), Some(vec![]));
    assert!(model.stream(&g(6), Some(usize::MAX)).is_none());
    let plus = Length {
        source: Source::Nodes,
        scale: 1,
        bias: 7,
    };
    assert_eq!(plus.apply(usize::MAX - 7), Some(usize::MAX));
    assert_eq!(plus.apply(usize::MAX - 6), None);
    for invalid in [
        Length { scale: 0, ..plus },
        Length { scale: 5, ..plus },
        Length {
            bias: i64::MIN,
            ..plus
        },
        Length {
            source: Source::Constant,
            ..plus
        },
    ] {
        assert_eq!(invalid.apply(1), None);
    }
}

#[test]
fn graph_length_can_follow_nodes_edges_or_raw_feature_sum() {
    let inputs = [(1, 0, 0), (2, 2, 1), (3, 1, 7), (5, 4, 4)].map(|(vertices, edges, x)| Graph {
        nodes: vec![vec![x]; vertices],
        edges: vec![[0, 0]; edges],
        ..g(0)
    });
    for (source, counts) in [
        (Source::Nodes, [1, 2, 3, 5]),
        (Source::Edges, [0, 2, 1, 4]),
        (Source::Feature(0), [0, 2, 21, 20]),
    ] {
        let labels = counts.map(|n| vec![vec![7]; n]);
        let model = fit_graph(&inputs, &labels, 1, 0, 1, 1, 1, None)
            .unwrap()
            .remove(0);
        assert_eq!(
            model.count,
            Length {
                source,
                scale: 1,
                bias: 0
            }
        );
        let input = Graph {
            nodes: vec![vec![255]; 300],
            edges: vec![[0, 0]; 7],
            ..g(0)
        };
        let n = match source {
            Source::Nodes => 300,
            Source::Edges => 7,
            _ => 76500,
        };
        assert_eq!(model.predict_flat(&input, None), Some(vec![7; n]));
    }
}

#[test]
fn absolute_forest_indices_and_raw_payload_count_reset_per_tree() {
    let mut inputs = [leaf(1, 0), leaf(1, 2), leaf(0, 4), leaf(1, 1)];
    inputs[2].children = vec![Some(1), None];
    let roots = [0, 2, 3];
    let labels = [0, 6, 1].map(|n| vec![vec![42]; n]);
    let model = fit_tree(&inputs, &roots, &labels, 2, 1, None)
        .unwrap()
        .remove(0);
    assert_eq!(model.count.source, Source::Feature(1));
    assert_eq!(
        model.predict_forest_flat(&inputs, &roots, None),
        Some(labels.map(|rows| rows.concat()).to_vec())
    );
    assert_eq!(model.stream(&[leaf(7, 70000)], None).unwrap().len(), 70000);
    assert!(model.stream(&[leaf(9, -3)], None).is_none());
    assert!(model
        .predict_forest_flat(&inputs, &[0, 1, 2, 3], None)
        .is_none());
    let model = tree();
    assert_eq!(
        model.predict_forest_flat(&inputs, &roots, Some(&[0, 513, 1])),
        Some(vec![vec![], swap(1, 6, 513).concat(), vec![1, 1]])
    );
    assert!(model
        .predict_forest_flat(&inputs, &roots, Some(&[0, 3]))
        .is_none());
}

#[test]
fn train_on_long_positions_and_wrap_the_index_but_keep_the_length() {
    // The first row is a sentinel. Later rows are the low byte of the
    // index. A saturating increment alone cannot reproduce the wrap.
    let pattern = |n| {
        (0..n)
            .map(|i| vec![if i == 0 { 201 } else { i as u8 }])
            .collect::<Vec<_>>()
    };
    let lengths = [2, 257, 65537];
    let inputs = lengths.map(|_| g(7));
    let labels = lengths.map(pattern);
    let model = fit_graph(&inputs, &labels, 1, 0, 1, 1, 1, Some(&lengths))
        .unwrap()
        .remove(0);
    assert_eq!(model.decoder.transition[0].weights, [0, 0, 1]);
    let expected = pattern(70_000).concat();
    assert_eq!(model.predict_flat(&g(2), Some(70_000)).unwrap(), expected);
    let mut iter = model.stream(&g(2), Some(70_000)).unwrap();
    assert_eq!(iter.nth(254).unwrap().as_ref(), [254]);
    assert_eq!(iter.try_collect_flat().unwrap(), expected[255..]);
    assert_eq!(
        model
            .stream(&g(3), Some(usize::MAX))
            .unwrap()
            .last()
            .unwrap()
            .as_ref(),
        [254]
    );
    assert!(super::super::fit_graph(&inputs, &labels, 1, 0, 1, 1, 1).is_err());
}

#[test]
fn repeated_rows_at_different_positions_do_not_prove_a_cycle() {
    let mut model = graph();
    let step = &mut model.decoder.transition[0];
    step.weights = vec![0, 0, 1];
    step.bias = -5;
    let expected = (0..1025)
        .map(|i| (i as u8).saturating_sub(5))
        .collect::<Vec<_>>();
    let input = g(0);
    assert_eq!(
        model.predict_flat(&input, Some(1025)),
        Some(expected.clone())
    );
    assert_eq!(
        model
            .stream(&input, Some(1025))
            .unwrap()
            .map(|row| row.as_ref()[0])
            .collect::<Vec<_>>(),
        expected
    );
}

#[test]
fn constant_counts_dont_depend_on_the_label_byte_or_input_size() {
    for count in [0, 1, 513] {
        let model = fit_graph(
            &[g(4), g(2)],
            &[pulse(4, count), pulse(2, count)],
            1,
            0,
            1,
            1,
            1,
            None,
        )
        .unwrap()
        .remove(0);
        assert_eq!(
            model.count,
            Length {
                source: Source::Constant,
                scale: 0,
                bias: count as i64
            }
        );
        assert_eq!(
            model.predict_flat(&g(7), None),
            Some(pulse(7, count).concat())
        );
    }
}

#[test]
fn stress_deep_counted_tree_on_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(65536)
        .spawn(|| {
            let mut train = vec![leaf(1, 0), leaf(1, 0), leaf(1, 0)];
            train[2].children = vec![None, Some(1)];
            let model = fit_tree(
                &train,
                &[0, 2],
                &[vec![vec![3]], vec![vec![3]; 2]],
                2,
                1,
                None,
            )
            .unwrap()
            .remove(0);
            assert_eq!(model.count.source, Source::Nodes);
            let chain = (0usize..262144)
                .map(|i| Node {
                    payload: vec![0; 2],
                    children: vec![i.checked_sub(1), None],
                })
                .collect::<Vec<_>>();
            assert_eq!(model.predict_flat(&chain, None), Some(vec![3; chain.len()]));
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn reject_bad_shapes_horizons_and_counts_without_length_truncation() {
    let train = [g(4), g(4)];
    let labels = [pulse(4, 1), pulse(4, 257)];
    assert!(fit_graph(&train, &labels, 1, 0, 1, 1, 1, None)
        .unwrap()
        .is_empty());
    assert!(fit_graph(&train, &labels, 1, 0, 1, 1, 1, Some(&[1])).is_err());
    assert!(fit_graph(&train, &labels, 1, 0, 1, 1, 2, None).is_err());
    let mut model = tree();
    model.count.source = Source::Edges;
    assert!(!model.valid());
    assert!(model.stream(&[leaf(1, 2)], None).is_none());
    model.count.source = Source::Feature(2);
    assert!(model.stream(&[leaf(1, 2)], None).is_none());
    let mut net = graph();
    net.decoder.transition[0].weights.clear();
    assert!(net.stream(&train[0], Some(1)).is_none());
}
