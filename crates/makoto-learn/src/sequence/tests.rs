use super::*;

fn graph(x: u8, y: u8, edges: &[[usize; 2]]) -> Graph {
    Graph {
        nodes: vec![vec![x], vec![y]],
        edges: edges.to_vec(),
        root: 0,
        edge_features: vec![],
    }
}

fn countdown(n: u8) -> Vec<Vec<u8>> {
    (1..=n).rev().map(|x| vec![x]).collect()
}

fn learned_graph() -> GraphModel {
    let examples = [
        graph(3, 7, &[]),
        graph(0, 4, &[[0, 1]]),
        graph(1, 3, &[[1, 0]]),
        graph(4, 2, &[[0, 1], [0, 1], [1, 1]]),
    ];
    fit_graph(&examples, &[0, 0, 3, 10].map(countdown), 1, 0, 1, 1, 1)
        .unwrap()
        .remove(0)
}

fn leaf(have: u8, want: u8) -> Node {
    Node {
        payload: vec![have.into(), want.into()],
        children: vec![None, None],
    }
}

fn transfer(n: u8, d: u8) -> Vec<Vec<u8>> {
    (0..n).map(|i| vec![n - i, d.saturating_add(i)]).collect()
}

fn learned_tree() -> TreeModel {
    let data = [(0, 2), (1, 8), (4, 1), (6, 250), (3, 10)];
    let nodes = data.map(|(n, d)| leaf(n, d));
    let labels = data.map(|(n, d)| transfer(n, d));
    fit_tree(&nodes, &[0, 1, 2, 3, 4], &labels, 2, 2)
        .unwrap()
        .remove(0)
}

#[test]
fn graph_emits_whole_sequences_including_empty_and_saturated_counts() {
    let model = learned_graph();
    assert_eq!(
        model.decoder.length,
        Head {
            weights: vec![1],
            bias: 0
        }
    );
    assert_eq!(
        model.decoder.initial,
        std::slice::from_ref(&model.decoder.length)
    );
    assert_eq!(
        model.decoder.transition,
        [Head {
            weights: vec![0, 1, 0],
            bias: -1
        }]
    );
    let mut single = graph(19, 0, &[[0, 0]]);
    single.nodes.pop();
    assert_eq!(model.predict(&single), Some(countdown(19)));
    single.edges.clear();
    assert_eq!(model.predict_flat(&single), Some(vec![]));
    let large = graph(141, 3, &[[0, 1], [1, 0], [0, 0]]);
    assert_eq!(model.predict(&large), Some(countdown(255)));
}

#[test]
fn tree_decoder_resets_per_root_and_clips_every_channel() {
    let model = learned_tree();
    let labels = [transfer(4, 254), transfer(0, 0), transfer(7, 21)];
    let roots = [0, 1, 4];
    let mut nodes = [
        leaf(4, 254),
        leaf(0, 9),
        leaf(1, 2),
        leaf(2, 5),
        leaf(4, 14),
    ];
    nodes[4].children = vec![Some(2), Some(3)];
    assert_eq!(
        model.predict_forest_flat(&nodes, &roots),
        Some(
            labels
                .iter()
                .map(|ys| ys.iter().flatten().copied().collect())
                .collect()
        )
    );
    assert_eq!(
        model.decoder.transition,
        [
            Head {
                weights: vec![0, 0, 1, 0, 0],
                bias: -1
            },
            Head {
                weights: vec![0, 0, 0, 1, 0],
                bias: 1
            }
        ]
    );
    assert_eq!(model.predict(&[leaf(255, 255)]), Some(transfer(255, 255)));
    assert_eq!(model.predict(&[leaf(16, 19)]), Some(transfer(16, 19)));
}

#[test]
fn position_and_cross_channel_feedback_are_learned() {
    // Position alone determines the third channel. The first two alternate.
    let pattern = |n: u8, d: u8| {
        (0..n)
            .map(|i| {
                let (a, b) = if i % 2 == 0 { (n, d) } else { (d, n) };
                vec![a, b, if i == 0 { 200 } else { i }]
            })
            .collect::<Vec<_>>()
    };
    let data = [(0, 0), (2, 18), (6, 5), (9, 21), (8, 11)];
    let labels = data.map(|(n, d)| pattern(n, d));
    let model = fit_tree(
        &data.map(|(n, d)| leaf(n, d)),
        &[0, 1, 2, 3, 4],
        &labels,
        2,
        3,
    )
    .unwrap()
    .remove(0);
    assert_eq!(model.decoder.transition[0].weights[3], 1);
    assert_eq!(model.decoder.transition[1].weights[2], 1);
    assert_eq!(model.decoder.transition[2].weights[5], 1);
    assert_eq!(model.predict(&[leaf(27, 30)]), Some(pattern(27, 30)));
}

#[test]
fn two_hops_distinguish_equal_one_hop_pools() {
    let chain = |x| graph(x, 3, &[[0, 1], [1, 1]]);
    let fork = |x| graph(x, 3, &[[0, 0], [0, 1]]);
    // The first two inputs pool to 6 after one hop. Only the first
    // admits a second hop from its receivers.
    let sink = graph(3, 3, &[[0, 1], [0, 1]]);
    let inputs = [chain(3), sink, chain(1), fork(4), graph(0, 0, &[])];
    let labels = [6, 0, 4, 8, 0].map(countdown);
    assert!(fit_graph(&inputs, &labels, 1, 0, 1, 1, 1)
        .unwrap()
        .is_empty());
    let model = fit_graph(&inputs, &labels, 1, 0, 2, 1, 1)
        .unwrap()
        .remove(0);
    assert_eq!(model.network.layers.len(), 2);
    assert_eq!(model.predict(&chain(7)), Some(countdown(10)));
    assert_eq!(
        model.predict(&graph(3, 2, &[[0, 0], [0, 0]])),
        Some(countdown(12))
    );
}

#[test]
fn weighted_messages_change_the_length_and_context() {
    let weighted = |x, e| {
        let mut g = graph(x, 0, &[[0, 1]]);
        g.edge_features = vec![vec![e]];
        g
    };
    let inputs = [
        weighted(3, 1),
        weighted(3, 5),
        weighted(7, 2),
        weighted(0, 0),
    ];
    let model = fit_graph(&inputs, &[4, 8, 9, 0].map(countdown), 1, 1, 1, 1, 1)
        .unwrap()
        .remove(0);
    assert_eq!(model.network.edge_weights, [vec![1]]);
    assert_eq!(model.predict(&weighted(9, 19)), Some(countdown(28)));
}

#[test]
fn sparse_three_term_transition_and_signed_length() {
    let generate = |(a, b): (u8, u8)| {
        let n = a.saturating_sub(b);
        let mut row = 1u8;
        let mut out = vec![];
        for _ in 0..n {
            out.push(vec![row]);
            row = row.saturating_add(a).saturating_add(b);
        }
        out
    };
    let data = [(0, 0), (5, 2), (6, 2), (5, 1), (10, 4)];
    let labels = data.map(generate);
    let model = fit_tree(
        &data.map(|(n, d)| leaf(n, d)),
        &[0, 1, 2, 3, 4],
        &labels,
        2,
        1,
    )
    .unwrap()
    .remove(0);
    assert_eq!(
        model.decoder.length,
        Head {
            weights: vec![1, -1],
            bias: 0
        }
    );
    assert_eq!(model.predict(&[leaf(30, 9)]), Some(generate((30, 9))));
    assert_eq!(model.predict(&[leaf(1, 6)]), Some(vec![]));
}

#[test]
fn one_byte_error_can_be_better_than_drifting_predictions() {
    let g = graph(4, 0, &[[0, 1]]);
    let mut wrong = countdown(4);
    wrong[1][0] += 1;
    let labels = [countdown(4), wrong, countdown(6)];
    let inputs = [g.clone(), g, graph(6, 0, &[[0, 1]])];
    let model = fit_graph(&inputs, &labels, 1, 0, 1, 1, 1)
        .unwrap()
        .remove(0);
    let mut max_error = 0;
    for (g, rows) in inputs.iter().zip(labels) {
        let predicted = model.predict_flat(g).unwrap();
        assert_eq!(predicted.len(), rows.len());
        for (y, p) in rows.iter().zip(predicted) {
            max_error = max_error.max(y[0].abs_diff(p));
        }
    }
    assert_eq!(max_error, 1);
}

#[test]
fn all_empty_and_inconsistent_lengths_are_distinct() {
    let pair = [leaf(0, 3), leaf(0, 3)];
    let labels = [vec![], vec![]];
    let model = fit_tree(&pair, &[0, 1], &labels, 1, 8).unwrap().remove(0);
    assert_eq!(model.predict(&[leaf(20, 90)]), Some(vec![]));
    let inconsistent = [vec![], countdown(1)];
    assert!(fit_tree(&pair, &[0, 1], &inconsistent, 1, 1)
        .unwrap()
        .is_empty());
}

#[test]
fn reject_invalid_sequences_and_topologies() {
    let g = graph(1, 2, &[[0, 1]]);
    for bad in [vec![vec![0]; 256], vec![vec![]], vec![vec![1, 2]]] {
        assert!(fit_graph(std::slice::from_ref(&g), &[bad], 1, 0, 1, 1, 1).is_err());
    }
    let empty = [vec![]];
    assert!(fit_graph(&[graph(3, 8, &[[0, 2]])], &empty, 1, 0, 1, 1, 1).is_err());
    assert!(fit_graph(&[g], &empty, 1, 0, 0, 1, 1).is_err());
    let model = learned_tree();
    assert!(model.predict(&[]).is_none());
    let mut nodes = [leaf(1, 2), leaf(4, 4)];
    assert!(model.predict(&nodes).is_none());
    nodes[1].children = vec![Some(0), Some(0)];
    assert!(model.predict(&nodes).is_none());
    nodes[1].children = vec![Some(0), None];
    assert!(model.predict_forest_flat(&nodes, &[0, 1]).is_none());
    assert!(fit_tree(&nodes, &[0, 1], &[vec![], vec![]], 1, 1).is_err());
    assert!(model.predict(&nodes).is_some());
}

#[test]
fn invalid_model_dimensions_and_weights_return_none() {
    let g = graph(1, 2, &[]);
    let mut model = learned_graph();
    let valid = model.decoder.clone();
    model.decoder.length.weights.clear();
    assert_eq!(model.predict(&g), None);
    model.decoder = valid.clone();
    model.decoder.transition[0].bias = i32::MIN;
    assert_eq!(model.predict(&g), None);
    model.decoder = valid.clone();
    model.decoder.initial[0].weights[0] = i32::MAX;
    assert_eq!(model.predict(&g), None);
    model.decoder = valid.clone();
    model.network.bias[0] = 1;
    assert_eq!(model.predict(&g), None);
    assert_eq!(valid.predict_flat(&[4, 2]), None);
    assert_eq!(valid.predict_flat(&[4]), Some(vec![4, 3, 2, 1]));
}

#[test]
fn deep_tree_generation_has_no_recursive_stack_growth() {
    std::thread::Builder::new()
        .stack_size(65_536)
        .spawn(|| {
            let model = learned_tree();
            let nodes = (0usize..100_000)
                .map(|i| Node {
                    payload: vec![1, 0],
                    children: vec![i.checked_sub(1), None],
                })
                .collect::<Vec<_>>();
            assert_eq!(model.predict(&nodes), Some(transfer(255, 0)));
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn signed_payloads_preserve_per_node_clipping() {
    let model = learned_tree();
    // An early negative value clips at zero before adding its parent.
    // A large value clips to 255 before subtracting at the parent.
    let nodes = [
        Node {
            payload: vec![-30, 400],
            children: vec![None, None],
        },
        Node {
            payload: vec![10, -200],
            children: vec![None, Some(0)],
        },
    ];
    assert_eq!(model.predict(&nodes), Some(transfer(10, 55)));
}

#[test]
fn direct_indexing_matches_repeated_clipping_for_all_step_signs() {
    let mut decoder = learned_tree().decoder;
    assert!(decoder.indexable());
    for step in [-255, -23, -1, 0, 1, 23, 255] {
        decoder.transition[0].bias = step;
        decoder.transition[1].bias = -step;
        for seed in 0..=255 {
            let mut expected = Vec::new();
            let (mut x, mut y) = (i32::from(seed), i32::from(255 - seed));
            for _ in 0..seed {
                expected.extend([x as u8, y as u8]);
                x = (x + step).clamp(0, 255);
                y = (y - step).clamp(0, 255);
            }
            assert_eq!(decoder.predict_flat(&[seed, 255 - seed]), Some(expected));
        }
    }
    for i in [0, 1, 3, 4] {
        decoder.transition[0].weights[i] = 1;
        assert!(!decoder.indexable());
        decoder.transition[0].weights[i] = 0;
    }
}

#[test]
fn sparse_feedback_matches_dense_dot_products_without_early_clipping() {
    for channels in 1..=8 {
        let mut decoder = Decoder {
            length: Head {
                weights: vec![1, 0],
                bias: 0,
            },
            initial: (0..channels)
                .map(|c| Head {
                    weights: vec![1, -1],
                    bias: 17 * c as i32,
                })
                .collect(),
            transition: (0..channels)
                .map(|c| {
                    let mut weights = vec![0; channels + 3];
                    weights[0] = -1;
                    weights[1] = 1;
                    weights[2 + (c + 1) % channels] = if c % 2 == 0 { 1 } else { -2 };
                    weights[channels + 2] = if c % 3 == 0 { 1 } else { -1 };
                    Head { weights, bias: 51 }
                })
                .collect(),
        };
        for dense in [false, true] {
            if dense && channels > 1 {
                decoder.transition[0].weights[2] = 1;
            }
            for context in [[7, 201], [8, 2], [32, 16], [255, 45]] {
                let n = usize::from(context[0]);
                let mut row = decoder
                    .initial
                    .iter()
                    .map(|h| h.value(&context))
                    .collect::<Vec<_>>();
                let mut expected = row.clone();
                for i in 1..n {
                    let mut x = context.to_vec();
                    x.extend(row);
                    x.push(i as u8);
                    row = decoder.transition.iter().map(|h| h.value(&x)).collect();
                    expected.extend(&row);
                }
                assert_eq!(decoder.predict_flat(&context), Some(expected));
            }
        }
    }
}

#[test]
fn single_leaf_fast_path_respects_arbitrary_valid_projection() {
    let mut model = learned_tree();
    model.network.payload = vec![vec![-1, 1], vec![2, -2]];
    model.network.bias = vec![10, -5];
    let node = leaf(4, 7);
    assert_eq!(
        model.predict(std::slice::from_ref(&node)),
        Some(transfer(13, 0))
    );
    assert_eq!(
        model.predict_forest_flat(&[node], &[0]),
        Some(vec![transfer(13, 0).concat()])
    );
}
