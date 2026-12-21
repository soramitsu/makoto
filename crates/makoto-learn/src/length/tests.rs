use super::*;

fn pair(x: u8, y: u8) -> Graph {
    Graph {
        nodes: vec![vec![x], vec![y]],
        edges: vec![[0, 1]],
        edge_features: vec![],
        root: 0,
    }
}

fn node(x: i64, left: Option<usize>, right: Option<usize>) -> Node {
    Node {
        payload: vec![x],
        children: vec![left, right],
    }
}

#[test]
fn graph_filter_keeps_messages_from_silent_senders() {
    let graphs = [pair(1, 4), pair(3, 5), pair(8, 6), pair(6, 3)];
    let labels = [vec![], vec![vec![3]], vec![vec![0], vec![8]], vec![vec![0]]];
    for width in 1..=4 {
        let model = fit_graph(&graphs, &labels, 1, 0, 2, width, 1)
            .unwrap()
            .remove(0);
        assert_eq!(
            model.gate,
            Gate {
                feature: 0,
                threshold: 5,
                below: 0,
                above: 1
            }
        );
        assert_eq!(model.predict_flat(&pair(4, 9)).unwrap(), [4]);
        assert!(model.predict_flat(&pair(0, 4)).unwrap().is_empty());
        let mut big = pair(210, 42);
        big.edges.push([0, 1]);
        assert_eq!(model.predict(&big).unwrap(), [vec![0], vec![255]]);
    }
}

#[test]
fn graph_expansion_repeats_multichannel_rows_in_vertex_order() {
    let graph = |a, b| Graph {
        nodes: vec![vec![a, 1], vec![b, 2]],
        edges: vec![],
        edge_features: vec![],
        root: 0,
    };
    let graphs = [graph(1, 2), graph(4, 5), graph(7, 8), graph(8, 2)];
    let labels: Vec<Vec<Vec<u8>>> = graphs
        .iter()
        .map(|g| {
            g.nodes
                .iter()
                .flat_map(|row| std::iter::repeat_n(row.clone(), if row[0] >= 5 { 3 } else { 1 }))
                .collect()
        })
        .collect();
    let model = fit_graph(&graphs, &labels, 2, 0, 1, 2, 2)
        .unwrap()
        .remove(0);
    assert_eq!(
        model.gate,
        Gate {
            feature: 0,
            threshold: 5,
            below: 1,
            above: 3
        }
    );
    let heldout = graph(33, 4);
    assert_eq!(
        model.predict_flat(&heldout).unwrap(),
        [33, 1, 33, 1, 33, 1, 4, 2]
    );
    assert_eq!(
        model.predict(&heldout).unwrap(),
        [vec![33, 1], vec![33, 1], vec![33, 1], vec![4, 2]]
    );
}

#[test]
fn gated_graph_supports_edge_features_and_unobserved_intermediate_nodes() {
    let chain = |a: u8, b: u8| Graph {
        nodes: vec![vec![a, 0], vec![0, 0], vec![0, b]],
        edges: vec![[0, 1], [1, 2]],
        edge_features: vec![vec![2], vec![1]],
        root: 0,
    };
    let graphs = [
        chain(30, 4),
        chain(0, 5),
        chain(10, 5),
        chain(20, 5),
        chain(80, 5),
    ];
    let labels = [
        vec![],
        vec![vec![3]],
        vec![vec![13]],
        vec![vec![23]],
        vec![vec![83]],
    ];
    let models = fit_graph(&graphs, &labels, 2, 1, 2, 1, 1).unwrap();
    let model = models.last().unwrap();
    assert_eq!(model.gate.feature, 1);
    assert_eq!(model.network.layers.len(), 2);
    assert_eq!(model.predict_flat(&chain(19, 6)).unwrap(), [22]);
}

#[test]
fn a_tree_parent_still_sees_omitted_children() {
    let nodes = [
        node(4, None, None),
        node(5, None, None),
        node(3, None, None),
        node(7, Some(2), None),
        node(10, None, None),
        node(6, None, Some(4)),
    ];
    let labels = [
        vec![],
        vec![vec![5]],
        vec![vec![10]],
        vec![vec![10], vec![16]],
    ];
    for width in 1..=4 {
        let model = fit_tree(&nodes, &[0, 1, 3, 5], &labels, width, 1).unwrap();
        assert_eq!(
            model.gate,
            Gate {
                feature: 0,
                threshold: 5,
                below: 0,
                above: 1
            }
        );
        let heldout = [
            node(4, None, None),
            node(9, None, None),
            node(245, Some(0), Some(1)),
        ];
        assert_eq!(model.predict_flat(&heldout).unwrap(), [9, 255]);
        assert!(model.predict_flat(&[node(4, None, None)]).unwrap().is_empty());
    }
}

#[test]
fn tree_expansion_uses_a_signed_gate_and_preserves_the_payload() {
    let point = |score, flag, left| Node {
        payload: vec![score, flag],
        children: vec![left],
    };
    let nodes = [
        point(1, -3, None),
        point(10, -2, None),
        point(8, -4, None),
        point(6, -1, Some(2)),
        point(3, -3, None),
        point(17, -4, Some(4)),
    ];
    let labels = [
        vec![vec![1]; 4],
        vec![],
        vec![vec![8]; 4],
        [vec![vec![3]; 4], vec![vec![17]; 4]].concat(),
    ];
    let model = fit_tree(&nodes, &[0, 1, 3, 5], &labels, 1, 1).unwrap();
    assert_eq!(
        model.gate,
        Gate {
            feature: 1,
            threshold: -2,
            below: 4,
            above: 0
        }
    );
    let heldout = [
        point(200, -4, None),
        point(19, -6, Some(0)),
        point(1, 0, Some(1)),
    ];
    assert_eq!(
        model.predict_flat(&heldout).unwrap(),
        [200, 200, 200, 200, 19, 19, 19, 19]
    );
}

#[test]
fn all_empty_observations_learn_zero_copies_at_declared_width() {
    let mut model = fit_graph(&[pair(1, 2)], &[vec![]], 1, 0, 1, 1, 8)
        .unwrap()
        .remove(0);
    assert_eq!(model.gate.below, 0);
    assert_eq!(model.gate.above, 0);
    assert_eq!(model.network.readout.len(), 8);
    assert!(model.predict(&pair(3, 255)).unwrap().is_empty());
    model.gate.feature = 1;
    assert!(model.predict(&pair(3, 255)).is_none());
    let nodes = [node(17, None, None)];
    let mut tree = fit_tree(&nodes, &[0], &[vec![]], 1, 8).unwrap();
    assert_eq!(tree.network.output_bias.len(), 8);
    assert!(tree.predict(&nodes).unwrap().is_empty());
    assert!(tree.predict(&[node(17, Some(0), None)]).is_none());
    assert!(tree.predict(&[node(i64::MAX, None, None)]).is_none());
    tree.gate.below = 5;
    assert!(tree.predict(&nodes).is_none());
}

#[test]
fn bad_shapes_and_impossible_lengths_fail_closed() {
    let graphs = [pair(2, 2)];
    assert!(fit_graph(&graphs, &[vec![vec![2]]], 1, 0, 1, 1, 1).is_err());
    assert!(fit_graph(&graphs, &[vec![vec![2]; 9]], 1, 0, 1, 1, 1).is_err());
    assert!(fit_graph(&graphs, &[vec![vec![2]; 2]], 1, 0, 1, 1, 2).is_err());
    assert!(fit_graph(&graphs, &[], 1, 0, 1, 1, 1).is_err());
    assert!(fit_graph(&[], &[], 1, 0, 1, 1, 1).is_err());
    assert!(fit_graph(&graphs, &[vec![]], 1, 0, 1, 1, 0).is_err());
    assert!(fit_graph(&graphs, &[vec![]], 1, 0, 1, 1, 9).is_err());
    assert!(fit_graph(&graphs, &[vec![]], 1, 0, 1, 0, 1).is_err());
    assert!(fit_graph(&graphs, &[vec![]], 1, 0, 0, 1, 1).is_err());
    let nodes = [node(0, None, None), node(0, Some(0), None)];
    assert!(fit_tree(&nodes, &[1], &[vec![vec![1]]], 1, 1).is_err());
    assert!(fit_tree(&nodes, &[1], &[vec![vec![1]; 9]], 1, 1).is_err());
    assert!(fit_tree(&nodes, &[1], &[vec![vec![1]; 2]], 1, 2).is_err());
    for roots in [&[][..], &[0], &[0, 1], &[1, 1], &[1, 0], &[usize::MAX, 1]] {
        assert!(fit_tree(&nodes, roots, &vec![vec![]; roots.len()], 1, 1).is_err());
    }
    assert!(fit_tree(&nodes, &[1], &[vec![]], 0, 1).is_err());
    assert!(fit_tree(&[node(i64::MAX, None, None)], &[0], &[vec![]], 1, 1).is_err());
    assert!(fit_tree(&[node(1, Some(1), None)], &[0], &[vec![]], 1, 1).is_err());
}

// Check every gate on short labelled sequences against a brute-force
// enumeration of every distinct threshold and both repetition counts.
#[test]
fn split_intersection_matches_brute_force_with_ties() {
    let rows = [[3, -1, 3], [0, -1, 1]];
    for y0 in 0..=12 {
        for y1 in 0..=12 {
            let ys = [vec![vec![0]; y0], vec![vec![0]; y1]];
            let got = candidates(&[3, 3], &ys, 1, 1, |i, j, _| rows[i][j]);
            let valid = |gate: Gate| {
                rows.iter()
                    .zip(&ys)
                    .all(|(xs, y)| xs.iter().map(|&x| gate.count(x)).sum::<usize>() == y.len())
            };
            let expected = (-1..=4).any(|threshold| {
                (0..=4).any(|below| {
                    (0..=4).any(|above| {
                        valid(Gate {
                            feature: 0,
                            below,
                            above,
                            threshold,
                        })
                    })
                })
            });
            assert_eq!(got.is_ok(), expected);
            if let Ok(gates) = got {
                assert!(gates.into_iter().all(valid));
            }
        }
    }
}

#[test]
fn optimized_projection_agrees_with_dense_propagation() {
    use hidden_graph::{Layer, MultiNetwork, Scope};
    let eye = |n: usize, m: usize| {
        (0..n)
            .map(|i| (0..m).map(|j| i32::from(i == j)).collect::<Vec<_>>())
            .collect::<Vec<_>>()
    };
    for width in 1..=4 {
        for fields in [1, 3, 6] {
            let graph = Graph {
                nodes: vec![
                    vec![153; fields],
                    vec![3; fields],
                    vec![91; fields],
                    vec![4; fields],
                ],
                edges: vec![[0, 0], [0, 1], [0, 1], [2, 1], [2, 2]],
                edge_features: vec![vec![9]; 5],
                root: 0,
            };
            let mut model = GraphModel {
                gate: Gate {
                    feature: 0,
                    threshold: 5,
                    below: 1,
                    above: 2,
                },
                network: MultiNetwork {
                    node_weights: eye(width, fields),
                    edge_weights: vec![vec![0]; width],
                    layers: vec![Layer {
                        own: vec![vec![0; width]; width],
                        incoming: eye(width, width),
                        bias: vec![0; width],
                    }],
                    readout: eye(width, width),
                    bias: vec![0; width],
                },
            };
            let check = |model: &GraphModel| {
                let all = model.network.predict(&graph, Scope::Nodes).unwrap();
                let expected = [
                    all[0].clone(),
                    all[0].clone(),
                    all[1].clone(),
                    all[2].clone(),
                    all[2].clone(),
                    all[3].clone(),
                ];
                assert_eq!(model.predict(&graph).unwrap(), expected);
            };
            check(&model);
            // Extra channels in a rectangular readout must remain zero.
            model.network.readout = eye(8, width);
            model.network.bias = vec![0; 8];
            check(&model);
            model.network.readout = eye(1, width);
            model.network.bias = vec![-5];
            check(&model);
            // A single changed coefficient invalidates the direct sum.
            let base = model.clone();
            for change in [0, 1, 2, 3, 4] {
                let mut m = base.clone();
                match change {
                    0 => m.network.layers[0].own[0][0] = 1,
                    1 => m.network.layers[0].bias[0] = 7,
                    2 => m.network.layers[0].incoming[0][0] = 0,
                    3 => m.network.node_weights[0][0] = 2,
                    _ => m.network.edge_weights[0][0] = -1,
                }
                check(&m);
            }
        }
    }
}

#[test]
fn silent_graph_still_checks_shape_edges_and_coefficients() {
    let graph = pair(1, 2);
    let mut model = fit_graph(std::slice::from_ref(&graph), &[vec![]], 1, 0, 1, 1, 1)
        .unwrap()
        .remove(0);
    let mut invalid = graph.clone();
    invalid.nodes[0].clear();
    assert!(model.predict(&invalid).is_none());
    let mut invalid = graph.clone();
    invalid.edges.push([2, 0]);
    assert!(model.predict(&invalid).is_none());
    model.network.readout[0][0] = 3;
    assert!(model.predict(&graph).is_none());
}
