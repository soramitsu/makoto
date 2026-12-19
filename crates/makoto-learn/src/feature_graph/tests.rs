use super::*;

fn chain(node: [u8; 2], first: [u8; 2], last: [u8; 2]) -> Graph {
    Graph {
        nodes: vec![node.to_vec(), vec![6, 9], vec![1, 3]],
        edges: vec![[0, 1], [1, 2]],
        edge_features: vec![first.to_vec(), last.to_vec()],
        root: 2,
    }
}

#[test]
fn signed_feature_projections_learned_from_root_labels() {
    let graphs = [
        chain([0, 0], [0, 0], [0, 0]),
        chain([21, 0], [0, 0], [0, 0]),
        chain([0, 31], [0, 0], [0, 0]),
        chain([0, 0], [37, 0], [0, 0]),
        chain([90, 0], [0, 45], [0, 0]),
        chain([10, 21], [0, 81], [27, 2]),
        chain([140, 110], [0, 15], [0, 60]),
        chain([15, 45], [200, 50], [0, 90]),
    ];
    let labels = [0, 21, 62, 74, 45, 52, 180, 165];
    let models = fit(&graphs, &labels, 2, 2, MAX_HOPS).unwrap();
    assert_eq!(models.len(), 2);
    assert_eq!(models[0].predict(&graphs[0]), models[0].predict(&graphs[1]));
    assert_eq!(
        models[1],
        Network {
            node_weights: vec![1, 2],
            edge_weights: vec![2, -1],
            layers: vec![PASS; 2],
        }
    );
    assert_eq!(models[1].predict(&chain([60, 2], [3, 9], [7, 4])), Some(71));
    assert_eq!(models, fit(&graphs, &labels, 2, 2, 2).unwrap());
}

#[test]
fn cycles_parallel_edges_and_signed_clipping_are_synchronous() {
    let mut graph = Graph {
        nodes: vec![vec![10], vec![3]],
        edges: vec![[0, 1], [0, 1], [1, 1], [1, 0]],
        edge_features: vec![vec![5, 0], vec![0, 90], vec![0, 1], vec![4, 0]],
        root: 1,
    };
    let mut model = Network {
        node_weights: vec![1],
        edge_weights: vec![1, -1],
        layers: vec![PASS],
    };
    // First round [7,17], second [21,28].
    assert_eq!(model.predict(&graph), Some(17));
    model.layers.push(PASS);
    assert_eq!(model.predict(&graph), Some(28));
    graph.edges.reverse();
    graph.edge_features.reverse();
    assert_eq!(model.predict(&graph), Some(28));
    // The same two vertices with the opposite naming.
    graph.nodes.reverse();
    graph.root = 0;
    for edge in graph.edges.iter_mut().flatten() {
        *edge = 1 - *edge;
    }
    assert_eq!(model.predict(&graph), Some(28));
}

#[test]
fn learns_a_signed_layer_with_nonzero_bias() {
    let examples = [
        (0, 0),
        (3, 1),
        (5, 19),
        (100, 10),
        (120, 60),
        (250, 12),
        (33, 190),
        (77, 77),
    ];
    let graphs: Vec<_> = examples
        .iter()
        .map(|&(sender, root)| Graph {
            nodes: vec![vec![sender], vec![root]],
            edges: vec![[0, 1]],
            edge_features: vec![],
            root: 1,
        })
        .collect();
    let labels =
        examples.map(|(sender, root)| (2 * i64::from(root) - i64::from(sender) + 13).clamp(0, 255));
    let models = fit(&graphs, &labels, 1, 0, 1).unwrap();
    assert_eq!(
        models[0].layers,
        [Layer {
            own: 2,
            incoming: -1,
            bias: 13
        }]
    );
    assert_eq!(models[0].node_weights, [1]);
}

#[test]
fn deeper_rows_and_edge_free_channels() {
    let chain = |x| {
        let mut g = Graph {
            nodes: vec![vec![0, 0]; MAX_HOPS + 1],
            edges: (0..MAX_HOPS).map(|i| [i, i + 1]).collect(),
            edge_features: vec![],
            root: MAX_HOPS,
        };
        g.nodes[0][1] = x;
        g
    };
    let graphs = [chain(0), chain(3), chain(255)];
    let model = fit(&graphs, &[0, 3, 255], 2, 0, MAX_HOPS)
        .unwrap()
        .pop()
        .unwrap();
    assert_eq!(model.layers.len(), MAX_HOPS);
    let mut unseen = chain(157);
    unseen.edge_features = vec![vec![]; MAX_HOPS];
    assert_eq!(model.predict(&unseen), Some(157));
}

#[test]
fn learns_sparse_weights_with_eight_channels_per_row() {
    let mut graphs = vec![];
    let mut labels = vec![];
    for i in 0..8 {
        for level in [0, 7, 21] {
            let mut node = vec![0; 8];
            node[i] = level;
            let mut edge = vec![0; 8];
            edge[5] = 1;
            graphs.push(Graph {
                nodes: vec![node, vec![0; 8]],
                edges: vec![[0, 1]],
                edge_features: vec![edge],
                root: 1,
            });
            labels.push(1 + if i == 2 { 2 * i64::from(level) } else { 0 });
            let mut node = vec![0; 8];
            node[2] = 18;
            let mut edge = vec![0; 8];
            edge[i] = level;
            graphs.push(Graph {
                nodes: vec![node, vec![0; 8]],
                edges: vec![[0, 1]],
                edge_features: vec![edge],
                root: 1,
            });
            labels.push(
                36 + match i {
                    5 => i64::from(level),
                    1 => -i64::from(level),
                    _ => 0,
                },
            );
        }
    }
    let models = fit(&graphs, &labels, 8, 8, 1).unwrap();
    assert_eq!(models[0].node_weights, [0, 0, 2, 0, 0, 0, 0, 0]);
    assert_eq!(models[0].edge_weights, [0, -1, 0, 0, 0, 1, 0, 0]);
    assert_eq!(models[0].layers, [PASS]);
}

#[test]
fn shape_and_parameter_limits_hold_before_prediction_or_fit() {
    let g = chain([1, 2], [3, 4], [5, 6]);
    let model = Network {
        node_weights: vec![1, 2],
        edge_weights: vec![2, -1],
        layers: vec![PASS; 2],
    };
    for (n, e, h) in [
        (0, 2, 1),
        (9, 2, 1),
        (2, 9, 1),
        (2, 2, 0),
        (2, 2, MAX_HOPS + 1),
    ] {
        assert!(fit(std::slice::from_ref(&g), &[0], n, e, h).is_err());
    }
    for labels in [vec![], vec![0, 0], vec![-1], vec![256]] {
        assert!(fit(std::slice::from_ref(&g), &labels, 2, 2, 1).is_err());
    }
    for bad in [
        Graph {
            nodes: vec![],
            ..g.clone()
        },
        Graph {
            nodes: vec![vec![1]; 3],
            ..g.clone()
        },
        Graph {
            root: 3,
            ..g.clone()
        },
        Graph {
            edges: vec![[0, 3], [1, 2]],
            ..g.clone()
        },
        Graph {
            edge_features: vec![vec![1, 2]],
            ..g.clone()
        },
        Graph {
            edge_features: vec![vec![1], vec![2, 4]],
            ..g.clone()
        },
        Graph {
            nodes: vec![vec![0, 0]; MAX_LEN + 1],
            ..g.clone()
        },
        Graph {
            edges: vec![[0, 0]; MAX_LEN + 1],
            edge_features: vec![vec![0, 0]; MAX_LEN + 1],
            ..g.clone()
        },
    ] {
        assert!(fit(std::slice::from_ref(&bad), &[0], 2, 2, 1).is_err());
        assert_eq!(model.predict(&bad), None);
    }
    for bad in [
        Network {
            node_weights: vec![i32::MAX, 1],
            ..model.clone()
        },
        Network {
            edge_weights: vec![i32::MIN, 0],
            ..model.clone()
        },
        Network {
            layers: vec![],
            ..model.clone()
        },
        Network {
            layers: vec![PASS; MAX_HOPS + 1],
            ..model.clone()
        },
        Network {
            layers: vec![Layer { bias: 256, ..PASS }],
            ..model.clone()
        },
    ] {
        assert_eq!(bad.predict(&g), None);
    }
}

#[test]
fn sparse_training_preserves_reachable_features_in_edge_order() {
    // The disconnected bulk of each graph cannot affect the two-hop root.
    // The edge into vertex 900 would need three hops.
    let graphs = (0..18)
        .map(|i| {
            let mut nodes = vec![vec![10, 0]; 1024];
            nodes[900] = if i % 2 == 0 { vec![0, i] } else { vec![i, 0] };
            Graph {
                nodes,
                root: 7,
                edges: vec![[0, 900], [56, 7], [900, 56], [7, 100], [900, 56]],
                edge_features: vec![vec![240], vec![2], vec![3], vec![200], vec![0]],
            }
        })
        .collect::<Vec<_>>();
    let labels = (0..18)
        .map(|i| 5 + if i % 2 == 0 { 4 * i } else { 2 * i })
        .collect::<Vec<_>>();
    let compact = graphs[0].neighborhood(2);
    assert_eq!(compact.nodes.len(), 3);
    assert_eq!(compact.edges, [[1, 0], [2, 1], [2, 1]]);
    assert_eq!(compact.edge_features, [vec![2], vec![3], vec![0]]);
    let model = fit(&graphs, &labels, 2, 1, 2).unwrap().pop().unwrap();
    for (graph, label) in graphs.iter().zip(labels) {
        assert_eq!(model.predict(graph), Some(label as u8));
        assert_eq!(model.predict(&graph.neighborhood(2)), Some(label as u8));
    }
}
