use super::*;

fn chain(source: [u8; 2], first: [u8; 2], last: [u8; 2]) -> Graph {
    Graph {
        nodes: vec![source.to_vec(), vec![1, 2], vec![4, 2]],
        edges: vec![[0, 1], [1, 2]],
        edge_features: vec![first.to_vec(), last.to_vec()],
        root: 2,
    }
}

fn difference() -> Network {
    let id = vec![vec![1, 0], vec![0, 1]];
    let layer = Layer {
        own: vec![vec![0, 0]; 2],
        incoming: id.clone(),
        bias: vec![0, 0],
    };
    Network {
        node_weights: id.clone(),
        edge_weights: id,
        layers: vec![layer; 2],
        readout: vec![1, -1],
        bias: 0,
    }
}

#[test]
fn fits_two_independently_clipped_channels_from_root_labels() {
    let graphs = [
        chain([0, 0], [0, 0], [0, 0]),
        chain([3, 1], [0, 0], [0, 0]),
        chain([3, 0], [0, 0], [0, 0]),
        chain([0, 10], [5, 0], [0, 0]),
        chain([1, 12], [3, 0], [10, 0]),
        chain([250, 130], [30, 10], [15, 15]),
        chain([230, 110], [30, 10], [15, 15]),
        chain([17, 230], [100, 10], [13, 105]),
    ];
    let labels = [0, 2, 3, 0, 2, 100, 120, 0];
    let models = fit(&graphs, &labels, 2, 2, MAX_HOPS, 2).unwrap();
    assert_eq!(models.len(), 2);
    assert_eq!(models[1], difference());
    assert_eq!(models, fit(&graphs, &labels, 2, 2, 2, 2).unwrap());
    for (g, y) in graphs.iter().zip(labels) {
        assert_eq!(models[1].predict(g), Some(y as u8));
    }
    // A negative difference at the intermediate vertex becomes positive.
    let holdout = chain([4, 40], [1, 7], [60, 12]);
    assert_eq!(models[1].predict(&holdout), Some(6));
    for width in 3..=MAX_WIDTH {
        let models = fit(&graphs, &labels, 2, 2, 2, width).unwrap();
        assert_eq!(models[1].readout.len(), width);
        assert_eq!(models[1].predict(&holdout), Some(6));
    }
}

#[test]
fn signed_matrices_mix_previous_and_incoming_vectors_synchronously() {
    let mut graph = Graph {
        nodes: vec![vec![7, 3], vec![2, 8]],
        edges: vec![[0, 1], [0, 1], [1, 0], [1, 1]],
        edge_features: vec![vec![5, 7], vec![0, 40], vec![1, 2], vec![3, 4]],
        root: 1,
    };
    let mut net = difference();
    net.node_weights = vec![vec![2, -1], vec![1, 1]];
    net.edge_weights = vec![vec![1, -1], vec![1, 0]];
    net.layers[0] = Layer {
        own: vec![vec![0, 1], vec![1, 0]],
        incoming: vec![vec![-1, 1], vec![1, 0]],
        bias: vec![3, -4],
    };
    // Starting states [11,10] and [0,10]. Receiver 0 gets [0,11],
    // receiver 1 gets [9,15] + [0,10] + [0,13]. First updates are
    // [24,7] and [42,5]. The second sum at 1 is [22,12]+[0,7]+[41,8].
    assert_eq!(net.predict(&graph), Some(36));
    graph.edges.reverse();
    graph.edge_features.reverse();
    assert_eq!(net.predict(&graph), Some(36));
    net.bias = 240;
    assert_eq!(net.predict(&graph), Some(255));
    graph.edges.clear();
    graph.edge_features.clear();
    assert_eq!(net.predict(&graph), Some(240));
}

#[test]
fn clipping_before_matrix_multiplication_would_lose_large_cancellations() {
    let graph = Graph {
        nodes: vec![vec![255, 255], vec![255, 252]],
        edges: (0..4096).map(|j| [usize::from(j == 0), 0]).collect(),
        edge_features: vec![],
        root: 0,
    };
    let mut net = difference();
    net.edge_weights = vec![vec![]; 2];
    net.layers.truncate(1);
    net.layers[0].incoming = vec![vec![2, -2], vec![0, 0]];
    assert_eq!(net.predict(&graph), Some(6));
}

#[test]
fn all_four_channels_contribute_to_the_learned_signed_readout() {
    let rows = [
        [0, 0, 0, 0],
        [1, 0, 0, 0],
        [0, 1, 0, 0],
        [0, 0, 1, 0],
        [0, 0, 0, 1],
        [15, 3, 2, 4],
        [0, 255, 1, 3],
        [13, 7, 255, 2],
    ];
    let graph = |x: &[u8; 4]| Graph {
        nodes: vec![x.to_vec()],
        edges: vec![[0, 0]],
        edge_features: vec![],
        root: 0,
    };
    let labels = [13, 14, 12, 15, 11, 21, 0, 255];
    let graphs = rows.map(|x| graph(&x));
    let models = fit(&graphs, &labels, 4, 0, 1, 4).unwrap();
    assert_eq!(models[0].readout, [1, -1, 2, -2]);
    assert_eq!(models[0].bias, 13);
    assert_eq!(models[0].predict(&graph(&[4, 2, 12, 1])), Some(37));
}

#[test]
fn eight_hops_recover_both_distances_from_one_scalar_channel() {
    let graph = |x, y| {
        let mut g = Graph {
            nodes: vec![vec![0]; 1024],
            edges: (0..8).map(|i| [i, i + 1]).collect(),
            edge_features: vec![],
            root: 8,
        };
        g.nodes[0][0] = x;
        g.nodes[1][0] = y;
        g.edges.extend((9..1024).map(|i| [i, i]));
        g
    };
    let graphs = [
        graph(0, 0),
        graph(12, 0),
        graph(12, 4),
        graph(0, 5),
        graph(1, 1),
        graph(200, 250),
    ];
    let models = fit(&graphs, &[0, 12, 16, 5, 2, 255], 1, 0, 8, 2).unwrap();
    assert_eq!(models.len(), MAX_HOPS);
    assert_eq!(models[7].readout, [1, 1]);
    assert_eq!(models[7].layers[5].own[1][0], 1);
    let mut held_out = graph(19, 71);
    held_out.edge_features = vec![vec![]; held_out.edges.len()];
    assert_eq!(models[7].predict(&held_out), Some(90));
}

#[test]
fn refinement_learns_an_off_diagonal_connection_before_clipping() {
    let graph = |a, b| Graph {
        nodes: vec![vec![a, 0], vec![0, b], vec![0, 0]],
        edges: vec![[0, 2], [1, 2]],
        edge_features: vec![],
        root: 2,
    };
    let (graphs, labels): (Vec<_>, Vec<_>) = [0, 10, 30, 120, 200, 251]
        .into_iter()
        .flat_map(|a| {
            [0, 10, 80, 170, 235, 255]
                .into_iter()
                .map(move |b| (graph(a, b), i64::from(a.min(255 - b))))
        })
        .unzip();
    let model = fit(&graphs, &labels, 2, 0, 1, 2).unwrap().pop().unwrap();
    // Saturating a+b before subtracting b produces min(a,255-b).
    assert_eq!(model.layers[0].incoming[0][1], 1, "{model:?}");
    assert_eq!(model.readout, [1, -1]);
    assert_eq!(model.predict(&graph(200, 100)), Some(155));
}

#[test]
fn dimensions_weights_biases_and_graph_indices_are_checked() {
    let g = chain([3, 1], [0, 1], [0, 0]);
    let net = difference();
    let invalid: [fn(&mut Network); 12] = [
        |m| m.layers.clear(),
        |m| m.layers.resize(9, m.layers[0].clone()),
        |m| m.layers[0].own[1].clear(),
        |m| m.layers[0].incoming[0][0] = 3,
        |m| m.layers[1].bias[0] = -256,
        |m| m.node_weights[1].push(0),
        |m| m.edge_weights[0][0] = i32::MIN,
        |m| m.node_weights.clear(),
        |m| m.edge_weights.clear(),
        |m| m.readout.clear(),
        |m| m.readout[1] = i32::MAX,
        |m| m.bias = 256,
    ];
    for mutate in invalid {
        let mut m = net.clone();
        mutate(&mut m);
        assert!(!m.valid());
        assert_eq!(m.predict(&g), None);
    }
    let invalid_graphs: [fn(&mut Graph); 7] = [
        |g| g.root = 3,
        |g| g.nodes.clear(),
        |g| g.nodes[2].clear(),
        |g| g.edges[0][1] = 3,
        |g| g.edge_features.clear(),
        |g| g.edge_features[0].clear(),
        |g| g.nodes.resize(4097, vec![0, 0]),
    ];
    for mutate in invalid_graphs {
        let mut bad = g.clone();
        mutate(&mut bad);
        assert_eq!(net.predict(&bad), None);
        assert!(fit(&[bad], &[0], 2, 2, 2, 2).is_err());
    }
    let xs = std::slice::from_ref(&g);
    for (n, e, h, w) in [
        (2, 2, 1, 1),
        (2, 2, 1, 5),
        (2, 2, 9, 2),
        (2, 2, 0, 2),
        (0, 2, 1, 2),
        (9, 2, 1, 2),
        (2, 9, 1, 2),
    ] {
        assert!(fit(xs, &[0], n, e, h, w).is_err());
    }
    for labels in [vec![], vec![0, 0], vec![-1], vec![256]] {
        assert!(fit(xs, &labels, 2, 2, 2, 2).is_err());
    }
    assert!(fit(&[], &[], 2, 2, 2, 2).is_err());
}

#[test]
fn wide_inputs_use_channels_outside_the_initial_projections_and_refit_all_rows() {
    // The first two node and edge coordinates are always zero. A width-two
    // network must learn to select features outside its identity seed.
    let graph = |a, b| {
        let mut sender = vec![0; MAX_CHANNELS];
        sender[7] = a;
        let mut offset = vec![0; MAX_CHANNELS];
        offset[5] = b;
        Graph {
            nodes: vec![sender, vec![0; MAX_CHANNELS]],
            edges: vec![[0, 1]],
            edge_features: vec![offset],
            root: 1,
        }
    };
    let (graphs, labels): (Vec<_>, Vec<_>) = (0..17u8)
        .flat_map(|i| {
            (0..15u8).map(move |j| {
                (
                    graph(i * 9, j * 4),
                    i64::from((i * 9).saturating_add(j * 8)),
                )
            })
        })
        .collect();
    let model = fit(&graphs, &labels, 8, 8, 1, 2).unwrap().pop().unwrap();
    for (row, &y) in graphs.iter().zip(&labels) {
        assert_eq!(model.predict(row), Some(y as u8), "{model:?}");
    }
    assert_eq!(model.predict(&graph(25, 57)), Some(139));
    assert_eq!(model.predict(&graph(223, 39)), Some(255));
}

#[test]
fn shared_heads_read_vertices_and_root_in_order() {
    let mut g = chain([240, 220], [30, 5], [20, 2]);
    g.edges.extend([[1, 2], [2, 2], [2, 0]]);
    g.edge_features.extend([vec![0, 0], vec![1, 4], vec![3, 9]]);
    let net = difference();
    let model = MultiNetwork {
        node_weights: net.node_weights,
        edge_weights: net.edge_weights,
        layers: net.layers,
        readout: vec![vec![1, 0], vec![0, 1], vec![1, -1]],
        bias: vec![0, 0, 7],
    };
    let rows = model.predict(&g, Scope::Nodes).unwrap();
    for (i, row) in rows.iter().enumerate() {
        g.root = i;
        assert_eq!(model.predict(&g, Scope::Root), Some(vec![row.clone()]));
        assert_eq!(
            row[2],
            (i32::from(row[0]) - i32::from(row[1]) + 7).clamp(0, 255) as u8
        );
        assert_eq!(model.predict(&g, Scope::Nodes).unwrap(), rows);
    }
    assert_eq!(rows[2], vec![255, 255, 7]);
}

#[test]
fn fits_joint_two_round_readouts_with_variable_vertex_counts() {
    let mut graphs = vec![];
    let mut labels = vec![];
    for i in 0..32 {
        let a = (i * 47 % 256) as u8;
        let b = (i * 13 % 256) as u8;
        let mut g = chain([a, b], [7, 1], [9, 2]);
        let mut ys = vec![
            vec![0, 0],
            vec![7, 1],
            vec![a.saturating_add(16), b.saturating_add(3)],
        ];
        if i % 2 == 1 {
            g.nodes.push(vec![22, 11]);
            ys.push(vec![0, 0]);
        }
        graphs.push(g);
        labels.push(ys);
    }
    for scope in [Scope::Nodes, Scope::Root] {
        let ys = if scope == Scope::Nodes {
            labels.clone()
        } else {
            labels.iter().map(|v| vec![v[2].clone()]).collect()
        };
        let models = fit_multi(&graphs, &ys, 2, 2, 2, 2, scope).unwrap();
        assert_eq!(models.len(), 2);
        for (g, y) in graphs.iter().zip(&ys) {
            assert_eq!(models[1].predict(g, scope).as_ref(), Some(y));
        }
        let unseen = chain([230, 14], [22, 1], [40, 2]);
        assert_eq!(
            models[1].predict(&unseen, scope).unwrap().last().unwrap(),
            &vec![255, 17]
        );
    }
}

#[test]
fn multi_output_rejects_malformed_labels_and_invalid_heads() {
    let graph = chain([1, 2], [2, 3], [3, 4]);
    let xs = std::slice::from_ref(&graph);
    for labels in [
        vec![],
        vec![vec![]],
        vec![vec![1; 9]],
        vec![vec![1], vec![1], vec![2, 3]],
    ] {
        assert!(fit_multi(xs, &[labels], 2, 2, 1, 2, Scope::Nodes).is_err());
    }
    let mut m = fit_multi(xs, &[vec![vec![1; 8]]], 2, 2, 1, 1, Scope::Root)
        .unwrap()
        .remove(0);
    assert_eq!(m.predict(&graph, Scope::Root), Some(vec![vec![1; 8]]));
    m.bias.pop();
    assert!(!m.valid());
    m.bias.push(0);
    m.readout[7][0] = 3;
    assert!(m.predict(&graph, Scope::Nodes).is_none());
}
