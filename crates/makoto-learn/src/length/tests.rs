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
