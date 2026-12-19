use super::*;

const BYTE: Bounds = Bounds { min: 0, max: 255 };
const PASS: Layer = Layer {
    own: 0,
    incoming: 1,
    bias: 0,
};

fn graph(nodes: &[u8], edges: &[[usize; 2]], root: usize) -> Graph {
    Graph {
        nodes: nodes.to_vec(),
        edges: edges.to_vec(),
        root,
    }
}

fn last_state(layers: &[Layer]) -> Network {
    let mut weights = vec![0; layers.len() + 1];
    *weights.last_mut().unwrap() = 1;
    Network {
        layers: layers.to_vec(),
        readout: Linear { weights, bias: 0 },
        divisor: 1,
    }
}

#[test]
fn distant_inputs_with_no_early_signal_are_learned_at_the_first_possible_hop() {
    // Earlier hops cannot distinguish these rows even with learned biases.
    let edges: Vec<_> = (1..=MAX_HOPS).map(|i| [i, i - 1]).collect();
    for distance in 1..=MAX_HOPS {
        let values = [0u8, 13, 51, 143, 255];
        let graphs: Vec<_> = values
            .iter()
            .map(|&x| {
                let mut g = graph(&[0; MAX_HOPS + 1], &edges, 0);
                g.nodes[distance] = x;
                g
            })
            .collect();
        let models = fit(&graphs, &values.map(i64::from), BYTE, MAX_HOPS).unwrap();
        assert_eq!(models, vec![last_state(&vec![PASS; distance])]);
        // Unseen nonzero nodes on each side of the chosen hop.
        let new = graph(&[42, 17, 24, 33, 50, 11, 9, 2, 13], &edges, 0);
        assert_eq!(
            models[0].predict(&new, BYTE),
            Some(new.nodes[distance].into())
        );
    }
}

#[test]
fn cycles_self_loops_and_parallel_edges_use_the_previous_state() {
    let g = graph(&[2, 3, 5], &[[0, 1], [0, 1], [1, 1], [1, 2], [2, 0]], 0);
    // States advance to [5,7,3], [3,17,7] and [7,23,17].
    let swapped = graph(&[5, 2, 3], &[[0, 1], [2, 0], [2, 2], [1, 2], [1, 2]], 1);
    for (hops, expected) in [(1, 5), (2, 3), (3, 7)] {
        let model = last_state(&vec![PASS; hops]);
        assert_eq!(model.predict(&g, BYTE), Some(expected));
        assert_eq!(model.predict(&swapped, BYTE), Some(expected));
    }
    let full = graph(&[255], &vec![[0, 0]; 4096], 0);
    for (incoming, expected) in [(2, 255), (-2, 0)] {
        let model = last_state(&[Layer {
            own: 2,
            incoming,
            bias: 255,
        }]);
        assert_eq!(model.predict(&full, BYTE), Some(expected));
    }
}

#[test]
fn a_signed_readout_uses_the_input_and_both_hidden_states() {
    let graphs: Vec<_> = (0..16u8)
        .map(|x| graph(&[x, x * x, 255 / (x + 1)], &[[1, 0], [2, 1]], 0))
        .collect();
    let labels: Vec<_> = graphs
        .iter()
        .map(|g| {
            let [a, b, c] = [g.nodes[0], g.nodes[1], g.nodes[2]].map(i64::from);
            4 + 2 * a - b + 3 * c
        })
        .collect();
    let bounds = Bounds {
        min: -32768,
        max: 32767,
    };
    let models = fit(&graphs, &labels, bounds, 2).unwrap();
    let model = models.last().unwrap();
    assert_eq!(model.layers, [PASS, PASS]);
    assert_eq!(model.readout.weights, [2, -1, 3]);
    assert_eq!(model.readout.bias, 4);
    assert_eq!(model.divisor, 1);
    let new = graph(&[10, 202, 3], &[[1, 0], [2, 1]], 0);
    assert_eq!(model.predict(&new, bounds), Some(-169));
    assert_eq!(
        model.readout_model().predict(&[10, 202, 3], bounds),
        Some(-169)
    );
}

#[test]
fn malformed_graphs_and_readouts_fail_without_panicking() {
    let g = graph(&[8], &[], 0);
    let model = last_state(&[PASS]);
    for invalid in [
        graph(&[], &[], 0),
        graph(&[1], &[], 1),
        graph(&[1], &[[0, 1]], 0),
        graph(&[1], &[[1, 0]], 0),
        graph(&vec![0; 4097], &[], 0),
        graph(&[2], &vec![[0, 0]; 4097], 0),
    ] {
        assert_eq!(model.predict(&invalid, BYTE), None);
        assert!(fit(&[invalid], &[0], BYTE, 2).is_err());
    }
    for (labels, depth) in [
        (vec![], 1),
        (vec![256], 2),
        (vec![0], 0),
        (vec![0], MAX_HOPS + 1),
    ] {
        assert!(fit(std::slice::from_ref(&g), &labels, BYTE, depth).is_err());
    }
    for invalid in [
        last_state(&[]),
        last_state(&[PASS; MAX_HOPS + 1]),
        last_state(&[Layer {
            incoming: i32::MIN,
            ..PASS
        }]),
        last_state(&[Layer { own: 3, ..PASS }]),
        last_state(&[Layer { bias: 256, ..PASS }]),
        Network {
            divisor: 0,
            ..model.clone()
        },
        Network {
            readout: Linear {
                bias: 0,
                weights: vec![1],
            },
            ..model.clone()
        },
        Network {
            readout: Linear {
                bias: 0,
                weights: vec![i64::MAX, 1],
            },
            ..model
        },
    ] {
        assert_eq!(invalid.predict(&g, BYTE), None);
    }
}

#[test]
fn learns_hidden_weights_and_refines_a_threshold_between_grid_points() {
    let mut seed = 17u64;
    let mut draw = |n: usize| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed as usize % n
    };
    let graphs: Vec<_> = (0..128)
        .map(|_| {
            let n = 3 + draw(7);
            Graph {
                nodes: (0..n).map(|_| draw(192) as u8).collect(),
                edges: (0..n + draw(n)).map(|_| [draw(n), draw(n)]).collect(),
                root: draw(n),
            }
        })
        .collect();
    // An independent nested scan. A neighbor sends only its excess over
    // 37, after adding its own incoming messages to its initial reading.
    let teacher = |g: &Graph| {
        let mut score = 0;
        for &[i, to] in &g.edges {
            if to == g.root {
                let mut message = i64::from(g.nodes[i]) - 37;
                for &[j, to] in &g.edges {
                    if to == i {
                        message += i64::from(g.nodes[j]);
                    }
                }
                score += message.max(0);
            }
        }
        score.min(255)
    };
    let labels: Vec<_> = graphs.iter().map(teacher).collect();
    let models = fit(&graphs[..96], &labels[..96], BYTE, 3).unwrap();
    let model = models.last().unwrap();
    assert_eq!(
        *model,
        last_state(&[
            Layer {
                own: 1,
                incoming: 1,
                bias: -37
            },
            PASS
        ])
    );
    for g in &graphs[96..] {
        assert_eq!(model.predict(g, BYTE), Some(teacher(g)));
    }
}

#[test]
fn projected_neighborhood_matches_full_scatter_at_every_prefix() {
    // The parallel edges, triangle and self-loop make the same vertex
    // reachable at several depths. The final two vertices are irrelevant.
    let mut g = graph(&[4, 18, 1, 7, 41, 21, 5, 233, 11, 42, 90, 211, 255], &[], 0);
    g.edges.extend((1..=10).map(|i| [i, i - 1]));
    g.edges
        .extend([[0, 0], [1, 0], [1, 3], [11, 12], [12, 12], [0, 11]]);
    let layers = [
        Layer {
            own: 1,
            incoming: 1,
            bias: -7,
        },
        Layer {
            own: -1,
            incoming: 2,
            bias: 37,
        },
        PASS,
        Layer {
            own: 2,
            incoming: -1,
            bias: 18,
        },
        PASS,
        PASS,
        PASS,
        PASS,
    ];
    for limit in 1..=MAX_HOPS {
        let neighborhood = Neighborhood::new(&g, limit);
        assert_eq!(neighborhood.initial.len(), limit + 2);
        let (mut state, mut next) = (Vec::new(), Vec::new());
        for count in 0..=limit {
            let (roots, (root, sum)) =
                neighborhood.evaluate(&layers[..count], &mut state, &mut next);
            let mut expected = Vec::new();
            let mut scratch = Scratch::default();
            scratch.run(&g, &layers[..count], &mut expected);
            assert_eq!(roots, expected);
            assert_eq!(root, scratch.state[g.root]);
            assert_eq!(sum, i32::from(root) + 2 * i32::from(scratch.state[1]));
        }
    }
}

#[test]
fn deeper_propagation_seeds_have_linear_size_and_preserve_early_paths() {
    for depth in 1..=MAX_HOPS {
        let paths = seeds(vec![], depth);
        assert!(paths.iter().all(|p| p.len() == depth - 1));
        assert!(paths.contains(&vec![PASS; depth - 1]));
        if depth <= 4 {
            for mask in 0..1 << (depth - 1) {
                let expected = (0..depth - 1)
                    .map(|i| Layer {
                        own: (mask >> i) & 1,
                        ..PASS
                    })
                    .collect::<Vec<_>>();
                assert!(paths.contains(&expected));
            }
        } else {
            assert!(paths.len() <= 2 * depth);
        }
    }
}
