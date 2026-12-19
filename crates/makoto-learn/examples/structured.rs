//! Native fitting costs without the compiler or proof replay.
//! Run via `cargo run --release -p makoto-learn --example structured`.
use makoto_learn::{feature_graph, fold, graph, Architecture, Bounds, Config, Objective};
use std::{hint::black_box, time::Instant};

const BYTE: Bounds = Bounds { min: 0, max: 255 };
const HOPS: usize = 8;

fn median<T>(name: &str, mut run: impl FnMut() -> T) -> T {
    let first = run();
    let mut times = [0; 9];
    for time in &mut times {
        let start = Instant::now();
        let value = black_box(run());
        *time = start.elapsed().as_nanos();
        drop(value);
    }
    times.sort_unstable();
    println!("{name:<44} {:9.3} ms", times[4] as f64 / 1e6);
    first
}

fn main() {
    // Forty-eight long-range signals. Only nine vertices matter to a
    // prediction, even when thousands of other vertices are present.
    for size in [9, 1024, 4096] {
        let labels: Vec<_> = (0..48).map(|i| i * 5).collect();
        let graphs = labels
            .iter()
            .map(|&x| {
                let mut nodes = vec![0; size];
                nodes[0] = x as u8;
                let edges = (0..HOPS)
                    .map(|i| [i, i + 1])
                    .chain((9..size).map(|i| [i, i]))
                    .collect();
                graph::Graph {
                    nodes,
                    edges,
                    root: HOPS,
                }
            })
            .collect::<Vec<_>>();
        let models = median(
            &format!("Fit 48 eight-hop graphs of {size} vertices"),
            || graph::fit(black_box(&graphs), &labels, BYTE, HOPS).unwrap(),
        );
        let model = models.last().unwrap();
        assert_eq!(model.layers.len(), HOPS);
        for (g, &y) in graphs.iter().zip(&labels) {
            assert_eq!(model.predict(g, BYTE), Some(y));
        }
    }

    // Two node and two edge channels. The first reading and edge offsets
    // must be propagated eight times. Keep all test sums below clipping.
    let chain = |i: usize| {
        let mut nodes = vec![vec![0; 2]; HOPS + 1];
        nodes[0] = vec![40 + (i * 7 % 41) as u8, (i * 11 % 30) as u8];
        let mut edge_features = vec![vec![0; 2]; HOPS];
        edge_features[i % HOPS] = vec![(i * 13 % 21) as u8, (i * 17 % 31) as u8];
        let y = 40 + (i * 7 % 41) + 2 * (i * 11 % 30) + 2 * (i * 13 % 21) - (i * 17 % 31);
        (
            feature_graph::Graph {
                nodes,
                edges: (0..HOPS).map(|j| [j, j + 1]).collect(),
                edge_features,
                root: HOPS,
            },
            y as i64,
        )
    };
    let (xs, ys): (Vec<_>, Vec<_>) = (0..48).map(chain).unzip();
    let models = median("Fit 48 eight-hop graphs with attributes", || {
        feature_graph::fit(black_box(&xs), &ys, 2, 2, HOPS).unwrap()
    });
    let model = models.last().unwrap();
    assert_eq!(model.layers.len(), HOPS);
    for i in 48..128 {
        let (g, y) = chain(i);
        assert_eq!(model.predict(&g), Some(y as u8));
    }

    let bit = Bounds { min: 0, max: 1 };
    let config = Config {
        architecture: Architecture::Affine,
        objective: Objective::Latency,
        max_error: 0,
    };
    let node = |x, l, r| fold::Node {
        payload: vec![x],
        children: vec![l, r],
    };
    let train = [
        node(4, None, None),
        node(13, None, None),
        node(7, None, None),
        node(2, Some(0), None),
        node(5, None, Some(1)),
        node(9, Some(1), None),
        node(18, None, Some(2)),
        node(3, Some(2), Some(0)),
        node(241, Some(1), Some(0)),
    ];
    let rules = fold::fit(
        &train,
        &[4, 13, 7, 6, 18, 22, 25, 14, 255],
        &[BYTE, BYTE, BYTE, bit, bit],
        BYTE,
        config,
    )
    .unwrap();
    let mut chain = Vec::with_capacity(262144);
    chain.push(node(137, None, None));
    for j in 1..262144 {
        let child = Some(j - 1);
        chain.push(if j % 2 == 0 {
            node(0, child, None)
        } else {
            node(0, None, child)
        });
    }
    let scores = median("Predict 262144 linked tree nodes", || {
        fold::predict(black_box(&chain), &rules[0].model, BYTE).unwrap()
    });
    assert_eq!(scores.len(), chain.len());
    assert!(scores.iter().all(|&v| v == 137));
}
