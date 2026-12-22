//! Release benchmark for learning both row counts and row values.
//! cargo run --release --locked -p makoto-learn --example learned_length
use makoto_learn::{
    fold::Node,
    hidden_graph::Graph,
    length::{fit_graph, fit_tree},
};
use std::{hint::black_box, time::Instant};

fn timed<T: PartialEq>(title: &str, run: impl Fn() -> T) -> T {
    let expected = run();
    let mut elapsed = [0; 11];
    for value in &mut elapsed {
        let start = Instant::now();
        let actual = black_box(run());
        *value = start.elapsed().as_nanos();
        assert!(expected == actual);
    }
    elapsed.sort_unstable();
    println!("{title:56} {:10.3} ms", elapsed[5] as f64 / 1e6);
    expected
}

fn ring(len: usize, seed: usize) -> Graph {
    let nodes = (0..len)
        .map(|i| {
            let flag = match seed {
                0 => 4,
                1 => 5,
                _ => ((seed * 3 + i * 7) % 10) as u8,
            };
            vec![(seed + 23 * i) as u8, (seed * 51 + i) as u8, flag]
        })
        .collect();
    Graph {
        nodes,
        edges: (0..len).map(|i| [i, (i + 1) % len]).collect(),
        edge_features: vec![],
        root: 0,
    }
}

// On a ring every selected vertex receives the preceding vertex's readings.
fn predecessor(g: &Graph, copies: usize) -> Vec<Vec<u8>> {
    let n = g.nodes.len();
    let mut labels = vec![];
    for (i, vertex) in g.nodes.iter().enumerate() {
        if vertex[2] >= 5 {
            for _ in 0..copies {
                labels.push(g.nodes[(i + n - 1) % n][..2].to_vec());
            }
        }
    }
    labels
}

fn graphs(copies: usize) {
    let input = (0..32).map(|i| ring(16 + i, i)).collect::<Vec<_>>();
    let labels = input
        .iter()
        .map(|g| predecessor(g, copies))
        .collect::<Vec<_>>();
    let model = timed(&format!("Fit 32 rings, 0 or {copies} copies"), || {
        fit_graph(&input, &labels, 3, 0, 2, 2, 2).unwrap().remove(0)
    });
    for seed in [0, 1, 93] {
        let g = ring(4096, seed);
        let expected = predecessor(&g, copies);
        let actual = timed(
            &format!("Predict 4096 vertices, {} output rows", expected.len()),
            || model.predict_flat(black_box(&g)).unwrap(),
        );
        assert_eq!(actual, expected.concat());
    }
}

fn chain(nodes: &mut Vec<Node>, depth: usize, seed: usize, copies: usize) -> Vec<Vec<u8>> {
    let mut labels = vec![];
    let mut total = [0i64; 2];
    for j in 0..depth {
        let score = ((seed * 3 + j * 31) % 11) as i64 - 5;
        let balance = ((seed * 7 + j * 17) % 13) as i64 - 6;
        let flag = ((j * 13 + seed) % 10) as i64;
        let mut children = vec![None; 2];
        if j != 0 {
            children[j % 2] = Some(nodes.len() - 1);
        }
        nodes.push(Node {
            payload: vec![score, balance, flag],
            children,
        });
        total[0] = (total[0] + score).clamp(0, 255);
        total[1] = (total[1] + balance).clamp(0, 255);
        if flag >= 5 {
            for _ in 0..copies {
                labels.push(vec![total[0] as u8, total[1] as u8]);
            }
        }
    }
    labels
}

fn trees(copies: usize) {
    let mut input = vec![];
    let mut roots = vec![];
    let mut labels = vec![];
    for i in 0..32 {
        labels.push(chain(&mut input, i + 1, i, copies));
        roots.push(input.len() - 1);
    }
    let model = timed(&format!("Fit 32 chains, 0 or {copies} copies"), || {
        fit_tree(&input, &roots, &labels, 2, 2).unwrap()
    });
    for depth in [4096, 262144] {
        let mut nodes = Vec::with_capacity(depth);
        let expected = chain(&mut nodes, depth, 51, copies);
        let size = expected.len();
        let bytes = expected.concat();
        drop(expected);
        let actual = timed(
            &format!("Predict depth {depth}, {size} output rows"),
            || model.predict_flat(black_box(&nodes)).unwrap(),
        );
        assert_eq!(actual, bytes);
    }
}

fn main() {
    for copies in [1, 4] {
        graphs(copies);
        trees(copies);
    }
}
