//! Fit and check vector graph networks without compilation or proof replay.
//! Run with `cargo run --release -p makoto-learn --example hidden_graph`.
use makoto_learn::hidden_graph::{fit, Graph, Network, MAX_WIDTH};
use std::{hint::black_box, time::Instant};

fn timed(name: &str, fit: impl Fn() -> Vec<Network>) -> Network {
    let first = fit().pop().unwrap();
    let mut times = [0; 9];
    for elapsed in &mut times {
        let start = Instant::now();
        let models = black_box(fit());
        *elapsed = start.elapsed().as_nanos();
        assert_eq!(models.last(), Some(&first));
    }
    times.sort_unstable();
    println!("{name:<58} {:9.3} ms", times[4] as f64 / 1e6);
    first
}

// Only the first vertex and the eight path edges can affect the final
// answer. Every other vertex belongs to a disconnected component.
fn chain(i: usize, width: usize, n: usize) -> (Graph, i64) {
    let mut nodes = vec![vec![0; width]; n];
    let mut edge_features = vec![vec![0; width]; n - 1];
    let mut result = 0;
    for c in 0..width {
        let reading = (i * (7 + 6 * c) + 17 * c) % 185;
        let gain = if i < 2 {
            0
        } else {
            (i * (11 + 2 * c) + 7 * c) % 94
        };
        nodes[0][c] = reading as u8;
        edge_features[i % 8][c] = gain as u8;
        let value = reading.saturating_add(gain).min(255) as i64;
        result += if c % 2 == 0 { value } else { -value };
    }
    let edges = (0..8)
        .map(|j| [j, j + 1])
        .chain((9..n).map(|j| [j, j]))
        .collect();
    (
        Graph {
            nodes,
            edges,
            edge_features,
            root: 8,
        },
        result.clamp(0, 255),
    )
}

fn main() {
    for (n, width) in [(9, 2), (9, 3), (9, MAX_WIDTH), (4096, 2)] {
        let (xs, ys): (Vec<_>, Vec<_>) = (0..48).map(|i| chain(i, width, n)).unzip();
        let name = format!("Fit 48 graphs, {width} hidden channels, 8 hops, {n} vertices");
        let net = timed(&name, || {
            fit(black_box(&xs), &ys, width, width, 8, width).unwrap()
        });
        assert_eq!(net.layers.len(), 8);
        for i in 48..128 {
            let (g, y) = chain(i, width, 9);
            assert_eq!(net.predict(&g), Some(y as u8));
        }
    }

    // Independent senders prevent folding the nonlinearity into the node
    // projection. Saturating a+b and then subtracting b gives min(a,255-b).
    let graph = |a, b| Graph {
        nodes: vec![vec![a, 0], vec![0, b], vec![0, 0]],
        edges: vec![[0, 2], [1, 2]],
        edge_features: vec![],
        root: 2,
    };
    let (xs, ys): (Vec<_>, Vec<_>) = [0, 10, 30, 120, 200, 251]
        .into_iter()
        .flat_map(|a| {
            [0, 10, 80, 170, 235, 255]
                .into_iter()
                .map(move |b| (graph(a, b), i64::from(a.min(255 - b))))
        })
        .unzip();
    let net = timed(
        "Fit 36 graphs, off-diagonal mixing before saturation",
        || fit(black_box(&xs), &ys, 2, 0, 1, 2).unwrap(),
    );
    for a in (0..=255u8).step_by(3) {
        for b in (0..=255u8).step_by(5) {
            assert_eq!(net.predict(&graph(a, b)), Some(a.min(255 - b)));
        }
    }
}
