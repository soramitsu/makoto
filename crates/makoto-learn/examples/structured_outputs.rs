//! Release benchmark for shared graph outputs and vector tree inference.
//! Run with cargo run --release -p makoto-learn --example structured_outputs.
use makoto_learn::{
    fold::Node,
    hidden_fold,
    hidden_graph::{fit_multi, Graph, Scope},
};
use std::{hint::black_box, time::Instant};

fn timed<T: PartialEq>(name: &str, run: impl Fn() -> T) -> T {
    let expected = run();
    let mut samples = [0; 9];
    for time in &mut samples {
        let start = Instant::now();
        let actual = black_box(run());
        *time = start.elapsed().as_nanos();
        assert!(actual == expected);
    }
    samples.sort_unstable();
    println!("{name:<55} {:9.3} ms", samples[4] as f64 / 1e6);
    expected
}

fn ring(n: usize, offset: usize) -> (Graph, Vec<Vec<u8>>) {
    let nodes = (0..n)
        .map(|i| vec![(31 * i + offset) as u8, (i + 37 * offset) as u8])
        .collect::<Vec<_>>();
    let edges = (0..n).map(|i| [i, (i + 1) % n]).collect();
    let labels = (0..n)
        .map(|i| {
            let row = &nodes[(i + n - 2) % n];
            vec![row[0], row[1], row[0].saturating_sub(row[1])]
        })
        .collect();
    (
        Graph {
            nodes,
            edges,
            edge_features: vec![],
            root: n - 1,
        },
        labels,
    )
}

fn main() {
    let (graphs, ys): (Vec<_>, Vec<_>) = (0..32).map(|i| ring(8 + i, i)).unzip();
    for scope in [Scope::Root, Scope::Nodes] {
        let labels = if scope == Scope::Root {
            ys.iter().map(|y| vec![y.last().unwrap().clone()]).collect()
        } else {
            ys.clone()
        };
        let fit = timed(&format!("Fit 32 rings, {scope:?}, 3 outputs"), || {
            fit_multi(black_box(&graphs), &labels, 2, 0, 2, 2, scope).unwrap()
        });
        let model = fit.last().unwrap();
        let (g, want) = ring(4096, 139);
        let got = timed(
            &format!("Predict 4096 vertices, {scope:?}, 3 outputs"),
            || model.predict(black_box(&g), scope).unwrap(),
        );
        if scope == Scope::Root {
            assert_eq!(got, want[4095..]);
        } else {
            assert_eq!(got, want);
        }
    }

    let leaf = |s, d| Node {
        payload: vec![s, d],
        children: vec![None, None],
    };
    let train = vec![
        leaf(40, 20),
        leaf(240, 220),
        leaf(7, 13),
        Node {
            payload: vec![30, 5],
            children: vec![Some(0), None],
        },
        Node {
            payload: vec![30, 5],
            children: vec![None, Some(1)],
        },
    ];
    let mut chain = vec![leaf(180, 43)];
    for i in 1..262144 {
        chain.push(Node {
            payload: vec![0, 0],
            children: vec![Some(i - 1), None],
        });
    }
    for w in 2..=4 {
        let net = timed(&format!("Fit tree, {w} hidden channels"), || {
            hidden_fold::fit(black_box(&train), &[20, 20, 0, 45, 30], w).unwrap()
        });
        let ys = timed(
            &format!("Predict tree depth 262144, {w} hidden channels"),
            || net.predict(black_box(&chain)).unwrap(),
        );
        assert!(ys.iter().all(|&y| y == 137));
    }
}
