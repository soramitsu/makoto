//! Native Rust benchmark for full-position stopping functions.
//!
//!     cargo run --release --locked -p makoto-learn --example function
//!
//! Append `-- --jsonl` for the raw batch data. Check both implementations
//! against an independent formula before and after 16 alternating pairs.
//! The reference collects each accepted row into a pre-sized buffer. The
//! bulk path can reuse a fixed row once the stop position is known. Both
//! include encoding, allocation and deallocation. Report median paired
//! speedups. The Makoto examples benchmark generated code separately.
use makoto_learn::{
    fold::Node,
    hidden_graph::Graph,
    sequence::function::{fit_graph, fit_tree, Decision, Function, Rows},
};
use std::{hint::black_box, time::Instant};

const SAMPLES: usize = 16;
fn batch<T>(n: usize, f: &impl Fn() -> T) -> u128 {
    let start = Instant::now();
    for _ in 0..n {
        drop(black_box(f()));
    }
    start.elapsed().as_nanos()
}
fn calls<T>(f: &impl Fn() -> T) -> usize {
    let mut n = 1;
    while n < 32768 && batch(n, f) < 1_000_000 {
        n *= 2;
    }
    n
}
fn median(mut x: [f64; SAMPLES]) -> f64 {
    x.sort_by(f64::total_cmp);
    (x[7] + x[8]) * 0.5
}

fn train<T: PartialEq>(json: bool, name: &str, f: impl Fn() -> T) -> T {
    let model = f();
    let n = calls(&f);
    let times: [u128; SAMPLES] = std::array::from_fn(|_| batch(n, &f));
    assert!(model == f());
    if json {
        println!(r#"{{"fit":"{name}","calls":{n},"batch_ns":{times:?}}}"#);
    } else {
        println!(
            "Fit {name:42} {:10.2} µs",
            median(times.map(|x| x as f64 / n as f64)) / 1e3
        );
    }
    model
}

fn measure<'a>(
    json: bool,
    name: &str,
    expected: &[u8],
    stream: impl Fn() -> Rows<'a>,
    bulk: impl Fn() -> Vec<u8>,
) {
    let reference = || {
        let mut bytes = Vec::with_capacity(expected.len());
        for row in stream() {
            bytes.extend_from_slice(row.as_ref());
        }
        bytes
    };

    let check = || {
        assert_eq!(reference(), expected);
        assert_eq!(bulk(), expected);
    };
    check();
    let n = calls(&bulk).min(calls(&reference) * 8);
    let times: [[u128; 2]; SAMPLES] = std::array::from_fn(|i| {
        if i % 2 == 0 {
            [batch(n, &reference), batch(n, &bulk)]
        } else {
            let b = batch(n, &bulk);
            [batch(n, &reference), b]
        }
    });
    check();
    let bytes = expected.len();
    if json {
        println!(
            r#"{{"predict":"{name}","calls":{n},"output_bytes":{bytes},"paired_batch_ns":{times:?}}}"#
        );
    } else {
        let a = median(times.map(|[x, _]| x as f64 / n as f64));
        let b = median(times.map(|[_, y]| y as f64 / n as f64));
        let speedup = median(times.map(|[x, y]| x as f64 / y as f64));
        println!("    {name:42} {a:11.1} → {b:11.1} ns  {speedup:7.2}×");
    }
}

fn graph(x: u8) -> Graph {
    Graph {
        nodes: vec![vec![x]],
        edges: vec![[0, 0]],
        root: 0,
        edge_features: vec![],
    }
}
fn count(x: u8, y: u8, steps: usize) -> usize {
    if x == 0 {
        0
    } else {
        steps.min(usize::from(x) + 257).min(usize::from(y) + 300)
    }
}
fn graphs(json: bool) {
    let cases = [
        (0, 600),
        (1, 257),
        (1, 258),
        (1, 259),
        (7, 0),
        (7, 1),
        (7, 265),
        (255, 513),
        (40, 900),
    ];
    let inputs = cases.map(|(x, _)| graph(x));
    let limits = cases.map(|(_, n)| n);
    let labels = cases.map(|(x, n)| vec![vec![x]; count(x, 255, n)]);
    let model = train(json, "graph learned full position", || {
        fit_graph(
            black_box(&inputs),
            black_box(&labels),
            1,
            0,
            1,
            1,
            1,
            Some(&limits),
        )
        .unwrap()
        .remove(0)
    });
    for ((input, ys), n) in inputs.iter().zip(labels).zip(limits) {
        assert_eq!(model.predict(input, Some(n)).unwrap(), ys);
    }
    for (x, n) in [(0, 65536), (30, 3), (191, 900), (255, usize::MAX)] {
        let input = graph(x);
        let expected = vec![x; count(x, 255, n)];
        measure(
            json,
            &format!("graph {x}, {} rows", expected.len()),
            &expected,
            || model.stream(black_box(&input), Some(n)).unwrap(),
            || model.predict_flat(black_box(&input), Some(n)).unwrap(),
        );
    }
}
fn leaf(a: u8, b: u8) -> Node {
    Node {
        payload: vec![a.into(), b.into()],
        children: vec![None, None],
    }
}
fn trees(json: bool) {
    let cases = [
        (0, 0),
        (0, 12),
        (1, 0),
        (7, 99),
        (40, 16),
        (90, 0),
        (90, 1),
        (190, 8),
        (255, 255),
        (255, 100),
    ];
    let nodes = cases.map(|(a, b)| leaf(a, b));
    let labels = cases.map(|(a, b)| vec![vec![a, b]; count(a, b, 900)]);
    let roots: Vec<_> = (0..nodes.len()).collect();
    let model = train(json, "tree two learned context thresholds", || {
        fit_tree(black_box(&nodes), &roots, black_box(&labels), 2, 2, None)
            .unwrap()
            .remove(0)
    });
    assert_eq!(
        model.predict_forest_flat(&nodes, &roots, None).unwrap(),
        labels.iter().map(|ys| ys.concat()).collect::<Vec<_>>()
    );
    for (depth, a, b) in [
        (1usize, 33, 150),
        (1, 200, 31),
        (4096, 255, 255),
        (262144, 250, 5),
    ] {
        let mut tree = Vec::with_capacity(depth);
        tree.push(leaf(a, b));
        for i in 1..depth {
            let mut node = leaf(0, 0);
            node.children[i % 2] = Some(i - 1);
            tree.push(node);
        }
        let expected = [a, b].repeat(count(a, b, usize::MAX));
        measure(
            json,
            &format!("tree depth {depth}, {} rows", expected.len() / 2),
            &expected,
            || model.stream(black_box(&tree), None).unwrap(),
            || model.predict_flat(black_box(&tree), None).unwrap(),
        );
    }
}
fn programs(json: bool) {
    for table in [false, true] {
        let examples: Vec<_> = (0..2048usize)
            .map(|index| Decision {
                row: &[0],
                context: &[],
                index,
                stop: if table {
                    index.count_ones() % 2 != 0
                } else {
                    index & 512 != 0
                },
            })
            .collect();
        let name = if table {
            "full position parity table"
        } else {
            "full position bit test"
        };
        let guard = train(json, name, || Function::fit(black_box(&examples)).unwrap());
        assert_eq!(matches!(guard, Function::Table(_)), table);
        for d in examples {
            assert_eq!(guard.evaluate(d.row, d.context, d.index), Some(d.stop));
        }
    }
}
fn main() {
    let json = std::env::args().any(|s| s == "--jsonl");
    graphs(json);
    trees(json);
    programs(json);
}
