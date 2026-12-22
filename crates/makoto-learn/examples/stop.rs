//! Benchmark learned stopping tests with and without a safety cutoff.
//!
//!     cargo run --release --locked -p makoto-learn --example stop
//!
//! Add `-- --jsonl` for nanosecond batch data. On each inference workload
//! compare stepping through the learned recurrence with the model's flat
//! prediction path. Both include encoding. The latter uses the exact gap
//! to compute a count for converging unit steps, otherwise checking the
//! stop test on each row and detecting cycles. Timings include allocation
//! and deallocation. Check both paths against an independent formula
//! outside each group of 16 alternating pairs. These timings concern the
//! Rust API. The Makoto examples separately compare generated code and
//! handwritten teachers.
use makoto_learn::{
    fold::Node,
    hidden_graph::Graph,
    sequence::stop::{fit_graph, fit_tree, Op, Operand, Rows, Stop},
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
fn countdown(total: u8, cap: usize) -> Vec<Vec<u8>> {
    (4..=total).rev().take(cap).map(|x| vec![x]).collect()
}
fn graphs(json: bool) {
    let cases = [
        (0, 16),
        (1, 16),
        (2, 16),
        (3, 16),
        (4, 16),
        (5, 16),
        (10, 16),
        (15, 16),
        (15, 0),
        (15, 1),
        (15, 2),
        (255, 257),
    ];
    let inputs = cases.map(|(x, _)| graph(x));
    let limits = cases.map(|(_, n)| n);
    let labels = cases.map(|(x, n)| countdown(x, n));
    let model = train(json, "graph threshold", || {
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
    assert_eq!(
        model.stop,
        Stop {
            channel: 0,
            op: Op::Le,
            rhs: Operand::Constant(3)
        }
    );
    for ((g, y), n) in inputs.iter().zip(&labels).zip(limits) {
        assert_eq!(model.predict(g, Some(n)).unwrap(), *y);
    }
    for (x, cap) in [
        (3, 1024),
        (11, 128),
        (255, 10),
        (131, 4096),
        (255, usize::MAX),
    ] {
        let input = graph(x);
        let expected = countdown(x, cap).concat();
        measure(
            json,
            &format!("countdown from {x}, {} rows", expected.len()),
            &expected,
            || model.stream(black_box(&input), Some(cap)).unwrap(),
            || model.predict_flat(black_box(&input), Some(cap)).unwrap(),
        );
    }
    // Only an empty example terminates naturally. A positive unseen
    // input repeats forever unless a cap is enforced.
    let observed = [(0, 8), (1, 2), (2, 5), (4, 8)];
    let inputs = observed.map(|(x, _)| graph(x));
    let labels = observed.map(|(x, n)| if x == 0 { vec![] } else { vec![vec![x]; n] });
    let limits = observed.map(|(_, n)| n);
    let repeat = train(json, "capped graph repeat", || {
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
    let input = graph(7);
    let n = 65_537;
    measure(
        json,
        "unseen repeat, 65537 rows",
        &vec![7; n],
        || repeat.stream(black_box(&input), Some(n)).unwrap(),
        || repeat.predict_flat(black_box(&input), Some(n)).unwrap(),
    );
}

fn leaf(a: u8, b: u8) -> Node {
    Node {
        payload: vec![a.into(), b.into()],
        children: vec![None, None],
    }
}
fn transfer(a: u8, b: u8, cap: usize) -> Vec<Vec<u8>> {
    (0..a.saturating_sub(b).div_ceil(2))
        .take(cap)
        .map(|i| vec![a - i, b + i])
        .collect()
}
fn trees(json: bool) {
    let cases = [
        (0, 0, 24),
        (1, 1, 24),
        (7, 8, 24),
        (254, 255, 24),
        (1, 0, 24),
        (9, 7, 24),
        (10, 7, 24),
        (8, 2, 24),
        (12, 3, 24),
        (21, 8, 24),
        (239, 220, 24),
        (250, 245, 24),
        (21, 8, 0),
        (21, 8, 1),
        (21, 8, 2),
    ];
    let nodes = cases.map(|(a, b, _)| leaf(a, b));
    let roots = (0..nodes.len()).collect::<Vec<_>>();
    let limits = cases.map(|(_, _, n)| n);
    let labels = cases.map(|(a, b, n)| transfer(a, b, n));
    let model = train(json, "tree crossing", || {
        fit_tree(
            black_box(&nodes),
            &roots,
            black_box(&labels),
            2,
            2,
            Some(&limits),
        )
        .unwrap()
        .remove(0)
    });
    assert_eq!(
        model.stop,
        Stop {
            channel: 0,
            op: Op::Le,
            rhs: Operand::Channel(1)
        }
    );
    assert_eq!(
        model
            .predict_forest_flat(&nodes, &roots, Some(&limits))
            .unwrap(),
        labels.iter().map(|ys| ys.concat()).collect::<Vec<_>>()
    );
    for (depth, a, b, n) in [
        (1usize, 21, 21, 20),
        (1, 17, 2, 10),
        (1, 255, 0, 1),
        (1, 255, 1, usize::MAX),
        (4096, 255, 0, 8192),
        (262144, 255, 0, 1024),
    ] {
        let mut tree = Vec::with_capacity(depth);
        tree.push(leaf(a, b));
        for i in 1..depth {
            let mut parent = leaf(0, 0);
            parent.children[i % 2] = Some(i - 1);
            tree.push(parent);
        }
        let expected = transfer(a, b, n).concat();
        measure(
            json,
            &format!("tree depth {depth}, {} rows", expected.len() / 2),
            &expected,
            || model.stream(black_box(&tree), Some(n)).unwrap(),
            || model.predict_flat(black_box(&tree), Some(n)).unwrap(),
        );
    }
    let labels = cases.map(|(x, end, _)| (x..end).map(|v| vec![v]).collect::<Vec<_>>());
    let mut context_nodes = nodes.to_vec();
    context_nodes.extend([leaf(5, 12), leaf(1, 5), leaf(1, 12)]);
    let mut context_labels = labels.to_vec();
    for (x, end) in [(5, 12), (1, 5), (1, 12)] {
        context_labels.push((x..end).map(|v| vec![v]).collect());
    }
    let roots = (0..context_nodes.len()).collect::<Vec<_>>();
    let context = train(json, "tree context endpoint", || {
        fit_tree(
            black_box(&context_nodes),
            &roots,
            black_box(&context_labels),
            2,
            1,
            None,
        )
        .unwrap()
        .remove(0)
    });
    assert_eq!(
        context.stop,
        Stop {
            channel: 0,
            op: Op::Ge,
            rhs: Operand::Context(1)
        }
    );
    let leaf = [leaf(0, 255)];
    measure(
        json,
        "tree context endpoint, 255 rows",
        &(0..255u8).collect::<Vec<_>>(),
        || context.stream(black_box(&leaf), None).unwrap(),
        || context.predict_flat(black_box(&leaf), None).unwrap(),
    );
}

fn main() {
    let json = std::env::args().any(|x| x == "--jsonl");
    graphs(json);
    trees(json);
}
