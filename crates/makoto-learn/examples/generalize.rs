//! Train on even context bytes, test and time on odd context bytes.
//!
//!     cargo run --release --locked -p makoto-learn --example generalize
//!
//! Append `-- --jsonl` for the 16 raw timing batches. Training excludes
//! the exact-state table and receives no odd examples. Both inference
//! paths include encoding and allocation. The reference collects each
//! row into a pre-sized vector. The flat path derives the first stopping
//! index and reuses repeated outputs. Check against an independent formula
//! before and after the alternating pairs. Ratios above one favor flat
//! prediction. Makoto benchmarks separately time the generated code.
use makoto_learn::{
    fold::Node,
    hidden_graph::Graph,
    sequence::function::{fit_graph_generalizing, fit_tree_generalizing, Decision, Function, Rows},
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
fn graph_count(x: u8, limit: usize) -> usize {
    if (3..=255).step_by(7).any(|hit| hit == x) {
        0
    } else {
        limit.min(257 + 2 * usize::from(x))
    }
}

fn graphs(json: bool) {
    let cases = [
        (2, 1024),
        (4, 1024),
        (6, 1024),
        (8, 1024),
        (10, 1024),
        (12, 1024),
        (14, 1024),
        (16, 1024),
        (24, 1024),
        (38, 1024),
        (52, 1024),
        (66, 1024),
        (222, 1024),
        (8, 273),
        (28, 3),
        (2, 0),
    ];
    let inputs = cases.map(|(x, _)| graph(x));
    let limits = cases.map(|(_, n)| n);
    let labels = cases.map(|(x, n)| vec![vec![x]; graph_count(x, n)]);
    let model = train(json, "graph residue and affine deadline", || {
        fit_graph_generalizing(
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
    assert!(model.function.is_symbolic());
    for x in (1..=255).step_by(2) {
        assert_eq!(
            model.predict_flat(&graph(x), None).unwrap(),
            vec![x; graph_count(x, usize::MAX)]
        );
    }
    for (x, n) in [
        (255, usize::MAX),
        (13, 3),
        (1, 512),
        (129, 65537),
        (253, usize::MAX),
    ] {
        let input = graph(x);
        let expected = vec![x; graph_count(x, n)];
        measure(
            json,
            &format!("odd graph {x}, {} rows", expected.len()),
            &expected,
            || model.stream(black_box(&input), Some(n)).unwrap(),
            || model.predict_flat(black_box(&input), Some(n)).unwrap(),
        );
    }

    // Retain the learned stop rule and add a second channel. Only the
    // unrelated counter changes, so the deadline can still be hoisted.
    let mut mixed = model;
    use makoto_learn::sequence::Head;
    mixed.decoder.initial.push(Head {
        weights: vec![0],
        bias: 0,
    });
    mixed.decoder.transition[0].weights.insert(2, 0);
    mixed.decoder.transition.push(Head {
        weights: vec![0, 0, 1, 0],
        bias: 1,
    });
    let input = graph(253);
    let expected: Vec<u8> = (0..graph_count(253, usize::MAX))
        .flat_map(|i| [253, i.min(255) as u8])
        .collect();
    measure(
        json,
        "fixed guard and evolving second channel",
        &expected,
        || mixed.stream(black_box(&input), None).unwrap(),
        || mixed.predict_flat(black_box(&input), None).unwrap(),
    );
}

fn leaf(a: u8, b: u8) -> Node {
    Node {
        payload: vec![a.into(), b.into()],
        children: vec![None, None],
    }
}

fn trees(json: bool) {
    let duration = |a: u8, b: u8| 263 + usize::from(a) * 3 + usize::from(b) * 2;
    let cases = [
        (0, 0, 600),
        (0, 2, 600),
        (2, 0, 600),
        (2, 4, 600),
        (8, 2, 600),
        (14, 18, 600),
        (22, 12, 600),
        (2, 4, 0),
        (6, 8, 2),
        (30, 122, 597),
    ];
    let nodes = cases.map(|(a, b, _)| leaf(a, b));
    let labels = cases.map(|(a, b, n)| vec![vec![a, b]; duration(a, b).min(n)]);
    let limits = cases.map(|(_, _, n)| n);
    let roots: Vec<_> = (0..nodes.len()).collect();
    let model = train(json, "tree two-term affine deadline", || {
        fit_tree_generalizing(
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
    assert!(model.function.is_symbolic());
    for a in (1..=255).step_by(2) {
        for b in (1..=255).step_by(2) {
            assert_eq!(
                model.predict_flat(&[leaf(a, b)], None).unwrap(),
                [a, b].repeat(duration(a, b))
            );
        }
    }
    for (depth, a, b) in [
        (1usize, 1, 1),
        (1, 129, 33),
        (1, 255, 255),
        (4096, 3, 255),
        (262144, 247, 5),
    ] {
        let mut tree = Vec::with_capacity(depth);
        tree.push(leaf(a, b));
        for i in 1..depth {
            let mut parent = leaf(0, 0);
            parent.children[i % 2] = Some(i - 1);
            tree.push(parent);
        }
        let expected = [a, b].repeat(duration(a, b));
        measure(
            json,
            &format!("odd tree ({a}, {b}) depth {depth}"),
            &expected,
            || model.stream(black_box(&tree), None).unwrap(),
            || model.predict_flat(black_box(&tree), None).unwrap(),
        );
    }
}

fn decisions(json: bool) {
    let bytes: Vec<_> = (0..=254u8).step_by(2).map(|x| [x]).collect();
    let periodic: Vec<_> = bytes
        .iter()
        .map(|context| Decision {
            row: &[0],
            context,
            index: 0,
            stop: context[0] % 11 == 5,
        })
        .collect();
    let period = train(json, "byte residue", || {
        Function::fit_generalizing(black_box(&periodic)).unwrap()
    });
    for x in (1..=255).step_by(2) {
        assert_eq!(period.evaluate(&[0], &[x], 0), Some(x % 11 == 5));
    }
    let index = |x: u8, y: u8| 65539 + usize::from(x) * 17 + usize::from(y) * 251;
    let mut data = vec![];
    for row in &bytes[..16] {
        for context in &bytes[..16] {
            let at = index(row[0], context[0]);
            for i in [0, at - 1, at] {
                data.push(Decision {
                    row,
                    context,
                    index: i,
                    stop: i == at,
                });
            }
        }
    }
    let hit = train(json, "row and context beyond 65535", || {
        Function::fit_generalizing(black_box(&data)).unwrap()
    });
    for x in (1..=255).step_by(2) {
        let y = 256u16 - u16::from(x);
        let at = index(x, y as u8);
        assert_eq!(hit.evaluate(&[x], &[y as u8], at - 1), Some(false));
        assert_eq!(hit.evaluate(&[x], &[y as u8], at), Some(true));
    }
}

fn main() {
    let json = std::env::args().any(|s| s == "--jsonl");
    graphs(json);
    trees(json);
    decisions(json);
}
