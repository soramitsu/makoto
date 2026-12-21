//! Benchmark learned Boolean predicates on graph and tree decoders.
//!
//!     cargo run --release --locked -p makoto-learn --example predicate
//!
//! Add `-- --jsonl` to save raw times. Each inference workload compares
//! collecting accepted rows individually against flat prediction. Both
//! paths include encoding, allocation and deallocation. The individual
//! row baseline knows the output capacity up front. Flat prediction can
//! compute the first hit directly for independent unit translations and
//! reuse cycles for repeated states. Check bytes independently before
//! and after timing 16 alternating pairs. Report the median paired ratio.
//! The Makoto teacher and generated code have separate native benchmarks.
use makoto_learn::{
    fold::Node,
    hidden_graph::Graph,
    sequence::predicate::{
        fit_graph, fit_graph_until, fit_tree, fit_tree_until, Decision,
        Feature::{Channel, Constant, Index},
        Predicate, Rows,
        Test::{Bit, Eq, Le},
    },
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
fn countdown(total: u8, cap: usize) -> Vec<u8> {
    (0..cap)
        .map(|i| total.saturating_sub(i.min(255) as u8))
        .take_while(|&x| x != 3 && x != 7)
        .collect()
}

fn graphs(json: bool) {
    let mut cases: Vec<_> = (0..=12).map(|x| (x, 16)).collect();
    cases.extend([(12, 0), (12, 1), (12, 2), (0, 257), (255, 257), (254, 255)]);
    let inputs: Vec<_> = cases.iter().map(|&(x, _)| graph(x)).collect();
    let labels: Vec<_> = cases
        .iter()
        .map(|&(x, n)| countdown(x, n).into_iter().map(|v| vec![v]).collect())
        .collect();
    let limits: Vec<_> = cases.iter().map(|&(_, n)| n).collect();
    let mut model = train(json, "graph equality disjunction", || {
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
        model.predicate.any_of(),
        Some(vec![
            Eq(Channel(0), Constant(7)),
            Eq(Channel(0), Constant(3))
        ])
    );
    for ((g, y), n) in inputs.iter().zip(&labels).zip(limits) {
        assert_eq!(model.predict(g, Some(n)).unwrap(), *y);
    }

    for (x, cap) in [
        (7, 1024),
        (6, 8192),
        (255, 10),
        (135, 4096),
        (255, usize::MAX),
        (2, 65537),
    ] {
        let input = graph(x);
        let expected = countdown(x, cap);
        measure(
            json,
            &format!("countdown from {x}, {} rows", expected.len()),
            &expected,
            || model.stream(black_box(&input), Some(cap)).unwrap(),
            || model.predict_flat(black_box(&input), Some(cap)).unwrap(),
        );
    }

    // Alias a byte position with the same row after a full wrap. A
    // caller-supplied test observes the full index on each trial.
    let graphs = [graph(0), graph(7), graph(18)];
    let ys = [vec![], vec![vec![7]; 257], vec![vec![18]; 1025]];
    let (_, _, predictions) = train(json, "graph callback using full index", || {
        fit_graph_until(
            black_box(&graphs),
            black_box(&ys),
            1,
            0,
            1,
            1,
            1,
            None,
            |_, ctx, index| {
                Some(
                    index
                        == match ctx[0] {
                            0 => 0,
                            7 => 257,
                            _ => 1025,
                        },
                )
            },
        )
        .unwrap()
        .remove(0)
    });
    assert_eq!(predictions, ys.map(|rows| rows.concat()));

    // This predicate can be fitted without changing decoder parameters.
    // Require the first set high bit of the position after the row is zero.
    let mut data = vec![];
    for index in 0..512 {
        for row in [&[0], &[1]] {
            data.push(Decision {
                row,
                context: &[0],
                index,
                stop: row[0] == 0 && index & 128 != 0,
            });
        }
    }
    model.predicate = train(json, "row and position bit", || {
        Predicate::fit(black_box(&data)).unwrap()
    });
    for d in data {
        assert_eq!(
            model.predicate.evaluate(d.row, d.context, d.index),
            Some(d.stop)
        );
    }
    let input = graph(255);
    // With positive values above 1 left out of the training set, the
    // learned condition must generalize to each nonzero byte.
    let expected: Vec<_> = (0..255u8).rev().map(|x| x + 1).collect();
    measure(
        json,
        "position bit, 255 rows",
        &expected,
        || model.stream(black_box(&input), None).unwrap(),
        || model.predict_flat(black_box(&input), None).unwrap(),
    );

    let data: Vec<_> = (0..256)
        .map(|index| Decision {
            row: &[0],
            context: &[],
            index,
            stop: index & 32 != 0,
        })
        .collect();
    let mask = Predicate::fit(&data).unwrap();
    assert_eq!(mask.any_of(), Some(vec![Bit(Index, 5)]));
    let parity: Vec<_> = (0..256usize)
        .map(|index| Decision {
            row: &[0],
            context: &[],
            index,
            stop: index.count_ones() % 2 != 0,
        })
        .collect();
    let fitted = train(json, "byte parity truth table", || {
        Predicate::fit(black_box(&parity)).unwrap()
    });
    for d in parity {
        assert_eq!(fitted.evaluate(d.row, d.context, d.index), Some(d.stop));
    }
}

fn leaf(a: u8, b: u8) -> Node {
    Node {
        payload: vec![a.into(), b.into()],
        children: vec![None, None],
    }
}
fn transfer(a: u8, b: u8, cap: usize) -> Vec<Vec<u8>> {
    (0..a.saturating_sub(2).min(9u8.saturating_sub(b)))
        .take(cap)
        .map(|i| vec![a - i, b + i])
        .collect()
}

fn trees(json: bool) {
    // The example's clipped root totals, including three truncated runs.
    let cases = [
        (0, 0),
        (1, 0),
        (2, 0),
        (3, 0),
        (4, 0),
        (6, 1),
        (7, 4),
        (9, 4),
        (10, 0),
        (16, 0),
        (30, 6),
        (3, 8),
        (2, 8),
        (2, 9),
        (4, 9),
        (20, 10),
        (255, 8),
        (255, 9),
        (14, 2),
        (14, 2),
        (14, 2),
        (15, 4),
        (9, 3),
        (255, 7),
        (20, 255),
        (51, 6),
    ];
    let mut limits = [16; 26];
    limits[18..].copy_from_slice(&[0, 1, 2, 12, 8, 257, 255, 1025]);
    let nodes = cases.map(|(a, b)| leaf(a, b));
    let roots: Vec<_> = (0..nodes.len()).collect();
    let labels: Vec<_> = cases
        .into_iter()
        .zip(limits)
        .map(|((a, b), n)| transfer(a, b, n))
        .collect();
    let model = train(json, "tree threshold disjunction", || {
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
        model.predicate.any_of(),
        Some(vec![
            Le(Constant(9), Channel(1)),
            Le(Channel(0), Constant(2))
        ])
    );
    assert_eq!(
        model
            .predict_forest_flat(&nodes, &roots, Some(&limits))
            .unwrap(),
        labels.iter().map(|ys| ys.concat()).collect::<Vec<_>>()
    );
    let (_, _, predictions) = train(json, "tree callback on both channels", || {
        fit_tree_until(
            black_box(&nodes),
            &roots,
            black_box(&labels),
            2,
            2,
            Some(&limits),
            |row, _, _| Some(row[0] <= 2 || row[1] >= 9),
        )
        .unwrap()
        .remove(0)
    });
    assert_eq!(
        predictions,
        labels.iter().map(|rows| rows.concat()).collect::<Vec<_>>()
    );
    for (depth, a, b, n) in [
        (1usize, 2, 2, 32),
        (1, 7, 1, 8),
        (1, 255, 0, 1),
        (1, 255, 0, usize::MAX),
        (4096, 255, 0, 64),
        (262144, 255, 0, 64),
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
}
fn main() {
    let json = std::env::args().any(|x| x == "--jsonl");
    graphs(json);
    trees(json);
}
