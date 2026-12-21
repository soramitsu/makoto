//! Fit and run the graph countdown, weighted channel switch and tree transfer.
//!
//!     cargo run --release --locked -p makoto-learn --example sequence
//!
//! Add `-- --jsonl` for raw per-batch timings, in nanoseconds. The Rust
//! reference uses the ordinary hidden network API and a dense feedback loop
//! with the same coefficients. Its graph path materializes all per-vertex
//! readouts. This measures the benefit of the pooled and decoder fast paths,
//! including validation, allocations and deallocation. The Makoto example
//! drivers separately compare native generated programs with their teachers.
//! Fixture construction and byte-for-byte checks are outside the timers.
use makoto_learn::{
    fold::Node,
    hidden_graph::{Graph, Scope},
    sequence::{fit_graph, fit_tree, Decoder, Head},
};
use std::{hint::black_box, time::Instant};

const BATCHES: usize = 16;

fn batch<T>(calls: usize, run: &impl Fn() -> T) -> u128 {
    let start = Instant::now();
    for _ in 0..calls {
        drop(black_box(run()));
    }
    start.elapsed().as_nanos()
}

fn median(mut xs: [f64; BATCHES]) -> f64 {
    xs.sort_by(f64::total_cmp);
    (xs[BATCHES / 2 - 1] + xs[BATCHES / 2]) * 0.5
}

// Calibrate once after warmup, then keep the same iteration count across
// pairs. The cap limits total work on the slowest reference paths.
fn calls<T>(run: &impl Fn() -> T) -> usize {
    let mut n = 1;
    while n < 65536 && batch(n, run) < 2_000_000 {
        n *= 2;
    }
    n
}

fn train<T: PartialEq>(json: bool, name: &str, run: impl Fn() -> T) -> T {
    let model = run();
    let n = calls(&run);
    let ns: [u128; BATCHES] = std::array::from_fn(|_| batch(n, &run));
    assert!(run() == model);
    if json {
        println!(r#"{{"fit":"{name}","calls":{n},"batch_ns":{ns:?}}}"#);
    } else {
        println!(
            "Fit {name:40} {:10.2} µs",
            median(ns.map(|v| v as f64 / n as f64)) / 1000.0
        );
    }
    model
}

fn compare(
    json: bool,
    name: &str,
    expected: &[u8],
    reference: impl Fn() -> Vec<u8>,
    fast: impl Fn() -> Vec<u8>,
) {
    let check = || {
        assert_eq!(reference(), expected);
        assert_eq!(fast(), expected);
    };
    check();
    let n = calls(&fast).min(calls(&reference) * 8);
    let pairs: [(u128, u128); BATCHES] = std::array::from_fn(|i| {
        if i % 2 == 0 {
            (batch(n, &reference), batch(n, &fast))
        } else {
            let new = batch(n, &fast);
            (batch(n, &reference), new)
        }
    });
    check();
    let size = expected.len();
    if json {
        let pairs = pairs.map(|(a, b)| [a, b]);
        println!(
            r#"{{"predict":"{name}","calls":{n},"output_bytes":{size},"paired_batch_ns":{pairs:?}}}"#
        );
    } else {
        let a = median(pairs.map(|(a, _)| a as f64 / n as f64));
        let b = median(pairs.map(|(_, b)| b as f64 / n as f64));
        let ratio = median(pairs.map(|(a, b)| a as f64 / b as f64));
        println!("    {name:40} {a:10.1} → {b:10.1} ns   {ratio:6.2}×");
    }
}

fn project(head: &Head, features: &[u8]) -> u8 {
    let mut sum = head.bias;
    for (w, &x) in head.weights.iter().zip(features) {
        sum += w * i32::from(x);
    }
    sum.clamp(0, 255) as u8
}

// Evaluate every transition literally, even if a closed form exists.
fn dense(decoder: &Decoder, context: &[u8]) -> Vec<u8> {
    let n = project(&decoder.length, context) as usize;
    let width = decoder.initial.len();
    let mut out = Vec::with_capacity(n * width);
    let mut features = [0; 13]; // four hidden bytes, eight channels and one index
    features[..context.len()].copy_from_slice(context);
    for i in 0..n {
        let heads = if i == 0 {
            &decoder.initial
        } else {
            let end = context.len() + width;
            features[context.len()..end].copy_from_slice(&out[out.len() - width..]);
            features[end] = i as u8;
            &decoder.transition
        };
        out.extend(heads.iter().map(|head| project(head, &features)));
    }
    out
}

fn ring(n: usize, x: u8, bonus: Option<u8>) -> Graph {
    Graph {
        nodes: vec![vec![x]; n],
        edges: (0..n).map(|i| [i, (i + 1) % n]).collect(),
        edge_features: bonus.map(|b| vec![vec![b]; n]).unwrap_or_default(),
        root: 0,
    }
}

// Independent teacher formulas for uniform rings.
fn graph_rows(n: usize, x: u8, bonus: Option<u8>) -> Vec<Vec<u8>> {
    let total = (n * usize::from(x.saturating_add(bonus.unwrap_or(0)))).min(255) as u8;
    (0..total)
        .map(|i| match bonus {
            None => vec![total - i],
            Some(_) if i % 2 == 0 => vec![total, 0, i],
            Some(_) => vec![0, total, total.saturating_add(i)],
        })
        .collect()
}

fn graphs(json: bool, weighted: bool) {
    let name = if weighted {
        "weighted switch"
    } else {
        "countdown"
    };
    let cases = (0..16)
        .map(|i| (1 + i / 4, (i % 4) as u8, weighted.then_some((i / 4) as u8)))
        .collect::<Vec<_>>();
    let input = cases
        .iter()
        .map(|&(n, x, b)| ring(n, x, b))
        .collect::<Vec<_>>();
    let labels = cases
        .iter()
        .map(|&(n, x, b)| graph_rows(n, x, b))
        .collect::<Vec<_>>();
    let model = train(json, &format!("{name}, 16 graphs"), || {
        fit_graph(
            black_box(&input),
            black_box(&labels),
            1,
            usize::from(weighted),
            1,
            1,
            if weighted { 3 } else { 1 },
        )
        .unwrap()
        .remove(0)
    });
    for (g, expected) in input.iter().zip(&labels) {
        assert_eq!(model.predict(g).unwrap(), *expected);
    }
    for (n, x) in [(1, 0), (1, 255), (8, 7), (4096, 1)] {
        let bonus = weighted.then_some(if x == 0 { 0 } else { 3 });
        let g = ring(n, x, bonus);
        let expected = graph_rows(n, x, bonus);
        let reference = || {
            let rows = model.network.predict(black_box(&g), Scope::Nodes).unwrap();
            let total = rows.iter().fold(0u8, |v, r| v.saturating_add(r[0]));
            dense(&model.decoder, &[total])
        };
        let unit = if n == 1 { "vertex" } else { "vertices" };
        let label = format!("{name}, {n} {unit}, {} rows", expected.len());
        compare(json, &label, &expected.concat(), reference, || {
            model.predict_flat(black_box(&g)).unwrap()
        });
    }
}

fn append_chain(nodes: &mut Vec<Node>, n: usize, x: u8, y: u8) -> Vec<Vec<u8>> {
    for i in 0..n {
        let mut children = vec![None; 2];
        if i > 0 {
            children[i % 2] = Some(nodes.len() - 1);
        }
        nodes.push(Node {
            payload: vec![x.into(), y.into()],
            children,
        });
    }
    let have = (n * usize::from(x)).min(255) as u8;
    let want = (n * usize::from(y)).min(255) as u8;
    (0..have)
        .map(|i| vec![have - i, want.saturating_add(i)])
        .collect()
}

fn trees(json: bool) {
    let mut forest = vec![];
    let mut roots = vec![];
    let mut labels = vec![];
    for i in 0..16 {
        labels.push(append_chain(
            &mut forest,
            1 + i / 4,
            (i % 4) as u8,
            (i / 4) as u8,
        ));
        roots.push(forest.len() - 1);
    }
    let model = train(json, "transfer, 16 trees", || {
        fit_tree(black_box(&forest), &roots, black_box(&labels), 2, 2)
            .unwrap()
            .remove(0)
    });
    assert_eq!(
        model.predict_forest_flat(&forest, &roots).unwrap(),
        labels.iter().map(|ys| ys.concat()).collect::<Vec<_>>()
    );
    for (depth, x) in [(1, 0), (1, 255), (8, 7), (4096, 1), (262144, 1)] {
        let mut tree = Vec::with_capacity(depth);
        let expected = append_chain(&mut tree, depth, x, 3);
        let reference = || {
            dense(
                &model.decoder,
                &model.network.predict_root(black_box(&tree)).unwrap(),
            )
        };
        let label = format!("transfer, depth {depth}, {} rows", expected.len());
        compare(json, &label, &expected.concat(), reference, || {
            model.predict_flat(black_box(&tree)).unwrap()
        });
    }
}

fn main() {
    let json = std::env::args().any(|arg| arg == "--jsonl");
    graphs(json, false);
    graphs(json, true);
    trees(json);
}
