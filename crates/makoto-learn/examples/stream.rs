//! Rust benchmark for machine-sized sequence lengths.
//!
//!     cargo run --release --locked -p makoto-learn --example stream
//!
//! Add `-- --jsonl` to save 16 raw batches in nanoseconds for each workload.
//! Paired inference timings alternate the order of two ways to materialize
//! the same stream. Both encode the complete input. The reference consumes
//! individual rows from the iterator into a pre-sized buffer. The bulk path
//! can copy blocks when the recurrent state and index phase repeat exactly.
//! Every output is checked against an independent formula outside the timers.
//! Model fitting includes the free-running error check. Fixture construction
//! is outside the measurement. The native Makoto benchmarks are separate.
use makoto_learn::{
    fold::Node,
    hidden_graph::Graph,
    sequence::stream::{fit_graph, fit_tree, Rows, Source},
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

fn measure<'a>(json: bool, name: &str, expected: &[u8], stream: impl Fn() -> Rows<'a>) {
    let reference = || {
        let mut bytes = Vec::with_capacity(expected.len());
        for row in stream() {
            bytes.extend_from_slice(row.as_ref());
        }
        bytes
    };
    let bulk = || stream().try_collect_flat().unwrap();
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

fn graph(n: usize, x: u8) -> Graph {
    Graph {
        nodes: vec![vec![x]; n],
        edges: vec![[0, 0]],
        edge_features: vec![],
        root: 0,
    }
}

fn pulse(x: u8, count: usize) -> Vec<u8> {
    (0..count).map(|i| if i % 2 == 0 { x } else { 0 }).collect()
}

fn scalar(bytes: Vec<u8>) -> Vec<Vec<u8>> {
    bytes.into_iter().map(|x| vec![x]).collect()
}

fn graph_workloads(json: bool) {
    let cases = [(6, 0), (0, 5), (3, 2), (5, 7), (2, 12), (17, 257)];
    let inputs = cases.map(|(x, _)| graph(1, x));
    let horizons = cases.map(|(_, n)| n);
    let labels = cases.map(|(x, n)| scalar(pulse(x, n)));
    let model = train(json, "graph pulse", || {
        fit_graph(
            black_box(&inputs),
            black_box(&labels),
            1,
            0,
            1,
            1,
            1,
            Some(&horizons),
        )
        .unwrap()
        .remove(0)
    });
    assert_eq!(model.count.source, Source::Horizon);
    let g = graph(1, 51);
    for n in [0, 257, 65537, 1_048_577] {
        measure(
            json,
            &format!("graph pulse, {n} rows"),
            &pulse(51, n),
            || model.stream(black_box(&g), Some(black_box(n))).unwrap(),
        );
    }
    let mut long = model.stream(&g, Some(usize::MAX)).unwrap();
    assert_eq!(long.len(), usize::MAX);
    assert_eq!(long.nth(usize::MAX - 1).unwrap().as_ref(), [51]);

    // Same encoder, no external horizon. Isolated vertices contribute
    // to the raw length sum while only the self-loop sends a message.
    let cases = [(3, 0), (1, 7), (3, 2), (8, 4), (1, 2)];
    let inputs = cases.map(|(n, x)| graph(n, x));
    let labels = cases.map(|(n, x)| scalar(pulse(x, n * usize::from(x))));
    let model = train(json, "graph feature sum", || {
        fit_graph(black_box(&inputs), black_box(&labels), 1, 0, 1, 1, 1, None)
            .unwrap()
            .remove(0)
    });
    assert_eq!(model.count.source, Source::Feature(0));
    let g = graph(4096, 19);
    measure(
        json,
        "graph feature sum, 77824 rows",
        &pulse(19, 4096 * 19),
        || model.stream(black_box(&g), None).unwrap(),
    );

    // The marker at index zero differs from the values at multiples
    // of 256. The block optimization has to preserve that transient.
    let positions = |n: usize| {
        (0..n)
            .map(|i| if i == 0 { 201 } else { i as u8 })
            .collect::<Vec<_>>()
    };
    let horizons = [1, 258, 513];
    let inputs = horizons.map(|_| graph(1, 42));
    let labels = horizons.map(|n| scalar(positions(n)));
    let model = train(json, "graph position", || {
        fit_graph(
            black_box(&inputs),
            black_box(&labels),
            1,
            0,
            1,
            1,
            1,
            Some(&horizons),
        )
        .unwrap()
        .remove(0)
    });
    assert_eq!(model.decoder.transition[0].weights, [0, 0, 1]);
    measure(
        json,
        "graph position, 70000 rows",
        &positions(70000),
        || model.stream(black_box(&inputs[0]), Some(70000)).unwrap(),
    );
    assert_eq!(
        model
            .stream(&inputs[0], Some(usize::MAX))
            .unwrap()
            .last()
            .unwrap()
            .as_ref(),
        [254]
    );
}

fn chain(nodes: &mut Vec<Node>, depth: usize, a: u8, b: u8) {
    for i in 0..depth {
        let mut children = vec![None; 2];
        if i != 0 {
            children[i % 2] = Some(nodes.len() - 1);
        }
        let payload = if i == 0 {
            vec![a.into(), b.into()]
        } else {
            vec![0, 0]
        };
        nodes.push(Node { payload, children });
    }
}
fn swap(a: u8, b: u8, count: usize) -> Vec<Vec<u8>> {
    (0..count)
        .map(|i| if i % 2 == 0 { vec![a, b] } else { vec![b, a] })
        .collect()
}

fn tree_workloads(json: bool) {
    let cases = [(8, 7, 0), (0, 5, 3), (3, 2, 7), (5, 10, 5), (12, 7, 260)];
    let horizons = cases.map(|(_, _, n)| n);
    let mut nodes = vec![];
    let mut roots = vec![];
    let labels = cases.map(|(a, b, n)| {
        chain(&mut nodes, roots.len() + 1, a, b);
        roots.push(nodes.len() - 1);
        swap(a, b, n)
    });
    let model = train(json, "tree swap", || {
        fit_tree(
            black_box(&nodes),
            &roots,
            black_box(&labels),
            2,
            2,
            Some(&horizons),
        )
        .unwrap()
        .remove(0)
    });
    assert_eq!(model.count.source, Source::Horizon);
    for (depth, n) in [(1, 1), (1, 65537), (4096, 70000), (262144, 65537)] {
        let mut tree = Vec::with_capacity(depth);
        chain(&mut tree, depth, 22, 93);
        let expected = swap(22, 93, n).concat();
        measure(
            json,
            &format!("tree swap, depth {depth}, {n} rows"),
            &expected,
            || model.stream(black_box(&tree), Some(black_box(n))).unwrap(),
        );
    }
    let labels = cases
        .iter()
        .enumerate()
        .map(|(i, &(a, b, _))| swap(a, b, i + 1))
        .collect::<Vec<_>>();
    let model = train(json, "tree node count", || {
        fit_tree(black_box(&nodes), &roots, black_box(&labels), 2, 2, None)
            .unwrap()
            .remove(0)
    });
    assert_eq!(model.count.source, Source::Nodes);
    let mut tree = vec![];
    chain(&mut tree, 262144, 19, 27);
    measure(
        json,
        "tree node count, 262144 rows",
        &swap(19, 27, 262144).concat(),
        || model.stream(black_box(&tree), None).unwrap(),
    );
}

fn main() {
    let json = std::env::args().any(|x| x == "--jsonl");
    graph_workloads(json);
    tree_workloads(json);
}
