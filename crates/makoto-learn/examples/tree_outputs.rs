//! Release benchmark for fitting and predicting several subtree outputs.
//! Run with cargo run --release -p makoto-learn --example tree_outputs.
use makoto_learn::{fold::Node, hidden_fold::fit_multi};
use std::{hint::black_box, time::Instant};

// Observe signed payloads, including both positive and negative clipping.
// A distinct offset changes all payloads between training and evaluation.
fn node(i: usize, fields: usize, offset: usize, children: [Option<usize>; 2]) -> Node {
    let payload = (0..fields)
        .map(|j| {
            let key = (i + offset) * (31 + 12 * j) + 137 * j;
            match key % 101 {
                0 => 300,
                1 => -300,
                _ => (key % (55 + 6 * j)) as i64 - (27 + 3 * j) as i64,
            }
        })
        .collect();
    Node {
        payload,
        children: children.to_vec(),
    }
}

// Add leaves first and reduce each adjacent pair until a single root remains.
fn balanced(leaves: usize, fields: usize, offset: usize) -> Vec<Node> {
    let mut nodes: Vec<_> = (0..leaves)
        .map(|i| node(i, fields, offset, [None; 2]))
        .collect();
    for i in 0..leaves - 1 {
        nodes.push(node(
            nodes.len(),
            fields,
            offset,
            [Some(2 * i), Some(2 * i + 1)],
        ));
    }
    nodes
}

fn zigzag(depth: usize, fields: usize) -> Vec<Node> {
    (0..depth)
        .map(|i| {
            let mut child = [None; 2];
            child[i % 2] = i.checked_sub(1);
            node(i, fields, 991, child)
        })
        .collect()
}

// Independent reference. The first half of each row records a clipped
// subtotal per field. The remaining outputs compare adjacent totals,
// or double the subtotal when only one field is present.
fn reference(nodes: &[Node], fields: usize) -> Vec<u8> {
    let stride = 2 * fields;
    let mut expected = vec![0u8; stride * nodes.len()];
    for (i, node) in nodes.iter().enumerate() {
        let start = stride * i;
        for j in 0..fields {
            let child_sum: i64 = node
                .children
                .iter()
                .flatten()
                .map(|&k| i64::from(expected[stride * k + j]))
                .sum();
            expected[start + j] = (node.payload[j] + child_sum).clamp(0, 255) as u8;
        }
        for j in 0..fields {
            let own = expected[start + j];
            let next = expected[start + (j + 1) % fields];
            expected[start + fields + j] = if fields == 1 {
                own.saturating_mul(2)
            } else {
                own.saturating_sub(next)
            };
        }
    }
    expected
}

fn timed<T>(name: &str, run: impl Fn() -> T, check: impl Fn(&T)) {
    check(&run()); // warm up
    let mut samples = [0; 9];
    for t in &mut samples {
        let start = Instant::now();
        let result = black_box(run());
        *t = start.elapsed().as_nanos();
        check(&result);
    }
    samples.sort_unstable();
    println!("{name:<60} {:9.3} ms", samples[4] as f64 / 1e6);
}

fn main() {
    for (fields, width) in [(1, 1), (2, 2), (3, 3), (4, 4), (2, 4)] {
        let outputs = 2 * fields;
        let label = format!("{width} hidden, {outputs} outputs");
        let train = balanced(64, fields, 5);
        let flat = reference(&train, fields);
        let labels: Vec<_> = flat.chunks_exact(outputs).map(<[u8]>::to_vec).collect();
        let fit = || fit_multi(black_box(&train), black_box(&labels), width).unwrap();
        timed(&format!("Fit 127 nodes, {label}"), fit, |net| {
            assert_eq!(net.predict(&train).unwrap(), labels);
        });
        let model = fit();
        for (shape, nodes) in [
            ("balanced 4095 nodes", balanced(2048, fields, 2027)),
            ("zigzag depth 262144", zigzag(262144, fields)),
        ] {
            let expected = reference(&nodes, fields);
            timed(
                &format!("Predict root, {shape}, {label}"),
                || model.predict_root(black_box(&nodes)).unwrap(),
                |result| assert_eq!(result.as_slice(), &expected[expected.len() - outputs..]),
            );
            timed(
                &format!("Predict all, {shape}, {label}"),
                || model.predict_flat(black_box(&nodes)).unwrap(),
                |result| assert!(result == &expected, "incorrect per-node output"),
            );
        }
    }
}
