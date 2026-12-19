use super::*;
use makoto_core::{FnId, IntTy};
use makoto_front::{check_linked_package_as, LanguageProfile, Options};
use makoto_interp::{Interpreter, Outcome, Value};
use makoto_learn::hidden_graph::Graph;

// Check actual emitted Makoto against the independent Rust predictor.
// A visible fallback answer catches skipped checks on malformed slices.
fn compare(net: &Network, graphs: &[Graph]) {
    let n = net.node_weights[0].len();
    let e = net.edge_weights[0].len();
    let names: Vec<_> = (0..n + e + 3).map(|j| format!("arg{j}")).collect();
    let params = names
        .iter()
        .enumerate()
        .map(|(j, s)| {
            let ty = if j == n + e + 2 {
                "u32"
            } else if j == n || j == n + 1 {
                "&[u32]"
            } else {
                "&[u8]"
            };
            format!("{s}: {ty}")
        })
        .collect::<Vec<_>>()
        .join(", ");
    let args: Vec<_> = names.iter().map(String::as_str).collect();
    let body = emit(net, &args, "learn", "fallback").unwrap();
    let direct = small_graphs(net, &args, "learn", "fallback").unwrap();
    for body in std::iter::once(body).chain(direct.map(|(_, body)| body)) {
        let source = format!(
            "fn fallback({params}) -> u8 {{ 239 }}
        fn fitted({params}) -> u8 {{ {body} }}
        fn main() {{}}"
        );
        let p = check_linked_package_as(
            LanguageProfile::V0_1,
            &[("src/main.mkt", source.as_bytes())],
            &Options::default(),
            &[],
        )
        .unwrap()
        .program;
        let id = FnId(p.fns.iter().position(|f| f.name.name == "fitted").unwrap() as u32);
        let interp = Interpreter::new(&p).unwrap();
        let check = |args: &[Value], y: u8| {
            let run = interp
                .run_function(id, args, &[], &mut std::io::sink())
                .unwrap();
            assert!(run.contracts_ok());
            assert_eq!(
                run.outcome,
                Outcome::Returned(Value::int(y.into(), IntTy::U8))
            );
        };
        let index = |v: usize| Value::int(v as i128, IntTy::U32);
        let column = |rows: &[Vec<u8>], i: usize| {
            Value::Array(
                rows.iter()
                    .map(|r| Value::int(r[i].into(), IntTy::U8))
                    .collect(),
            )
        };
        for g in graphs {
            let mut args: Vec<_> = (0..n).map(|i| column(&g.nodes, i)).collect();
            for i in 0..2 {
                args.push(Value::Array(
                    g.edges.iter().map(|edge| index(edge[i])).collect(),
                ));
            }
            args.extend((0..e).map(|i| column(&g.edge_features, i)));
            args.push(index(g.root));
            check(&args, net.predict(g).unwrap_or(239));
            if e > 0 {
                args[n + 2] = Value::Array(vec![Value::int(1, IntTy::U8); g.edges.len() + 1]);
                check(&args, 239);
            }
        }
    }
}

fn pass(width: usize, depth: usize) -> Network {
    let identity: Vec<Vec<i32>> = (0..width)
        .map(|i| (0..width).map(|j| i32::from(i == j)).collect())
        .collect();
    Network {
        node_weights: identity.clone(),
        edge_weights: vec![vec![]; width],
        layers: vec![
            Layer {
                own: vec![vec![0; width]; width],
                incoming: identity,
                bias: vec![0; width],
            };
            depth
        ],
        readout: (0..width).map(|i| i32::from(i == 0)).collect(),
        bias: 0,
    }
}

#[test]
fn cross_channel_cancellation_retains_large_parallel_sums() {
    let mut model = pass(2, 2);
    model.layers[0].incoming[0] = vec![1, -1];
    // The two totals both exceed u16::MAX. Their difference is only 42.
    let g = Graph {
        nodes: vec![vec![255, 255], vec![0, 0], vec![0, 0], vec![83, 41]],
        edges: std::iter::repeat_n([0, 1], 300)
            .chain([[3, 1], [1, 2]])
            .collect(),
        edge_features: vec![],
        root: 2,
    };
    assert_eq!(model.predict(&g), Some(42));
    compare(&model, &[g]);
}

#[test]
fn recurrent_crossed_updates_read_the_previous_vector() {
    let mut net = pass(4, 8);
    net.node_weights[3] = vec![1, 0, -2, 1];
    net.edge_weights = vec![vec![1, -1], vec![-2, 1], vec![0, 1], vec![1, 0]];
    net.readout = vec![1, -1, 2, -1];
    net.bias = 43;
    // Rotate all channels synchronously across five equal interior
    // layers. A sequential in-place update would lose the first channel.
    for layer in &mut net.layers[1..6] {
        layer.own = layer.incoming.clone();
        layer.own.rotate_right(1);
        layer.incoming = vec![vec![0; 4]; 4];
        layer.bias = vec![-2, 0, 1, -1];
    }
    net.layers[7].own[2] = vec![1, -1, 0, 0];
    let graphs = [4, 64, 65].map(|size| {
        let mut nodes = vec![vec![4, 1, 7, 3]; size];
        nodes[0] = vec![52, 37, 28, 11];
        Graph {
            nodes,
            edges: vec![[0, 1], [1, 2], [2, 3], [3, 3], [3, 1]],
            edge_features: vec![vec![4, 1], vec![5, 2], vec![1, 3], vec![1, 1], vec![2, 1]],
            root: 3,
        }
    });
    compare(&net, &graphs);
}

#[test]
fn signed_projections_parallel_edges_and_invalid_endpoints_at_all_depths() {
    let mut net = pass(2, 8);
    net.node_weights = vec![vec![1, 2], vec![1, -1]];
    net.edge_weights = vec![vec![1, -1], vec![1, 0]];
    net.readout = vec![1, -1];
    let g = Graph {
        nodes: vec![vec![198, 32], vec![9, 11], vec![1, 0]],
        edges: vec![[0, 1], [0, 1], [1, 2], [2, 0]],
        edge_features: vec![vec![5, 73], vec![9, 64], vec![8, 4], vec![2, 3]],
        root: 2,
    };
    let mut invalid = g.clone();
    invalid.edges.push([3, 0]);
    invalid.edge_features.push(vec![0, 0]);
    let graphs = [g, invalid];
    while !net.layers.is_empty() {
        compare(&net, &graphs);
        net.layers.pop();
    }
}

#[test]
fn isolation_depends_on_self_weights_and_preserves_endpoint_checks() {
    let mut net = pass(2, 2);
    net.layers[0].bias = vec![31, -3];
    net.layers[1].own[1] = vec![2, 1];
    net.readout = vec![0, 1];
    let graphs = [vec![], vec![[0, 1]], vec![[0, 1], [1, 99]], vec![[99, 64]]].map(|edges| Graph {
        nodes: vec![vec![11, 14]; 65],
        root: 64,
        edges,
        edge_features: vec![],
    });
    assert_eq!(isolated_output(&net), Some(62));
    compare(&net, &graphs);
    net.layers[0].own[0][1] = 1;
    assert_eq!(isolated_output(&net), None);
    compare(&net, &graphs);
}

#[test]
fn malformed_shapes_and_weights_do_not_emit() {
    let mut net = pass(2, 2);
    let names = ["base", "extra", "src", "dst", "root"];
    assert!(emit(&net, &names[..4], "learn", "fallback").is_err());
    net.layers[0].own[1][1] = -3;
    assert!(emit(&net, &names, "learn", "fallback").is_err());
    net.layers[0].own[1][1] = -1;
    net.node_weights.clear();
    assert!(emit(&net, &names, "learn", "fallback").is_err());
}

#[test]
fn two_hop_gather_crosses_the_sixteen_edge_boundary() {
    let mut net = pass(2, 2);
    net.edge_weights = vec![vec![1, -1], vec![1, 0]];
    net.layers[0].own[1][0] = 1;
    net.layers[0].incoming[1][0] = -1;
    net.layers[1].incoming[0][1] = -1;
    net.bias = 40;
    let names = ["a", "b", "src", "dst", "gain", "loss", "root"];
    assert!(small_graphs(&net, &names, "learn", "fallback")
        .unwrap()
        .is_some());
    let graphs = [0, 1, 3, 16, 17].map(|n| Graph {
        nodes: vec![vec![17, 9], vec![2, 11], vec![7, 9]],
        edges: (0..n)
            .map(|j| [[0, 1], [1, 2], [2, 0], [2, 2]][j % 4])
            .collect(),
        edge_features: (0..n).map(|j| vec![j as u8, 2]).collect(),
        root: 2,
    });
    compare(&net, &graphs);
    net.layers[1].own[0][1] = 1;
    assert!(small_graphs(&net, &names, "learn", "fallback")
        .unwrap()
        .is_none());
}

#[test]
fn a_delay_line_forgets_isolated_inputs_after_two_hops() {
    let mut net = pass(2, 2);
    net.readout = vec![1, 1];
    for layer in &mut net.layers {
        layer.own[1][0] = 1;
        layer.incoming[1][1] = 0;
    }
    assert_eq!(isolated_output(&net), Some(0));
    net.layers.pop();
    assert_eq!(isolated_output(&net), None);
}
