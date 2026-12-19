//! Emit a graph network on columnar node and edge features. Clip the
//! projected node state and each message separately, before aggregation.
use super::graph_emit::{activation, isolated_probe, supported};
use makoto_learn::{
    feature_graph::{Network, MAX_CHANNELS},
    graph::MAX_HOPS,
};
use std::fmt::Write;

pub(super) fn emit(
    model: &Network,
    names: &[&str],
    p: &str,
    teacher: &str,
) -> Result<String, String> {
    render(model, names, p, teacher, Strategy::Standard)
}

#[derive(Clone, Copy, PartialEq)]
enum Strategy {
    Standard,
    Gather,
    Propagate,
}

pub(super) fn alternative(
    model: &Network,
    names: &[&str],
    p: &str,
    teacher: &str,
) -> Result<Option<(&'static str, String)>, String> {
    let n = model.layers.len();
    let (name, strategy) = if n == 2 && model.layers[1].own == 0 {
        ("small-graph-gather", Strategy::Gather)
    } else if n > 2
        && model.layers[..n - 1]
            .iter()
            .all(|l| l.own == 0 && l.incoming == 1 && l.bias == 0)
    {
        ("saturating-scatter", Strategy::Propagate)
    } else {
        return Ok(None);
    };
    Ok(Some((name, render(model, names, p, teacher, strategy)?)))
}

fn render(
    model: &Network,
    names: &[&str],
    p: &str,
    teacher: &str,
    strategy: Strategy,
) -> Result<String, String> {
    let tiny = strategy == Strategy::Gather;
    let nodes = model.node_weights.len();
    let edges = model.edge_weights.len();
    if !(1..=MAX_CHANNELS).contains(&nodes)
        || edges > MAX_CHANNELS
        || names.len() != nodes + edges + 3
        || !(1..=MAX_HOPS).contains(&model.layers.len())
        || !model.layers.iter().all(supported)
        || !model
            .node_weights
            .iter()
            .chain(&model.edge_weights)
            .all(|w| (-2..=2).contains(w))
    {
        return Err("unsupported graph feature dimensions or coefficients".into());
    }

    let x = &names[..nodes];
    let (src, dst) = (names[nodes], names[nodes + 1]);
    let features = &names[nodes + 2..nodes + 2 + edges];
    let root = names[nodes + 2 + edges];
    let args = names[..names.len() - 1].join(", &");
    let fallback = format!("return {teacher}(&{args}, {root});");
    let base = x[0];
    let mut code = format!(
        "if {base}.len() > 4096 || {src}.len() > 4096 ||
         ({root} as usize) >= {base}.len() || {src}.len() != {dst}.len()"
    );
    for name in &x[1..] {
        write!(code, " || {base}.len() != {name}.len()").unwrap();
    }
    for name in features {
        write!(code, " || {src}.len() != {name}.len()").unwrap();
    }
    writeln!(code, " {{ {fallback} }}").unwrap();
    let graph = Columns {
        model,
        x,
        src,
        dst,
        features,
        root,
        p,
        fallback,
    };
    if strategy == Strategy::Propagate {
        // The first sum discards every initial state on an empty edge
        // list. Expose the final bias directly for contract replay.
        let y = model.layers.last().unwrap().bias.clamp(0, 255);
        writeln!(code, "if {src}.len() == 0 {{ return {y}u8; }}").unwrap();
    }
    if tiny {
        writeln!(code, "if {src}.len() <= 16 {{").unwrap();
        graph.gather(&mut code, Strategy::Gather);
        writeln!(code, "}} else {{").unwrap();
    }
    if model.layers.len() > 1 {
        writeln!(code, "if {base}.len() <= 64 {{").unwrap();
        graph.pass(&mut code, 64, strategy);
        writeln!(code, "}} else {{").unwrap();
        // An isolated root receives zero in every round. The composition
        // of clamped scalar affine maps is monotone (either direction),
        // so equal endpoints establish a constant on all initial bytes.
        let isolated = |state: i32| {
            model
                .layers
                .iter()
                .fold(state, |x, layer| (layer.own * x + layer.bias).clamp(0, 255))
        };
        let y = isolated(0);
        if y == isolated(255) {
            isolated_probe(&mut code, [base, src, dst, root], p, &graph.fallback, y);
        }
        graph.pass(&mut code, 4096, strategy);
        writeln!(code, "}}").unwrap();
    } else {
        graph.pass(&mut code, 4096, strategy);
    }
    if tiny {
        code.push('}');
    }
    Ok(code)
}

struct Columns<'a> {
    model: &'a Network,
    x: &'a [&'a str],
    src: &'a str,
    dst: &'a str,
    features: &'a [&'a str],
    root: &'a str,
    p: &'a str,
    fallback: String,
}

// Up to eight signed terms and an optional sender state fit in i32.
// A zero-weight channel still participates in the length checks.
fn project(
    code: &mut String,
    columns: &[&str],
    weights: &[i32],
    index: &str,
    state: Option<String>,
    name: &str,
) -> String {
    if weights.iter().all(|&w| w == 0) {
        return state.unwrap_or_else(|| "0u8".into());
    }
    // A single positive unit projection can use the byte directly.
    if state.is_none() && weights.iter().filter(|&&w| w != 0).count() == 1 {
        if let Some(i) = weights.iter().position(|&w| w == 1) {
            return format!("{}[{index}]", columns[i]);
        }
    }
    let mut terms = vec![];
    if let Some(x) = state {
        terms.push(format!("({x} as i32)"));
    }
    for (field, w) in columns.iter().zip(weights) {
        match *w {
            0 => {}
            1 => terms.push(format!("({field}[{index}] as i32)")),
            _ => terms.push(format!("({field}[{index}] as i32) * ({w}i32)")),
        }
    }
    writeln!(code, "let {name} = {};", terms.join(" + ")).unwrap();
    let lower = if weights.iter().any(|&w| w < 0) {
        format!("if {name} < 0 {{ 0u8 }} else ")
    } else {
        String::new()
    };
    format!("({lower}if {name} > 255 {{ 255u8 }} else {{ {name} as u8 }})")
}

impl Columns<'_> {
    fn state(&self, code: &mut String, k: usize, index: &str, name: &str) -> String {
        if k == 0 {
            project(code, self.x, &self.model.node_weights, index, None, name)
        } else {
            format!("{}states[{index}]", self.p)
        }
    }

    fn update(&self, code: &mut String, k: usize, index: &str, name: &str) -> String {
        let layer = &self.model.layers[k];
        let own = if layer.own == 0 {
            String::new()
        } else {
            self.state(code, k, index, &format!("{name}own"))
        };
        activation(code, layer, &own, &format!("{}sums[{index}]", self.p), name)
    }

    // For pure incoming sums all messages are nonnegative. Saturating
    // after each addition therefore gives the exact next byte state.
    // Alternate two byte buffers and skip the per-vertex update pass.
    fn propagate(&self, code: &mut String, capacity: usize) {
        let (p, src, dst, base, fallback) = (self.p, self.src, self.dst, self.x[0], &self.fallback);
        for k in 0..self.model.layers.len() - 1 {
            let i = format!("{p}i{k}");
            let u = format!("{p}u{k}");
            let v = format!("{p}v{k}");
            let target = format!("{p}pass{}", k % 2);
            let declare = if k < 2 { "let mut " } else { "" };
            writeln!(
                code,
                "
                {declare}{target} = [0u8; {capacity}];
                let mut {i}: usize = 0;
                while {i} < {src}.len()
                    invariant {i} <= {src}.len()
                    decreases {src}.len() - {i}
                {{
                    let {u} = {src}[{i}] as usize;
                    let {v} = {dst}[{i}] as usize;
                    if {u} >= {base}.len() || {v} >= {base}.len() {{ {fallback} }}"
            )
            .unwrap();
            let prior = if k == 0 {
                self.state(code, 0, &u, &format!("{p}initial"))
            } else {
                format!("{p}pass{}[{u}]", (k - 1) % 2)
            };
            let message = project(
                code,
                self.features,
                &self.model.edge_weights,
                &i,
                Some(prior),
                &format!("{p}edge{k}"),
            );
            let sum = format!("{p}sum{k}");
            writeln!(
                code,
                "
                    let {sum} = ({target}[{v}] as u16) + ({message} as u16);
                    {target}[{v}] = if {sum} > 255 {{ 255u8 }} else {{ {sum} as u8 }};
                    {i} = {i} + 1;
                }}"
            )
            .unwrap();
        }
        self.gather(code, Strategy::Propagate);
    }

    fn pass(&self, code: &mut String, capacity: usize, strategy: Strategy) {
        if strategy == Strategy::Propagate {
            self.propagate(code, capacity);
            return;
        }
        let (p, src, dst, base, fallback) = (self.p, self.src, self.dst, self.x[0], &self.fallback);
        let n = self.model.layers.len();
        if n > 1 {
            writeln!(code, "let mut {p}sums = [0u16; {capacity}];").unwrap();
        }
        if n > 2 {
            writeln!(code, "let mut {p}states = [0u8; {capacity}];").unwrap();
        }
        for k in 0..n - 1 {
            let i = format!("{p}i{k}");
            let u = format!("{p}u{k}");
            let v = format!("{p}v{k}");
            let old = format!("{p}old{k}");
            // The same 1020 saturation threshold as the scalar emitter is
            // sound because each message is clipped to a byte.
            writeln!(
                code,
                "
                let mut {i}: usize = 0;
                while {i} < {src}.len()
                    invariant {i} <= {src}.len()
                    decreases {src}.len() - {i}
                {{
                    let {u} = {src}[{i}] as usize;
                    let {v} = {dst}[{i}] as usize;
                    if {u} >= {base}.len() || {v} >= {base}.len() {{ {fallback} }}
                    let {old} = {p}sums[{v}];
                    if {old} < 1020 {{"
            )
            .unwrap();
            let prior = self.state(code, k, &u, &format!("{p}node{k}"));
            let message = project(
                code,
                self.features,
                &self.model.edge_weights,
                &i,
                Some(prior),
                &format!("{p}edge{k}"),
            );
            writeln!(
                code,
                "
                        {p}sums[{v}] = {old} + ({message} as u16);
                    }}
                    {i} = {i} + 1;
                }}"
            )
            .unwrap();
            if k + 2 == n {
                break;
            }

            // Reuse the state buffer only after reading every old message.
            let j = format!("{p}j{k}");
            writeln!(
                code,
                "
                let mut {j}: usize = 0;
                while {j} < {base}.len()
                    invariant {j} <= {base}.len()
                    decreases {base}.len() - {j}
                {{"
            )
            .unwrap();
            let value = self.update(code, k, &j, &format!("{p}next{k}"));
            writeln!(
                code,
                "
                    {p}states[{j}] = {value};
                    {p}sums[{j}] = 0u16;
                    {j} = {j} + 1;
                }}"
            )
            .unwrap();
        }

        self.gather(code, Strategy::Standard);
    }

    // On short edge lists, gathering a sender's neighborhood on demand
    // avoids clearing and writing the scatter buffer. Only the native
    // benchmark decides whether that tradeoff is useful for these inputs.
    fn sender(&self, code: &mut String, index: &str, name: &str) -> String {
        let (src, dst, base, fallback) = (self.src, self.dst, self.x[0], &self.fallback);
        let i = format!("{name}edge");
        let u = format!("{name}from");
        let sum = format!("{name}sum");
        writeln!(
            code,
            "
            let mut {sum} = 0u32;
            let mut {i}: usize = 0;
            while {i} < {src}.len()
                invariant {i} <= {src}.len()
                invariant {sum} <= 255 * {i}
                decreases {src}.len() - {i}
            {{
                if ({dst}[{i}] as usize) == {index} {{
                    let {u} = {src}[{i}] as usize;
                    if {u} >= {base}.len() {{ {fallback} }}"
        )
        .unwrap();
        let prior = self.state(code, 0, &u, &format!("{name}prior"));
        let message = project(
            code,
            self.features,
            &self.model.edge_weights,
            &i,
            Some(prior),
            &format!("{name}message"),
        );
        writeln!(
            code,
            "
                    {sum} = {sum} + ({message} as u32);
                }}
                {i} = {i} + 1;
            }}"
        )
        .unwrap();
        let layer = &self.model.layers[0];
        let own = if layer.own == 0 {
            String::new()
        } else {
            self.state(code, 0, index, &format!("{name}own"))
        };
        activation(code, layer, &own, &sum, name)
    }

    fn gather(&self, code: &mut String, strategy: Strategy) {
        let tiny = strategy == Strategy::Gather;
        let (p, src, dst, root, base, fallback) = (
            self.p,
            self.src,
            self.dst,
            self.root,
            self.x[0],
            &self.fallback,
        );
        let n = self.model.layers.len();
        // Only the selected root's final state is observable. Gather its
        // incoming messages directly from the penultimate sums, avoiding
        // a full update pass and an extra buffer for two-hop networks.
        let prior = |code: &mut String, index: &str, name: &str| {
            if tiny {
                self.sender(code, index, name)
            } else if strategy == Strategy::Propagate {
                format!("{p}pass{}[{index}]", (n - 2) % 2)
            } else if n == 1 {
                self.state(code, 0, index, name)
            } else {
                self.update(code, n - 2, index, name)
            }
        };
        let i = format!("{p}index");
        let u = format!("{p}from");
        writeln!(
            code,
            "
            let mut {p}total = 0u32;
            let mut {i}: usize = 0;
            while {i} < {src}.len()
                invariant {i} <= {src}.len()
                invariant {p}total <= 255 * {i}
                decreases {src}.len() - {i}
            {{"
        )
        .unwrap();
        if n == 1 || tiny {
            writeln!(
                code,
                "if ({dst}[{i}] as usize) >= {base}.len() ||
                ({src}[{i}] as usize) >= {base}.len() {{ {fallback} }}"
            )
            .unwrap();
        }
        writeln!(
            code,
            "
                if {dst}[{i}] == {root} {{
                    let {u} = {src}[{i}] as usize;
                    if {u} >= {base}.len() {{ {fallback} }}"
        )
        .unwrap();
        let state = prior(code, &u, &format!("{p}source"));
        let message = project(
            code,
            self.features,
            &self.model.edge_weights,
            &i,
            Some(state),
            &format!("{p}message"),
        );
        writeln!(
            code,
            "
                    {p}total = {p}total + ({message} as u32);
                }}
                {i} = {i} + 1;
            }}"
        )
        .unwrap();
        let last = &self.model.layers[n - 1];
        let own = if last.own == 0 {
            String::new()
        } else {
            prior(code, &format!("{root} as usize"), &format!("{p}root"))
        };
        let value = activation(
            code,
            last,
            &own,
            &format!("{p}total"),
            &format!("{p}answer"),
        );
        code.push_str(&value);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use makoto_core::{FnId, IntTy};
    use makoto_front::{check_linked_package_as, LanguageProfile, Options};
    use makoto_interp::{Interpreter, Outcome, Value};
    use makoto_learn::{feature_graph::Graph, graph::Layer};

    fn compare(network: &Network, graphs: &[Graph]) {
        let columns = |count: usize, prefix: &str| {
            (0..count)
                .map(|i| format!("{prefix}{i}"))
                .collect::<Vec<_>>()
        };
        let mut node_names = columns(network.node_weights.len(), "node");
        let edge_names = columns(network.edge_weights.len(), "edge");
        let mut params = node_names
            .iter()
            .map(|s| format!("{s}: &[u8]"))
            .collect::<Vec<_>>();
        params.extend(["src: &[u32]".into(), "dst: &[u32]".into()]);
        params.extend(edge_names.iter().map(|s| format!("{s}: &[u8]")));
        params.push("root: u32".into());
        node_names.extend(["src".into(), "dst".into()]);
        node_names.extend(edge_names);
        node_names.push("root".into());
        let names = node_names.iter().map(String::as_str).collect::<Vec<_>>();
        let params = params.join(", ");
        let standard = emit(network, &names, "learn", "fallback").unwrap();
        let variant = alternative(network, &names, "learn", "fallback")
            .unwrap()
            .map(|(_, code)| code);
        for body in std::iter::once(standard).chain(variant) {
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
            let check = |args: &[Value], expected: u8| {
                let run = interp
                    .run_function(id, args, &[], &mut std::io::sink())
                    .unwrap();
                assert!(run.contracts_ok());
                assert_eq!(
                    run.outcome,
                    Outcome::Returned(Value::int(expected.into(), IntTy::U8))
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
                let mut args: Vec<_> = (0..network.node_weights.len())
                    .map(|i| column(&g.nodes, i))
                    .collect();
                for i in 0..2 {
                    args.push(Value::Array(g.edges.iter().map(|e| index(e[i])).collect()));
                }
                for i in 0..network.edge_weights.len() {
                    args.push(column(&g.edge_features, i));
                }
                args.push(index(g.root));
                check(&args, network.predict(g).unwrap_or(239));
                // Length checks also guard channels whose learned weight is zero.
                args[0] = Value::Array(vec![Value::int(0, IntTy::U8); g.nodes.len() + 1]);
                check(&args, 239);
            }
        }
    }

    #[test]
    fn saturating_scatter_keeps_previous_round_and_clips_before_offsets() {
        let graphs = [4, 65].map(|n| {
            let mut edges = vec![[0, 1]; 17];
            edges.extend([[1, 1], [1, 2], [2, 3], [3, 0], [0, 3]]);
            Graph {
                nodes: (0..n).map(|i| vec![60, i as u8]).collect(),
                edge_features: (0..edges.len()).map(|i| vec![i as u8, 28]).collect(),
                edges,
                root: 3,
            }
        });
        let pass = Layer {
            own: 0,
            incoming: 1,
            bias: 0,
        };
        for depth in 3..=MAX_HOPS {
            let mut network = Network {
                node_weights: vec![2, -1],
                edge_weights: vec![1, -1],
                layers: vec![pass; depth],
            };
            network.layers[depth - 1] = Layer {
                own: -1,
                incoming: 1,
                bias: -3,
            };
            compare(&network, &graphs);
            network.layers[1].own = 1;
            assert!(alternative(&network, &[], "learn", "fallback")
                .unwrap()
                .is_none());
        }
    }

    #[test]
    fn small_graph_gather_matches_scatter_across_the_sixteen_edge_boundary() {
        let network = Network {
            node_weights: vec![2, -1],
            edge_weights: vec![-1, 1],
            layers: vec![
                Layer {
                    own: 1,
                    incoming: 2,
                    bias: -7,
                },
                Layer {
                    own: 0,
                    incoming: -1,
                    bias: 129,
                },
            ],
        };
        let graphs = [0, 1, 4, 16, 17, 63].map(|count| Graph {
            nodes: vec![vec![17, 2], vec![1, 2], vec![14, 21]],
            edges: (0..count)
                .map(|i| [[0, 1], [1, 2], [2, 0], [1, 1]][i % 4])
                .collect(),
            edge_features: (0..count).map(|j| vec![j as u8, 2]).collect(),
            root: 2,
        });
        compare(&network, &graphs);
        let mut invalid = graphs[2].clone();
        invalid.edges[3] = [3, 0];
        compare(&network, &[invalid]);
    }

    #[test]
    fn signed_features_and_clipping_match_the_fitter_at_every_depth() {
        let graphs = [4, 65].map(|n| {
            let mut edges = vec![[0, 1]; 9];
            edges.extend([[1, 2], [2, 3], [3, 1], [1, 3], [3, 3]]);
            let nodes = (0..n).map(|i| vec![210, i as u8 * 3]).collect();
            let edge_features = (0..edges.len()).map(|i| vec![i as u8 * 14, 85]).collect();
            Graph {
                nodes,
                edges,
                edge_features,
                root: 3,
            }
        });
        for depth in 1..=MAX_HOPS {
            let network = Network {
                node_weights: vec![2, -1],
                edge_weights: vec![1, -2],
                layers: [
                    Layer {
                        own: -1,
                        incoming: 1,
                        bias: 29,
                    },
                    Layer {
                        own: 2,
                        incoming: -1,
                        bias: -50,
                    },
                ]
                .into_iter()
                .cycle()
                .take(depth)
                .collect(),
            };
            compare(&network, &graphs);
        }
    }

    #[test]
    fn maximum_width_channels_include_signed_terms_and_reject_invalid_dimensions() {
        let mut network = Network {
            node_weights: vec![2, 1, -1, -2, 2, 2, 1, -1],
            edge_weights: vec![2, 2, 1, -1, -1, -2, 2, 1],
            layers: vec![Layer {
                own: 1,
                incoming: 1,
                bias: -83,
            }],
        };
        let g = Graph {
            nodes: vec![vec![5, 9, 20, 2, 7, 8, 0, 3], vec![0; 8]],
            edges: vec![[0, 1], [0, 1]],
            edge_features: vec![vec![10; 8], vec![2; 8]],
            root: 1,
        };
        assert_eq!(network.predict(&g), Some(9));
        compare(&network, &[g]);
        let names = ["x"; 2 * MAX_CHANNELS + 3];
        assert!(emit(&network, &names[1..], "learn", "fallback").is_err());
        network.edge_weights[0] = 3;
        assert!(emit(&network, &names, "learn", "fallback").is_err());
        network.edge_weights[0] = 0;
        network.node_weights.push(1);
        assert!(emit(&network, &["x"; 2 * MAX_CHANNELS + 4], "learn", "fallback").is_err());
    }

    #[test]
    fn no_edge_channels_and_constant_isolated_result_preserve_fallback() {
        let network = Network {
            node_weights: vec![0, 1],
            edge_weights: vec![],
            layers: vec![
                Layer {
                    own: 0,
                    incoming: 1,
                    bias: 13,
                },
                Layer {
                    own: -2,
                    incoming: 1,
                    bias: 65,
                },
            ],
        };
        let graphs = [
            vec![],
            vec![[99, 1]],
            vec![[0, 1], [1, 2]],
            vec![[1, 2], [99, 1]],
        ]
        .map(|edges| Graph {
            nodes: vec![vec![20, 14]; 65],
            edges,
            edge_features: vec![],
            root: 2,
        });
        compare(&network, &graphs);
    }
}
