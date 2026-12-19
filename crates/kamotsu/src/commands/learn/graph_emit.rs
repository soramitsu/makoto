//! Lower the learned graph layers to synchronous scatter and update passes.
//! The final layer only needs the queried vertex. Its incoming edges consume
//! the preceding layer's activations directly, saving a full update pass.
use makoto_learn::graph::{Graph, Layer, Network, MAX_HOPS};
use makoto_learn::Bounds;
use std::fmt::Write;

const BYTE: Bounds = Bounds { min: 0, max: 255 };

// Once the incoming sum reaches 1020, adding more positive messages cannot
// change a clamped byte. The smallest positive response is 1020 - 2*255 -
// 255 = 255, and the largest negative response is -1020 + 2*255 + 255 < 0.
// Enforce the coefficient envelope here independently of the trainer.
pub(super) fn supported(layer: &Layer) -> bool {
    (-2..=2).contains(&layer.own)
        && (-2..=2).contains(&layer.incoming)
        && layer.incoming != 0
        && (-255..=255).contains(&layer.bias)
}

// Both operands are byte states or sums of at most 4096 byte states, so
// products and the signed sum fit comfortably in i32.
pub(super) fn activation(
    code: &mut String,
    layer: &Layer,
    own: &str,
    incoming: &str,
    name: &str,
) -> String {
    let mut terms = vec![];
    for (weight, value) in [(layer.own, own), (layer.incoming, incoming)] {
        match weight {
            0 => {}
            1 => terms.push(format!("({value} as i32)")),
            w => terms.push(format!("({value} as i32) * ({w}i32)")),
        }
    }
    if layer.bias != 0 {
        terms.push(format!("({}i32)", layer.bias));
    }
    writeln!(code, "let {name} = {};", terms.join(" + ")).unwrap();
    let lower = if layer.own < 0 || layer.incoming < 0 || layer.bias < 0 {
        format!("if {name} < 0 {{ 0u8 }} else ")
    } else {
        String::new()
    };
    format!("({lower}if {name} > 255 {{ 255u8 }} else {{ {name} as u8 }})")
}

pub(super) fn emit(
    model: &Network,
    names: &[&str],
    p: &str,
    teacher: &str,
) -> Result<String, String> {
    let [nodes, src, dst, root] = names else {
        return Err("expected four graph arguments".into());
    };
    let n = model.layers.len();
    if !(1..=MAX_HOPS).contains(&n)
        || !model.layers.iter().all(supported)
        || model.readout.weights.len() != n + 1
    {
        return Err("unsupported graph network dimensions or coefficients".into());
    }

    let fallback = format!("return {teacher}(&{nodes}, &{src}, &{dst}, {root});");
    let mut code = format!(
        "if {nodes}.len() > 4096 || {src}.len() > 4096
         || {src}.len() != {dst}.len() || ({root} as usize) >= {nodes}.len() {{ {fallback} }}\n"
    );
    // An empty edge list can bypass all the buffers. Expose the constant
    // when proving it would otherwise require following state through
    // intermediate arrays or an affine readout.
    let isolated = isolated_output(model);
    if let Some(y) = isolated {
        if model.layers[n - 1].own != 0 || !final_state_only(model) {
            writeln!(code, "if {src}.len() == 0 {{ return {y}u8; }}").unwrap();
        }
    }
    // Avoid clearing a 4096-entry workspace on small graphs. Both paths
    // run the same learned parameters on every vertex and preserve all edges.
    let full = pass(model, [nodes, src, dst, root], p, &fallback, 4096, isolated)?;
    if n > 1 {
        let small = pass(model, [nodes, src, dst, root], p, &fallback, 64, None)?;
        writeln!(
            code,
            "if {nodes}.len() <= 64 {{ {small} }} else {{ {full} }}"
        )
        .unwrap();
    } else {
        code.push_str(&full);
    }
    Ok(code)
}

pub(super) fn final_state_only(model: &Network) -> bool {
    let n = model.layers.len();
    model.divisor == 1
        && model.readout.bias == 0
        && model.readout.weights[n] == 1
        && model.readout.weights[..n].iter().all(|w| *w == 0)
}

// If the root has no incoming edges, it evolves independently of every
// other vertex. Exhaustively check its byte-sized domain, including all
// skip connections. No observation from the teacher enters this test.
fn isolated_output(model: &Network) -> Option<i32> {
    if model.layers.len() < 2 {
        return None;
    }
    let mut g = Graph {
        nodes: vec![0],
        edges: vec![],
        root: 0,
    };
    let y = model.predict(&g, BYTE)?;
    for x in 1..=u8::MAX {
        g.nodes[0] = x;
        if model.predict(&g, BYTE)? != y {
            return None;
        }
    }
    Some(y as i32)
}

pub(super) fn isolated_probe(
    code: &mut String,
    [nodes, src, dst, root]: [&str; 4],
    p: &str,
    fallback: &str,
    isolated: i32,
) {
    // On a large graph, avoid clearing the workspace and scattering messages
    // if the root receives nothing and has a known constant prediction.
    // Stop probing at the first incoming edge. The scatter then rechecks all
    // endpoints, including any invalid ones after the probe stopped.
    let isolated = isolated.clamp(0, 255);
    let i = format!("{p}probe");
    writeln!(
        code,
        "let mut {i}: usize = 0;
            let mut {p}found = false;
            while {i} < {src}.len() && !{p}found
                invariant {i} <= {src}.len()
                decreases {src}.len() - {i}
            {{
                {p}found = {dst}[{i}] == {root};
                if ({src}[{i}] as usize) >= {nodes}.len()
                    || ({dst}[{i}] as usize) >= {nodes}.len() {{ {fallback} }}
                {i} = {i} + 1;
            }}
            if !{p}found {{ return {isolated}u8; }}"
    )
    .unwrap();
}

fn pass(
    model: &Network,
    [nodes, src, dst, root]: [&str; 4],
    p: &str,
    fallback: &str,
    capacity: usize,
    isolated: Option<i32>,
) -> Result<String, String> {
    let mut code = String::new();
    let n = model.layers.len();
    let sums = format!("{p}sums");
    let states = format!("{p}states");
    let last = &model.layers[n - 1];
    if let Some(y) = isolated {
        isolated_probe(&mut code, [nodes, src, dst, root], p, fallback, y);
    }
    if n > 1 {
        writeln!(code, "let mut {sums} = [0u16; {capacity}];").unwrap();
    }
    if n > 2 {
        writeln!(code, "let mut {states} = [0u8; {capacity}];").unwrap();
    }

    let vertex = format!("{root} as usize");
    let mut features = vec![format!("({nodes}[{vertex}] as i64)")];
    let mut input = nodes;
    for (k, layer) in model.layers.iter().enumerate().take(n - 1) {
        let (i, u, v, old) = (
            format!("{p}i{k}"),
            format!("{p}u{k}"),
            format!("{p}v{k}"),
            format!("{p}old{k}"),
        );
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
                if {u} >= {nodes}.len() || {v} >= {nodes}.len() {{ {fallback} }}
                let {old} = {sums}[{v}];
                if {old} < 1020 {{
                    {sums}[{v}] = {old} + ({input}[{u}] as u16);
                }}
                {i} = {i} + 1;
            }}"
        )
        .unwrap();

        if k + 2 == n {
            break;
        }
        // All messages are collected before overwriting any node. Save
        // root states needed by skip connections across later updates.
        let j = format!("{p}j{k}");
        writeln!(
            code,
            "
            let mut {j}: usize = 0;
            while {j} < {nodes}.len()
                invariant {j} <= {nodes}.len()
                decreases {nodes}.len() - {j}
            {{"
        )
        .unwrap();
        let value = activation(
            &mut code,
            layer,
            &format!("{input}[{j}]"),
            &format!("{sums}[{j}]"),
            &format!("{p}x{k}"),
        );
        writeln!(
            code,
            "
                {states}[{j}] = {value};
                {sums}[{j}] = 0u16;
                {j} = {j} + 1;
            }}"
        )
        .unwrap();
        input = &states;
        let name = format!("{p}skip{k}");
        if model.readout.weights[k + 1] != 0 {
            writeln!(code, "let {name} = {input}[{vertex}];").unwrap();
        }
        features.push(format!("({name} as i64)"));
    }

    let previous = |code: &mut String, idx: &str, local: &str| {
        let own = format!("{input}[{idx}]");
        if n == 1 {
            own
        } else {
            activation(
                code,
                &model.layers[n - 2],
                &own,
                &format!("{sums}[{idx}]"),
                local,
            )
        }
    };
    let (i, u, v, sum) = (
        format!("{p}edge"),
        format!("{p}from"),
        format!("{p}to"),
        format!("{p}total"),
    );
    let edge = if n == 1 {
        format!(
            "let {u} = {src}[{i}] as usize;
            let {v} = {dst}[{i}];
            if {u} >= {nodes}.len() || ({v} as usize) >= {nodes}.len() {{ {fallback} }}
            if {v} == {root} {{"
        )
    } else {
        // The earlier scatter validated all edges. Only incoming sources
        // need to be read here. Preserve the local index proof.
        format!(
            "if {dst}[{i}] == {root} {{
            let {u} = {src}[{i}] as usize;
            if {u} >= {nodes}.len() {{ {fallback} }}"
        )
    };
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
            {edge}"
    )
    .unwrap();
    let message = previous(&mut code, &u, &format!("{p}message"));
    writeln!(
        code,
        "
                {sum} = {sum} + ({message} as u32);
            }}
            {i} = {i} + 1;
        }}"
    )
    .unwrap();

    let mut own = format!("{nodes}[{vertex}]");
    if n > 1 {
        own = format!("{p}prior");
        if model.readout.weights[n - 1] != 0 || last.own != 0 {
            let value = previous(&mut code, &vertex, &format!("{p}local"));
            writeln!(code, "let {own} = {value};").unwrap();
        }
        features.push(format!("({own} as i64)"));
    }
    let value = activation(&mut code, last, &own, &sum, &format!("{p}output"));
    if final_state_only(model) {
        code.push_str(&value);
        return Ok(code);
    }
    features.push(format!("({value} as i64)"));
    let readout = model
        .readout_model()
        .emit(&features, &vec![BYTE; n + 1], BYTE, &format!("{p}head"))
        .ok_or("unsafe graph readout")?;
    code.push_str(&readout.statements);
    writeln!(code, "({}) as u8", readout.value).unwrap();
    Ok(code)
}

#[cfg(test)]
mod tests {
    use super::*;
    use makoto_core::{FnId, IntTy};
    use makoto_front::{check_linked_package_as, LanguageProfile, Options};
    use makoto_interp::{Interpreter, Outcome, Value};
    use makoto_learn::Linear;

    fn inputs(graph: &Graph) -> Vec<Value> {
        let id = |v: usize| Value::int(v as i128, IntTy::U32);
        let endpoints = |i: usize| Value::Array(graph.edges.iter().map(|e| id(e[i])).collect());
        vec![
            Value::Array(
                graph
                    .nodes
                    .iter()
                    .map(|&v| Value::int(v.into(), IntTy::U8))
                    .collect(),
            ),
            endpoints(0),
            endpoints(1),
            id(graph.root),
        ]
    }

    #[test]
    fn signed_message_passing_matches_the_model_across_depths_and_capacities() {
        let names = ["xs", "from", "to", "query"];
        let params = "xs: &[u8], from: &[u32], to: &[u32], query: u32";
        let layers = [
            Layer {
                own: -2,
                incoming: 1,
                bias: -255,
            },
            Layer {
                own: 1,
                incoming: 1,
                bias: -32,
            },
            Layer {
                own: 2,
                incoming: -1,
                bias: 255,
            },
            Layer {
                own: -1,
                incoming: 2,
                bias: 3,
            },
        ];
        for depth in 1..=MAX_HOPS {
            let model = Network {
                layers: layers.iter().copied().cycle().take(depth).collect(),
                readout: Linear {
                    weights: vec![1; depth + 1],
                    bias: -5,
                },
                divisor: depth as i64 + 1,
            };
            let body = emit(&model, &names, "learn", "teacher").unwrap();
            let source = format!(
                "fn teacher({params}) -> u8 {{ 219 }}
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
            let check = |args: &[Value], y: i64| {
                let run = interp
                    .run_function(id, args, &[], &mut std::io::sink())
                    .unwrap();
                assert!(run.contracts_ok());
                assert_eq!(
                    run.outcome,
                    Outcome::Returned(Value::int(y.into(), IntTy::U8)),
                    "depth {depth}"
                );
            };
            for n in [4, 64, 65, 4096] {
                let mut g = Graph {
                    nodes: vec![255; n],
                    edges: vec![[0, 1]; 6],
                    root: n - 1,
                };
                g.nodes[n - 1] = 73;
                g.nodes[2] = 0;
                g.edges
                    .extend([[1, 2], [1, 2], [2, n - 1], [n - 1, 0], [n - 1, n - 1]]);
                check(&inputs(&g), model.predict(&g, BYTE).unwrap());
                g.edges.reverse();
                check(&inputs(&g), model.predict(&g, BYTE).unwrap());
                // Even a malformed edge far from the queried vertex must
                // be caught before the selective last-hop gather.
                g.edges.push([n, 0]);
                check(&inputs(&g), 219);
            }
            let g = Graph {
                nodes: vec![3; 4097],
                edges: vec![],
                root: 0,
            };
            check(&inputs(&g), 219);
        }
    }

    #[test]
    fn isolated_root_fast_path_requires_a_constant_on_all_readings() {
        let pass = Layer {
            own: 0,
            incoming: 1,
            bias: 0,
        };
        let mut model = Network {
            layers: vec![
                pass,
                Layer {
                    own: 1,
                    bias: 15,
                    ..pass
                },
            ],
            readout: Linear {
                weights: vec![0, 0, 1],
                bias: 0,
            },
            divisor: 1,
        };
        assert_eq!(isolated_output(&model), Some(15));
        // The output now varies only for the last value of the byte.
        model.readout.weights[0] = 1;
        model.readout.bias = -269;
        assert_eq!(isolated_output(&model), None);
        assert!(emit(&model, &["xs", "s", "t", "r"], "learn", "teacher").is_ok());
    }

    #[test]
    fn unsafe_scatter_or_readout_coefficients_are_refused() {
        let mut model = Network {
            layers: vec![Layer {
                own: 3,
                incoming: 1,
                bias: 0,
            }],
            readout: Linear {
                weights: vec![0, 1],
                bias: 0,
            },
            divisor: 1,
        };
        let render = |network: &Network| emit(network, &["x", "s", "t", "r"], "learn", "teacher");
        assert!(render(&model).is_err());
        model.layers[0].own = 1;
        model.readout.weights[1] = i64::MAX;
        assert!(render(&model).is_err());
    }
}
