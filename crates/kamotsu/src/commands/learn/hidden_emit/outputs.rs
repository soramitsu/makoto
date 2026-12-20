//! Lower every output through the same message-passing workspace.
use super::super::rows::{self, Rows};
use super::*;
use makoto_learn::length::Gate;

type Variant = Option<(&'static str, String)>;

pub(in crate::commands::learn) fn emit_multi(
    model: &MultiNetwork,
    names: &[&str],
    p: &str,
    teacher: &str,
    capacity: Option<usize>,
    record: Option<&Record<'_>>,
) -> Result<(String, Variant), String> {
    emit(model, names, p, teacher, capacity, record, None)
}

pub(in crate::commands::learn) fn emit_rows(
    model: &MultiNetwork,
    names: &[&str],
    p: &str,
    teacher: &str,
    rows: Rows,
    gate: Option<Gate>,
    core_identity: bool,
) -> Result<(String, Variant), String> {
    emit(
        model,
        names,
        p,
        teacher,
        Some(4096),
        None,
        Some((rows, gate, core_identity)),
    )
}

fn emit(
    model: &MultiNetwork,
    names: &[&str],
    p: &str,
    teacher: &str,
    capacity: Option<usize>,
    record: Option<&Record<'_>>,
    rows: Option<(Rows, Option<Gate>, bool)>,
) -> Result<(String, Variant), String> {
    if !model.valid()
        || record.is_some_and(|r| r.1.len() != model.readout.len())
        || rows.is_some_and(|(r, _, _)| r.width != model.readout.len())
        || (rows.is_none() && record.is_none() && capacity.is_some() && model.readout.len() != 1)
    {
        return Err("invalid multi-output network".into());
    }
    let n = model.node_weights[0].len();
    let e = model.edge_weights[0].len();
    let slices = n + e + 2;
    if names.len() != slices + usize::from(capacity.is_none())
        || capacity.is_some_and(|n| !(1..=4096).contains(&n))
    {
        return Err("wrong output capacity or graph arguments".into());
    }
    let base = names[0];
    let (src, dst) = (names[n], names[n + 1]);
    let root = names.get(slices).copied().unwrap_or("");
    let mut args = names[..slices].join(", &");
    let invalid = if let Some(cap) = capacity {
        format!("{base}.len() == 0 || {base}.len() > {cap}")
    } else {
        write!(args, ", {root}").unwrap();
        format!("({root} as usize) >= {base}.len() || {base}.len() > 4096")
    };
    // Core identity requires a self-contained implementation, including
    // malformed inputs. A candidate using this convention can only be
    // published after exact comparison of both full executable closures.
    let fallback = if let Some((r, Some(_), true)) = rows {
        format!("return {};", r.failure())
    } else {
        format!("return {teacher}(&{args});")
    };
    let depth = model.layers.len();
    let graph = Columns {
        layers: &model.layers,
        node_weights: &model.node_weights,
        edge_weights: &model.edge_weights,
        output: Output::Vector(model, record),
        nodes: &names[..n],
        features: &names[n + 2..slices],
        src,
        dst,
        root,
        p,
        fallback: &fallback,
        sums: Sums::plan(&model.layers[..depth - usize::from(capacity.is_none())]),
    };
    let mut guards = format!("if {invalid} || {src}.len() > 4096 || {src}.len() != {dst}.len()");
    for name in &graph.nodes[1..] {
        write!(guards, " || {base}.len() != {name}.len()").unwrap();
    }
    for name in graph.features {
        write!(guards, " || {src}.len() != {name}.len()").unwrap();
    }
    writeln!(guards, " {{ {fallback} }}").unwrap();

    if let Some((rows, gate, _)) = rows {
        // Scatter all messages before choosing which rows to emit.
        let standard = graph.vector_result(model, rows, gate, 4096, false);
        let small = graph.vector_result(model, rows, gate, 64, true);
        let large = if graph.direct_sums(model) {
            graph.vector_result(model, rows, gate, 4096, true)
        } else {
            standard.clone()
        };
        let fast = format!("{guards} if {base}.len() <= 64 {{ {small} }} else {{ {large} }}");
        return Ok((
            format!("{guards}{standard}"),
            Some(("compact-node-buffers", fast)),
        ));
    }

    // A graph with no edges consists entirely of isolated vertices.
    // Only bypass the workspace if the output is constant over all
    // possible initial states. Inactive vertex slots must stay zero.
    let isolated = model
        .readout
        .iter()
        .zip(&model.bias)
        .map(|(row, &bias)| isolated_head(&model.layers, row, bias))
        .collect::<Option<Vec<_>>>();
    if let Some(values) = isolated.filter(|ys| capacity.is_none() || ys.iter().all(|&y| y == 0)) {
        let values = values
            .iter()
            .map(|y| match capacity {
                Some(n) => format!("[0u8; {n}]"),
                None => format!("{y}u8"),
            })
            .collect::<Vec<_>>();
        let answer = construct(record, &values, capacity.is_none());
        writeln!(guards, "if {src}.len() == 0 {{ return {answer}; }}").unwrap();
    }
    let mut standard = guards.clone();
    let variant = if let Some(cap) = capacity {
        graph.vertices(&mut standard, model, cap, false);
        // For a final sum and identity readout, scatter straight into the
        // result. Since messages are nonnegative each addition may saturate.
        (graph.direct_sums(model)).then(|| {
            graph.vertices(&mut guards, model, cap, true);
            ("direct-output-scatter", guards)
        })
    } else {
        let mut body = String::new();
        graph.pass(&mut body, 4096);
        let mut standard = String::new();
        if depth > 1 && body.len() <= 16 * 1024 {
            writeln!(standard, "if {base}.len() <= 64 {{").unwrap();
            graph.pass(&mut standard, 64);
            writeln!(standard, "}} else {{ {body} }}").unwrap();
        } else {
            standard.push_str(&body);
        }
        let variant =
            (depth == 2 && model.layers[1].own.iter().flatten().all(|&w| w == 0)).then(|| {
                let mut tiny = format!("{guards} if {src}.len() <= 16 {{");
                graph.readout(&mut tiny, true);
                write!(tiny, "}} else {{ {standard} }}").unwrap();
                ("small-graph-gather", tiny)
            });
        guards.push_str(&standard);
        return Ok((guards, variant));
    };
    Ok((standard, variant))
}

pub(super) fn construct(record: Option<&Record<'_>>, values: &[String], rooted: bool) -> String {
    if let Some((ty, fields)) = record {
        let members = fields
            .iter()
            .zip(values)
            .map(|(name, val)| format!("{name}: {val}"))
            .collect::<Vec<_>>()
            .join(", ");
        format!("{ty} {{ {members} }}")
    } else if rooted {
        format!("[{}]", values.join(", "))
    } else {
        values[0].clone()
    }
}

impl Columns<'_> {
    fn direct_sums(&self, model: &MultiNetwork) -> bool {
        let layer = model.layers.last().unwrap();
        let identity = |m: &[Vec<i32>]| {
            m.len() == self.width()
                && m.iter()
                    .enumerate()
                    .all(|(i, row)| row.iter().enumerate().all(|(j, &w)| w == i32::from(i == j)))
        };
        identity(&layer.incoming)
            && identity(&model.readout)
            && layer.own.iter().flatten().all(|&w| w == 0)
            && layer.bias.iter().chain(&model.bias).all(|&b| b == 0)
    }

    /// Batch the final output allocation. For a byte-valued identity
    /// readout the optimized path copies a single active prefix.
    fn vector_result(
        &self,
        net: &MultiNetwork,
        rows: Rows,
        gate: Option<Gate>,
        cap: usize,
        optimize: bool,
    ) -> String {
        let (p, base) = (self.p, self.nodes[0]);
        let direct = (gate.is_some() || optimize) && self.direct_sums(net);
        let mut code = String::new();
        let depth = self.layers.len();
        self.propagate(&mut code, cap, direct);
        if direct {
            for c in 0..rows.width {
                writeln!(code, "let mut {p}result{c} = [0u8; {cap}];").unwrap();
            }
            self.direct_output(&mut code, depth - 1, "result");
        } else {
            self.scatter(&mut code, depth - 1);
        }
        let out = format!("{p}out");
        let ty = rows.ty();
        let failure = rows.failure();
        if let Some(gate) = gate {
            writeln!(code, "let mut {out}: {ty} = vec_new();").unwrap();
            let j = format!("{p}row");
            let copies = gate.above.max(gate.below);
            let mut invariant = String::new();
            let mut reserved = None;
            if optimize && copies > 0 {
                writeln!(
                    code,
                    "let {p}hint = vec_try_reserve(&mut {out}, {base}.len());"
                )
                .unwrap();
                if copies == 1 {
                    // A filter needs at most one row per vertex. A failed
                    // bulk allocation can still use the teacher's growth policy.
                    writeln!(code, "if !{p}hint {{ {} }}", self.fallback).unwrap();
                    invariant = format!("invariant {base}.len() <= capacity({out})");
                    reserved = Some(format!("{base}.len()"));
                }
            }
            writeln!(
                code,
                "let mut {j}: usize = 0;
                while {j} < {base}.len()
                invariant {j} <= {base}.len()
                {invariant}
                decreases {base}.len() - {j} {{"
            )
            .unwrap();
            let values = if direct {
                (0..rows.width)
                    .map(|c| format!("{p}result{c}[{j}]"))
                    .collect()
            } else {
                let state = self.update(&mut code, depth - 1, &j, &j);
                self.outputs(&mut code, &state)
            };
            let feature = format!("{}[{j}]", self.nodes[gate.feature]);
            code.push_str(&rows::append(
                gate,
                &feature,
                &rows.row(&values),
                &out,
                failure,
                p,
                reserved.as_deref(),
            ));
            writeln!(code, "{j} = {j} + 1; }}").unwrap();
            code.push_str(&rows.success(&out));
            return code;
        }
        writeln!(
            code,
            "let mut {out}: {ty} = vec_new();
            let {p}reserved = vec_try_reserve(&mut {out}, {base}.len());
            if !{p}reserved {{ return {failure}; }}"
        )
        .unwrap();
        if direct && !rows.array {
            writeln!(
                code,
                "vec_extend_from_slice(&mut {out}, &{p}result0[0..{base}.len()]); if {out}.len() != {base}.len() {{ return {failure}; }}"
            )
            .unwrap();
        } else {
            let j = format!("{p}row");
            writeln!(
                code,
                "let mut {j}: usize = 0;
                while {j} < {base}.len()
                invariant {j} <= {base}.len()
                invariant {base}.len() <= capacity({out})
                decreases {base}.len() - {j} {{
                if {out}.len() >= {base}.len() {{ return {failure}; }}"
            )
            .unwrap();
            let values = if direct {
                (0..rows.width)
                    .map(|c| format!("{p}result{c}[{j}]"))
                    .collect()
            } else {
                let state = self.update(&mut code, depth - 1, &j, &j);
                self.outputs(&mut code, &state)
            };
            let row = rows.row(&values);
            writeln!(
                code,
                "vec_push(&mut {out},{row}); {j} = {j} + 1; }}
                if {out}.len() != {base}.len() {{ return {failure}; }}"
            )
            .unwrap();
        }
        code.push_str(&rows.success(&out));
        code
    }

    fn vertices(&self, code: &mut String, net: &MultiNetwork, cap: usize, direct: bool) {
        let (p, base) = (self.p, self.nodes[0]);
        let depth = self.layers.len();
        let outputs = net.readout.len();
        let Output::Vector(_, record) = self.output else {
            unreachable!()
        };
        let arrays = (0..outputs)
            .map(|c| format!("{p}result{c}"))
            .collect::<Vec<_>>();
        for name in &arrays {
            writeln!(code, "let mut {name} = [0u8; {cap}];").unwrap();
        }
        self.propagate(code, cap, direct);
        if direct {
            self.direct_output(code, depth - 1, "result");
        } else {
            self.scatter(code, depth - 1);
            let j = format!("{p}row");
            writeln!(
                code,
                "let mut {j}: usize = 0;
                while {j} < {base}.len()
                invariant {j} <= {base}.len()
                decreases {base}.len() - {j} {{"
            )
            .unwrap();
            let state = self.update(code, depth - 1, &j, &j);
            let values = self.outputs(code, &state);
            for (array, y) in arrays.iter().zip(values) {
                writeln!(code, "{array}[{j}] = {y};").unwrap();
            }
            writeln!(code, "{j} = {j} + 1; }}").unwrap();
        }
        code.push_str(&construct(record, &arrays, false));
    }
    fn propagate(&self, code: &mut String, cap: usize, direct: bool) {
        let (p, ty, depth) = (self.p, self.sums.ty, self.layers.len());
        // In a two-hop sum, scatter each pass into its destination
        // byte buffer and avoid a separate traversal of every vertex.
        let first = &self.layers[0];
        let fuse = direct
            && depth == 2
            && first.bias.iter().all(|&b| b == 0)
            && first.own.iter().flatten().all(|&w| w == 0)
            && first
                .incoming
                .iter()
                .enumerate()
                .all(|(i, row)| row.iter().enumerate().all(|(j, &w)| w == i32::from(i == j)));
        for c in 0..self.width() {
            if !direct || (depth > 1 && !fuse) {
                writeln!(code, "let mut {p}sum{c} = [0{ty}; {cap}];").unwrap();
            }
            if depth > 1 {
                writeln!(code, "let mut {p}state{c} = [0u8; {cap}];").unwrap();
            }
        }
        for k in 0..depth - 1 {
            if fuse {
                self.direct_output(code, k, "state");
            } else {
                self.scatter(code, k);
                self.advance(code, k);
            }
        }
    }
    fn direct_output(&self, code: &mut String, k: usize, buffer: &str) {
        let (p, base, src, dst, fallback) =
            (self.p, self.nodes[0], self.src, self.dst, self.fallback);
        let (i, u, v) = (
            format!("{p}edge{k}"),
            format!("{p}from{k}"),
            format!("{p}to{k}"),
        );
        writeln!(
            code,
            "let mut {i}: usize = 0;
            while {i} < {src}.len()
            invariant {i} <= {src}.len()
            decreases {src}.len() - {i} {{
            let {u} = {src}[{i}] as usize;
            let {v} = {dst}[{i}] as usize;
            if {u} >= {base}.len() || {v} >= {base}.len() {{ {fallback} }}"
        )
        .unwrap();
        let from = self.state(code, k, &u, &i);
        let msgs = self.messages(code, &from, &i);
        for (c, msg) in msgs.iter().enumerate() {
            let old = format!("{p}{buffer}{c}[{v}]");
            // Both terms are bytes, hence every partial sum fits u16.
            let sum = format!("{p}new{k}c{c}");
            writeln!(
                code,
                "let {sum}=({old} as u16) + ({msg} as u16);
                {old} = if {sum} > 255 {{255u8}} else {{{sum} as u8}};"
            )
            .unwrap();
        }
        writeln!(code, "{i} = {i} + 1; }}").unwrap();
    }
}
