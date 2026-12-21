//! Lower vector message passing to synchronous passes over slices.
//! Clip only after evaluating each signed row. Large incoming sums
//! of opposite signs can still cancel.
use super::graph_emit::isolated_probe;
use makoto_learn::hidden_graph::{Layer, MultiNetwork, Network};
use std::fmt::Write;

pub(super) fn emit(
    model: &Network,
    names: &[&str],
    p: &str,
    teacher: &str,
) -> Result<String, String> {
    render(model, names, p, teacher, false)
}

// A short edge list can be cheaper to scan for each root sender than
// scattering every channel into a workspace. Time both variants natively.
pub(super) fn small_graphs(
    model: &Network,
    names: &[&str],
    p: &str,
    teacher: &str,
) -> Result<Option<(&'static str, String)>, String> {
    if model.layers.len() != 2 || model.layers[1].own.iter().flatten().any(|&x| x != 0) {
        return Ok(None);
    }
    Ok(Some((
        "small-graph-gather",
        render(model, names, p, teacher, true)?,
    )))
}

fn render(
    model: &Network,
    names: &[&str],
    p: &str,
    teacher: &str,
    direct: bool,
) -> Result<String, String> {
    if !model.valid() {
        return Err("invalid hidden graph dimensions or coefficients".into());
    }
    let n = model.node_weights[0].len();
    let e = model.edge_weights[0].len();
    if names.len() != n + e + 3 {
        return Err("wrong argument count for hidden graph network".into());
    }
    let nodes = &names[..n];
    let (src, dst) = (names[n], names[n + 1]);
    let features = &names[n + 2..n + 2 + e];
    let root = names[n + 2 + e];
    let args = names[..names.len() - 1].join(", &");
    let fallback = format!("return {teacher}(&{args}, {root});");
    let base = nodes[0];
    let mut code = format!(
        "if {base}.len() > 4096 || {src}.len() > 4096 ||
         ({root} as usize) >= {base}.len() || {src}.len() != {dst}.len()"
    );
    for name in &nodes[1..] {
        write!(code, " || {base}.len() != {name}.len()").unwrap();
    }
    for name in features {
        write!(code, " || {src}.len() != {name}.len()").unwrap();
    }
    writeln!(code, " {{ {fallback} }}").unwrap();

    let depth = model.layers.len();
    let isolated = isolated_output(model);
    if let Some(y) = isolated {
        writeln!(code, "if {src}.len() == 0 {{ return {y}u8; }}").unwrap();
    }
    let graph = Columns {
        layers: &model.layers,
        node_weights: &model.node_weights,
        edge_weights: &model.edge_weights,
        output: Output::Scalar(&model.readout, model.bias),
        nodes,
        features,
        src,
        dst,
        root,
        p,
        fallback: &fallback,
        sums: Sums::plan(&model.layers[..depth - 1]),
    };
    if direct {
        writeln!(code, "if {src}.len() <= 16 {{").unwrap();
        graph.readout(&mut code, true);
        writeln!(code, "}} else {{").unwrap();
    }
    // Specialize small workspaces when doing so fits a modest source
    // budget. One-hop models have no arrays to initialize.
    let mut full = String::new();
    graph.pass(&mut full, 4096);
    let small = depth > 1 && full.len() <= 16 * 1024;
    if small {
        writeln!(code, "if {base}.len() <= 64 {{").unwrap();
        graph.pass(&mut code, 64);
        writeln!(code, "}} else {{").unwrap();
    }
    if depth > 1 {
        if let Some(y) = isolated {
            isolated_probe(&mut code, [base, src, dst, root], p, &fallback, y);
        }
    }
    code.push_str(&full);
    if small {
        code.push('}');
    }
    if direct {
        code.push('}');
    }
    Ok(code)
}

// An isolated root always receives zero. Propagate independent intervals
// through the self matrices to prove when its output is constant. A delay
// line can forget every input over several rounds even if no individual
// layer has an all-zero self matrix.
fn isolated_output(model: &Network) -> Option<i32> {
    isolated_head(&model.layers, &model.readout, model.bias)
}

fn isolated_head(layers: &[Layer], readout: &[i32], bias: i32) -> Option<i32> {
    fn bounds(row: &[i32], state: &[(i32, i32)], bias: i32) -> (i32, i32) {
        let (mut lo, mut hi) = (bias, bias);
        for (&w, &(a, b)) in row.iter().zip(state) {
            lo += (w * a).min(w * b);
            hi += (w * a).max(w * b);
        }
        (lo.clamp(0, 255), hi.clamp(0, 255))
    }
    let mut state = vec![(0, 255); readout.len()];
    for layer in layers {
        state = layer
            .own
            .iter()
            .zip(&layer.bias)
            .map(|(row, &b)| bounds(row, &state, b))
            .collect();
    }
    let (lo, hi) = bounds(readout, &state, bias);
    (lo == hi).then_some(lo)
}

struct Sums {
    ty: &'static str,
    limit: u32,
}

impl Sums {
    fn plan(layers: &[Layer]) -> Self {
        // The largest possible accumulated message is 4096 * 255. Keep
        // the full sum if any row can subtract one channel from another.
        // Otherwise a single channel reaching 2550 forces saturation even
        // against four opposing byte terms of weight 2 plus a bias of 255.
        for row in layers.iter().flat_map(|layer| &layer.incoming) {
            if row.iter().any(|&x| x < 0) && row.iter().any(|&x| x > 0) {
                return Self {
                    ty: "u32",
                    limit: 4096 * 255,
                };
            }
        }
        Self {
            ty: "u16",
            limit: 2550,
        }
    }
}

struct Columns<'a> {
    layers: &'a [Layer],
    node_weights: &'a [Vec<i32>],
    edge_weights: &'a [Vec<i32>],
    output: Output<'a>,
    nodes: &'a [&'a str],
    features: &'a [&'a str],
    src: &'a str,
    dst: &'a str,
    root: &'a str,
    p: &'a str,
    fallback: &'a str,
    sums: Sums,
}

fn indexed(columns: &[&str], index: &str) -> Vec<String> {
    columns.iter().map(|x| format!("{x}[{index}]")).collect()
}

// Up to four incoming sums of 4096 bytes each, four prior bytes and a
// bias all fit in i32, including each signed intermediate. Elide zero
// products and direct byte copies, common in sparse projections.
pub(super) fn clipped(
    code: &mut String,
    name: &str,
    groups: &[(&[i32], &[String])],
    bias: i32,
    bytes: bool,
) -> String {
    let mut terms = vec![];
    let mut signed = bias < 0;
    for &(weights, values) in groups {
        for (&w, v) in weights.iter().zip(values) {
            match w {
                0 => continue,
                1 => terms.push(format!("({v} as i32)")),
                _ => terms.push(format!("({v} as i32) * ({w}i32)")),
            }
            signed |= w < 0;
        }
    }
    if terms.is_empty() {
        return format!("{}u8", bias.clamp(0, 255));
    }
    if bytes && bias == 0 && terms.len() == 1 {
        for &(weights, values) in groups {
            if let Some(i) = weights.iter().position(|&w| w == 1) {
                return values[i].clone();
            }
        }
    }
    if bias != 0 {
        terms.push(format!("({bias}i32)"));
    }
    writeln!(code, "let {name} = {};", terms.join(" + ")).unwrap();
    let lower = if signed {
        format!("if {name} < 0 {{ 0u8 }} else ")
    } else {
        String::new()
    };
    writeln!(
        code,
        "let {name}byte = {lower}if {name} > 255 {{ 255u8 }} else {{ {name} as u8 }};"
    )
    .unwrap();
    format!("{name}byte")
}

impl Columns<'_> {
    fn width(&self) -> usize {
        self.node_weights.len()
    }

    fn state(&self, code: &mut String, k: usize, at: &str, name: &str) -> Vec<String> {
        if k != 0 {
            return (0..self.width())
                .map(|c| format!("{}state{c}[{at}]", self.p))
                .collect();
        }
        let cols = indexed(self.nodes, at);
        self.node_weights
            .iter()
            .enumerate()
            .map(|(c, w)| clipped(code, &format!("{name}node{c}"), &[(w, &cols)], 0, true))
            .collect()
    }

    fn messages(&self, code: &mut String, prior: &[String], i: &str) -> Vec<String> {
        let cols = indexed(self.features, i);
        self.edge_weights
            .iter()
            .enumerate()
            .map(|(c, w)| {
                clipped(
                    code,
                    &format!("{i}msg{c}"),
                    &[(&[1], &prior[c..=c]), (w, &cols)],
                    0,
                    true,
                )
            })
            .collect()
    }

    fn update(&self, code: &mut String, k: usize, at: &str, name: &str) -> Vec<String> {
        let p = self.p;
        let layer = &self.layers[k];
        let prior = if layer.own.iter().flatten().any(|&x| x != 0) {
            self.state(code, k, at, name)
        } else {
            vec![]
        };
        let sums = (0..self.width())
            .map(|c| {
                let value = format!("{p}sum{c}[{at}]");
                if self.sums.ty == "u16" {
                    return value;
                }
                // A valid graph can never exceed this bound. Make the array
                // element bound explicit before casting the unsigned sum.
                let bound = format!("{name}bound{c}");
                writeln!(
                    code,
                    "let {bound} = {value};
                if {bound} > {}u32 {{ {} }}",
                    self.sums.limit, self.fallback
                )
                .unwrap();
                bound
            })
            .collect::<Vec<_>>();
        self.mix(code, layer, &prior, &sums, name)
    }

    fn mix(
        &self,
        code: &mut String,
        layer: &Layer,
        prior: &[String],
        sums: &[String],
        name: &str,
    ) -> Vec<String> {
        (0..self.width())
            .map(|c| {
                clipped(
                    code,
                    &format!("{name}out{c}"),
                    &[(&layer.own[c], prior), (&layer.incoming[c], sums)],
                    layer.bias[c],
                    false,
                )
            })
            .collect()
    }

    fn pass(&self, code: &mut String, capacity: usize) {
        let (p, ty) = (self.p, self.sums.ty);
        let layers = self.layers;
        let n = layers.len();
        for c in 0..self.width() {
            if n > 1 {
                writeln!(code, "let mut {p}sum{c} = [0{ty}; {capacity}];").unwrap();
            }
            if n > 2 {
                writeln!(code, "let mut {p}state{c} = [0u8; {capacity}];").unwrap();
            }
        }
        let mut k = 0;
        while k + 1 < n {
            // Share code for consecutive equal interior layers. The
            // first reads node columns, and the penultimate is evaluated
            // only at the senders and root needed for the final gather.
            let mut end = k + 1;
            while k > 0 && end + 2 < n && layers[end] == layers[k] {
                end += 1;
            }
            let count = end - k;
            let step = format!("{p}step{k}");
            if count > 1 {
                writeln!(
                    code,
                    "let mut {step}: usize = 0;
                    while {step} < {count}
                        invariant {step} <= {count}
                        decreases {count} - {step}
                    {{"
                )
                .unwrap();
            }
            self.scatter(code, k);
            if k + 2 < n {
                self.advance(code, k);
            }
            if count > 1 {
                writeln!(code, "{step} = {step} + 1; }}").unwrap();
            }
            k = end;
        }
        self.readout(code, false);
    }

    fn scatter(&self, code: &mut String, k: usize) {
        let (p, base, src, dst, fallback) =
            (self.p, self.nodes[0], self.src, self.dst, self.fallback);
        let (ty, limit) = (self.sums.ty, self.sums.limit);
        let (i, u, v) = (format!("{p}i{k}"), format!("{p}u{k}"), format!("{p}v{k}"));
        writeln!(
            code,
            "let mut {i}: usize = 0;
            while {i} < {src}.len()
                invariant {i} <= {src}.len()
                decreases {src}.len() - {i}
            {{
                let {u} = {src}[{i}] as usize;
                let {v} = {dst}[{i}] as usize;
                if {u} >= {base}.len() || {v} >= {base}.len() {{ {fallback} }}"
        )
        .unwrap();
        let prior = self.state(code, k, &u, &i);
        let messages = self.messages(code, &prior, &i);
        for (c, msg) in messages.iter().enumerate() {
            let old = format!("{i}old{c}");
            writeln!(
                code,
                "let {old} = {p}sum{c}[{v}];
                if {old} < {limit} {{
                    {p}sum{c}[{v}] = {old} + ({msg} as {ty});
                }}"
            )
            .unwrap();
        }
        writeln!(code, "{i} = {i} + 1; }}").unwrap();
    }

    fn advance(&self, code: &mut String, k: usize) {
        let (p, base, ty) = (self.p, self.nodes[0], self.sums.ty);
        let j = format!("{p}j{k}");
        writeln!(
            code,
            "let mut {j}: usize = 0;
            while {j} < {base}.len()
                invariant {j} <= {base}.len()
                decreases {base}.len() - {j}
            {{"
        )
        .unwrap();
        // Evaluate every row before overwriting any channel. A later row
        // can refer to the old value of the first channel via an own weight.
        let next = self.update(code, k, &j, &j);
        for (c, value) in next.iter().enumerate() {
            writeln!(
                code,
                "{p}state{c}[{j}] = {value};
                {p}sum{c}[{j}] = 0{ty};"
            )
            .unwrap();
        }
        writeln!(code, "{j} = {j} + 1; }}").unwrap();
    }

    // Generate a single layer's aggregation at an indexed vertex.
    // Only the direct two-hop variant inlines an inner gather. The
    // regular variant looks up each sender in the scatter workspace.
    fn gather(&self, code: &mut String, k: usize, at: &str, p: &str, direct: bool) -> Vec<String> {
        let (base, src, dst, fallback) = (self.nodes[0], self.src, self.dst, self.fallback);
        let prior = |code: &mut String, index: &str, name: &str| {
            if k == 0 {
                self.state(code, 0, index, name)
            } else if direct {
                self.gather(code, 0, index, name, false)
            } else {
                self.update(code, k - 1, index, name)
            }
        };
        let (i, u) = (format!("{p}edge"), format!("{p}sender"));
        let totals: Vec<_> = (0..self.width()).map(|c| format!("{p}total{c}")).collect();
        for total in &totals {
            writeln!(code, "let mut {total} = 0u32;").unwrap();
        }
        writeln!(
            code,
            "let mut {i}: usize = 0;
            while {i} < {src}.len()
                invariant {i} <= {src}.len()"
        )
        .unwrap();
        for total in &totals {
            writeln!(code, "invariant {total} <= 255 * {i}").unwrap();
        }
        writeln!(code, "decreases {src}.len() - {i} {{").unwrap();
        if self.layers.len() == 1 || direct {
            writeln!(
                code,
                "if ({src}[{i}] as usize) >= {base}.len() ||
                ({dst}[{i}] as usize) >= {base}.len() {{ {fallback} }}"
            )
            .unwrap();
        }
        writeln!(
            code,
            "if ({dst}[{i}] as usize) == {at} {{
            let {u} = {src}[{i}] as usize;
            if {u} >= {base}.len() {{ {fallback} }}"
        )
        .unwrap();
        let sender = prior(code, &u, &format!("{p}source"));
        let messages = self.messages(code, &sender, &i);
        for (total, msg) in totals.iter().zip(messages) {
            writeln!(code, "{total} = {total} + ({msg} as u32);").unwrap();
        }
        writeln!(code, "}} {i} = {i} + 1; }}").unwrap();

        let last = &self.layers[k];
        let own = if last.own.iter().flatten().any(|&w| w != 0) {
            prior(code, at, &format!("{p}root"))
        } else {
            vec![]
        };
        self.mix(code, last, &own, &totals, &format!("{p}last"))
    }

    fn readout(&self, code: &mut String, direct: bool) {
        let p = self.p;
        let root = format!("{} as usize", self.root);
        let result = self.gather(code, self.layers.len() - 1, &root, p, direct);
        let values = self.outputs(code, &result);
        let y = match self.output {
            Output::Scalar(..) => values[0].clone(),
            Output::Vector(_, record) => outputs::construct(record, &values, true),
        };
        code.push_str(&y);
    }

    fn outputs(&self, code: &mut String, state: &[String]) -> Vec<String> {
        let head = |code: &mut String, i: usize, w: &[i32], b: i32| {
            clipped(
                code,
                &format!("{}answer{i}", self.p),
                &[(w, state)],
                b,
                true,
            )
        };
        match &self.output {
            Output::Scalar(w, b) => vec![head(code, 0, w, *b)],
            Output::Vector(net, _) => net
                .readout
                .iter()
                .zip(&net.bias)
                .enumerate()
                .map(|(i, (w, &b))| head(code, i, w, b))
                .collect(),
        }
    }
}
type Record<'a> = (&'a str, Vec<&'a str>);
enum Output<'a> {
    Scalar(&'a [i32], i32),
    Vector(&'a MultiNetwork, Option<&'a Record<'a>>),
}

mod outputs;
pub(super) use outputs::{emit_multi, emit_rows, VectorOutput};

#[cfg(test)]
mod tests;
