//! Row-major JSON at the boundary, one shared slice per channel in Makoto.
//! The source and destination u32 slices separate node and edge channels.
use super::super::{dynamic, feature_emit};
use super::*;
use makoto_core::ParamMode;
use makoto_learn::feature_graph::{self, Graph, MAX_CHANNELS};

#[derive(Clone, Copy)]
pub(super) struct Channels {
    nodes: usize,
    edges: usize,
    output: Option<OutputLayout>,
}

pub(super) fn channels(p: &Program, id: FnId) -> Option<Channels> {
    let f = p.func(id);
    let rooted = f.params.last().is_some_and(|a| {
        a.mode == ParamMode::Value && f.locals[a.local.index()].ty == Ty::Int(IntTy::U32)
    });
    let steps =
        super::super::sequence::has_steps(f) && super::super::rows::Rows::read(p, &f.ret).is_some();
    let columns = &f.params[..f.params.len() - usize::from(rooted || steps)];
    let output = if rooted && f.ret == Ty::Int(IntTy::U8) {
        None
    } else {
        Some(OutputLayout::read(p, &f.ret, rooted, &f.name.module)?)
    };
    let column_types = columns
        .iter()
        .map(|a| match (&f.locals[a.local.index()].ty, a.mode) {
            (Ty::Slice(t), ParamMode::Ref) => match t.as_ref() {
                Ty::Int(i) => Some(*i),
                _ => None,
            },
            _ => None,
        })
        .collect::<Option<Vec<_>>>()?;
    let nodes = column_types
        .iter()
        .take_while(|&&ty| ty == IntTy::U8)
        .count();
    let rest = column_types[nodes..].strip_prefix(&[IntTy::U32, IntTy::U32])?;
    let edges = rest.len();
    ((1..=MAX_CHANNELS).contains(&nodes)
        && edges <= MAX_CHANNELS
        && (nodes + edges > 1 || output.is_some())
        && rest.iter().all(|&i| i == IntTy::U8))
    .then_some(Channels {
        nodes,
        edges,
        output,
    })
}

fn matrix(data: &Json, width: usize, field: &str) -> Result<Vec<Vec<u8>>, String> {
    let rows = data
        .as_array()
        .ok_or_else(|| format!("expected {field} matrix"))?;
    rows.iter()
        .map(|row| {
            let values = row
                .as_array()
                .filter(|xs| xs.len() == width)
                .ok_or_else(|| format!("expected {width} {field} channels"))?;
            values
                .iter()
                .map(|x| {
                    x.as_u64()
                        .and_then(|v| u8::try_from(v).ok())
                        .ok_or_else(|| format!("{field} features must be bytes"))
                })
                .collect()
        })
        .collect()
}

impl Channels {
    fn decode(self, data: &Json, remaining: &mut usize, steps: bool) -> Result<Graph, String> {
        let capacity = self.output.and_then(|o| o.node_limit());
        let keys =
            2 + usize::from(steps) + usize::from(self.edges > 0) + usize::from(capacity.is_none());
        if data.as_object().is_none_or(|obj| obj.len() != keys) {
            let expected = if steps {
                "expected nodes, edges, steps and edge_features only for attributed edges"
            } else if capacity.is_some() {
                "expected nodes and edges without a root, and edge_features only for attributed edges"
            } else {
                "expected nodes, edges, root and one feature row per attributed edge"
            };
            return Err(expected.into());
        }
        let n = data["nodes"].as_array().ok_or("expected nodes")?.len();
        let rows = data["edges"].as_array().ok_or("expected edges")?;
        let m = rows.len();
        if !(1..=dynamic::MAX_LEN).contains(&n) || m > dynamic::MAX_LEN {
            return Err("expected 1..=4096 nodes and up to 4096 edges".into());
        }
        if capacity.is_some_and(|cap| n > cap) {
            return Err("node count exceeds the result capacity".into());
        }
        *remaining = remaining
            .checked_sub(self.nodes * n + (2 + self.edges) * m)
            .ok_or("graph dataset exceeds total input limit")?;
        let index = |v: &Json| {
            v.as_u64()
                .filter(|&i| i < n as u64)
                .map(|i| i as usize)
                .ok_or("invalid graph vertex")
        };
        let root = if capacity.is_none() {
            index(&data["root"])?
        } else {
            0
        };
        let nodes = if self.nodes == 1 && self.edges == 0 && data["nodes"][0].is_number() {
            data["nodes"]
                .as_array()
                .unwrap()
                .iter()
                .map(|v| {
                    v.as_u64()
                        .and_then(|v| u8::try_from(v).ok())
                        .map(|v| vec![v])
                        .ok_or("node features must be bytes")
                })
                .collect::<Result<_, _>>()?
        } else {
            matrix(&data["nodes"], self.nodes, "node")?
        };
        let edges = rows
            .iter()
            .map(|row| {
                let pair = row
                    .as_array()
                    .filter(|e| e.len() == 2)
                    .ok_or("expected edge pair")?;
                Ok([index(&pair[0])?, index(&pair[1])?])
            })
            .collect::<Result<Vec<_>, &str>>()?;
        let edge_features = if self.edges == 0 {
            vec![]
        } else {
            if data["edge_features"]
                .as_array()
                .is_none_or(|r| r.len() != m)
            {
                return Err("edge_features must have one row per edge".into());
            }
            matrix(&data["edge_features"], self.edges, "edge")?
        };
        Ok(Graph {
            nodes,
            edges,
            edge_features,
            root,
        })
    }
    fn arguments(self, g: &Graph) -> Vec<Value> {
        let index = |v: usize| Value::int(v as i128, IntTy::U32);
        let bytes = |rows: &[Vec<u8>], j| {
            Value::Array(
                rows.iter()
                    .map(|row| Value::int(i128::from(row[j]), IntTy::U8))
                    .collect(),
            )
        };
        let mut args = Vec::with_capacity(self.nodes + 3 + self.edges);
        for j in 0..self.nodes {
            args.push(bytes(&g.nodes, j));
        }
        for j in 0..2 {
            args.push(Value::Array(g.edges.iter().map(|e| index(e[j])).collect()));
        }
        for j in 0..self.edges {
            args.push(bytes(&g.edge_features, j));
        }
        if self.output.and_then(|o| o.node_limit()).is_none() {
            args.push(index(g.root));
        }
        args
    }
    fn generate(self, row: usize, rng: &mut dynamic::Generator) -> Json {
        let capacity = self.output.and_then(|o| o.node_limit());
        let n = if row == 0 { 1 } else { 2 + rng.index(14) }.min(capacity.unwrap_or(4096) as u64);
        let m = if row == 0 { 0 } else { rng.index(2 * n + 1) };
        let root = rng.index(n);
        let edges = (0..m)
            .map(|i| [rng.index(n), if i % 3 == 0 { root } else { rng.index(n) }])
            .collect::<Vec<_>>();
        let mut features = |rows, width| {
            (0..rows)
                .map(|_| {
                    (0..width)
                        .map(|_| rng.index(if row.is_multiple_of(4) { 256 } else { 32 }))
                        .collect::<Vec<_>>()
                })
                .collect::<Vec<_>>()
        };
        let mut data = json!({"nodes":features(n,self.nodes),"edges":edges,"root":root});
        if capacity.is_some() {
            data.as_object_mut().unwrap().remove("root");
        }
        if self.edges > 0 {
            data["edge_features"] = json!(features(m, self.edges));
        }
        data
    }
}

pub(super) fn train(t: &Training<'_>, c: Channels, hops: usize) -> Result<Structured, String> {
    let steps = super::super::sequence::has_steps(t.program.func(t.teacher));
    let rows = dynamic::examples(t.sampling, |i, rng| {
        let mut data = c.generate(i, rng);
        if steps {
            data["steps"] = json!([0, 1, 2, 7, 255, 256, 257, 513][i % 8]);
        }
        data
    })?;
    let mut remaining = dynamic::MAX_VALUES;
    let graphs = rows
        .iter()
        .enumerate()
        .map(|(i, row)| {
            c.decode(row, &mut remaining, steps)
                .map_err(|e| format!("graph row {i}: {e}"))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let arguments = graphs
        .iter()
        .zip(&rows)
        .enumerate()
        .map(|(i, (g, row))| {
            let mut args = c.arguments(g);
            if steps {
                args.push(super::super::sequence::steps(row, i)?);
            }
            Ok::<_, String>(args)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let mut fit =
        Structured::new_with_output(t, arguments, dynamic::input_digest(&rows), c.output)?;
    if let Some(layout) = c.output {
        outputs::propose(t, &mut fit, &graphs, c.nodes, c.edges, hops, layout)?;
        return Ok(fit);
    }
    let teacher = &t.program.func(t.teacher).name.name;
    if t.hidden.scalar() {
        for model in feature_graph::fit(&graphs, &fit.labels, c.nodes, c.edges, hops)? {
            let predictions = graphs
                .iter()
                .map(|g| model.predict(g).map(i64::from))
                .collect::<Option<Vec<_>>>()
                .ok_or("invalid feature network prediction")?;
            let code = feature_emit::emit(&model, &t.args, &t.prefix, teacher)?;
            let layers = model
                .layers
                .iter()
                .map(|l| json!({"own":l.own,"incoming":l.incoming,"bias":l.bias}))
                .collect::<Vec<_>>();
            let params = json!({
                "architecture":if t.structure==Structure::Auto{"auto"}else{"gnn"},
                "encoder":"feature-graph","hidden_width":1,"family":"gnn","hops":layers.len(),"max_hops":hops,
                "layers":layers,"node_channels":c.nodes,"edge_channels":c.edges,
                "node_weights":model.node_weights,"edge_weights":model.edge_weights,
                "training_rows":graphs.len(),"aggregation":"incoming_sum","activation":"clamp_u8"
            });
            let alternative = feature_emit::alternative(&model, &t.args, &t.prefix, teacher)?;
            fit.propose(
                params,
                model.layers.len(),
                predictions,
                code,
                None,
                alternative,
            )?;
        }
    }
    hidden::propose(t, &mut fit, &graphs, c.nodes, c.edges, hops)?;
    Ok(fit)
}
