use super::super::{
    dynamic, feature_emit, graph_emit,
    numeric::{mark_columns, parameters},
};
use super::*;
use makoto_core::ParamMode;
use makoto_learn::{
    graph::{self, Graph},
    Sample,
};

pub(super) fn accepts(p: &Program, id: FnId) -> bool {
    let f = p.func(id);
    let slice = |i| Ty::Slice(Box::new(Ty::Int(i)));
    let params = f
        .params
        .iter()
        .map(|a| (a.mode, &f.locals[a.local.index()].ty));
    f.ret == Ty::Int(IntTy::U8)
        && params.eq([
            (ParamMode::Ref, &slice(IntTy::U8)),
            (ParamMode::Ref, &slice(IntTy::U32)),
            (ParamMode::Ref, &slice(IntTy::U32)),
            (ParamMode::Value, &Ty::Int(IntTy::U32)),
        ])
}

// Use exactly the same directed edges, duplicate occurrences and vertex
// identities as the checked teacher, including on generated training data.
fn as_graph(args: &[Value]) -> Graph {
    let [Value::Array(nodes), Value::Array(src), Value::Array(dst), Value::Int(root, _)] = args
    else {
        unreachable!("decoded graph arguments")
    };
    let index = |x: &Value| match x {
        Value::Int(v, _) => *v as usize,
        _ => unreachable!(),
    };
    Graph {
        root: *root as usize,
        nodes: nodes.iter().map(|x| index(x) as u8).collect(),
        edges: src
            .iter()
            .zip(dst)
            .map(|(u, v)| [index(u), index(v)])
            .collect(),
    }
}

pub(super) fn train(t: &Training<'_>, hops: usize) -> Result<Structured, String> {
    let teacher = &t.program.func(t.teacher).name.name;
    let (_, data) =
        dynamic::load(t.program, t.teacher, t.sampling)?.ok_or("expected graph data")?;
    let graphs: Vec<_> = data.arguments.iter().map(|row| as_graph(row)).collect();
    let mut fit = Structured::new(t, data.arguments, data.input_digest)?;
    // In automatic mode compare against ordinary one-hop reductions under
    // the same per-row error budget and native benchmark workload.
    if t.structure == Structure::Auto && !matches!(t.hidden, HiddenWidth::Fixed(_)) {
        let rows = data
            .rows
            .iter()
            .zip(&fit.labels)
            .map(|(x, &y)| Sample { x: x.clone(), y })
            .collect::<Vec<_>>();
        let search = makoto_learn::search(&rows, &data.bounds, t.output, t.config)?;
        for candidate in search.ranked {
            let trial = &search.trials[candidate.trial];
            let model = candidate.model;
            let mut used = vec![false; data.bounds.len()];
            mark_columns(&model, &mut used);
            let (setup, features) = (data.emitter)(&t.args, &t.prefix, &used, false);
            let code = model
                .emit(
                    &features,
                    &data.bounds,
                    t.output,
                    &format!("{}out", t.prefix),
                )
                .ok_or("unsafe graph readout")?;
            let predictions = data
                .rows
                .iter()
                .map(|x| model.predict(x, t.output))
                .collect::<Option<Vec<_>>>()
                .ok_or("invalid graph prediction")?;
            let mut params = parameters(&model);
            params["family"] = json!(trial.architecture.name());
            params["architecture"] = json!("auto");
            params["encoder"] = json!("graph");
            params["features"] = json!(data.names);
            params["active_features"] = json!(data
                .names
                .iter()
                .zip(used)
                .filter_map(|(k, b)| b.then_some(k))
                .collect::<Vec<_>>());
            fit.propose(
                params,
                trial.capacity,
                predictions,
                format!("{setup}{}({}) as u8", code.statements, code.value),
                None,
                None,
            )?;
        }
    }
    if t.hidden.scalar() {
        // Bound the search, then score all graphs, including those held out.
        let indices = super::super::data::benchmark_indices(graphs.len(), 512);
        let sampled: Vec<_> = indices
            .map(|i| (graphs[i].clone(), fit.labels[i]))
            .collect();
        let (xs, ys): (Vec<_>, Vec<_>) = sampled.into_iter().unzip();
        for model in graph::fit(&xs, &ys, t.output, hops)? {
            let predictions = graphs
                .iter()
                .map(|g| model.predict(g, t.output))
                .collect::<Option<Vec<_>>>()
                .ok_or("invalid graph network prediction")?;
            let code = graph_emit::emit(&model, &t.args, &t.prefix, teacher)?;
            let layers = model
                .layers
                .iter()
                .map(|l| json!({"own":l.own,"incoming":l.incoming,"bias":l.bias}))
                .collect::<Vec<_>>();
            let params = json!({"architecture":if t.structure==Structure::Auto {"auto"} else {"gnn"},
            "encoder":"graph","family":"gnn","hidden_width":1,"hops":layers.len(),"max_hops":hops,
            "layers":layers,"readout":parameters(&model.readout_model()),"training_rows":xs.len(),
            "aggregation":"incoming_sum","activation":"clamp_u8"});
            let alternative = if model.layers.len() >= 2 && graph_emit::final_state_only(&model) {
                // The scalar model is the identity node projection without edge attributes.
                let projected = makoto_learn::feature_graph::Network {
                    node_weights: vec![1],
                    edge_weights: vec![],
                    layers: model.layers.clone(),
                };
                feature_emit::alternative(&projected, &t.args, &t.prefix, teacher)?
            } else {
                None
            };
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
    if t.hidden.widths(&fit).next().is_some() {
        let attributed = graphs
            .into_iter()
            .map(|g| makoto_learn::feature_graph::Graph {
                nodes: g.nodes.into_iter().map(|v| vec![v]).collect(),
                edges: g.edges,
                edge_features: vec![],
                root: g.root,
            })
            .collect::<Vec<_>>();
        hidden::propose(t, &mut fit, &attributed, 1, 0, hops)?;
    }
    Ok(fit)
}
