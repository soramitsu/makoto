//! Width is independent of the input column count. Scalar and vector
//! networks share the teacher observations and the native timing batch.
use super::super::hidden_emit;
use super::*;
use makoto_learn::{feature_graph::Graph, hidden_graph};

impl HiddenWidth {
    pub(super) fn scalar(self) -> bool {
        !matches!(self, Self::Fixed(n) if n > 1)
    }

    pub(super) fn widths(self, fit: &Structured) -> impl Iterator<Item = usize> {
        let skip = self == Self::Adaptive && !fit.models.is_empty();
        (2..=hidden_graph::MAX_WIDTH)
            .filter(move |&width| !skip && !matches!(self, Self::Fixed(n) if width != n))
    }
}

pub(super) fn propose(
    t: &Training<'_>,
    fit: &mut Structured,
    graphs: &[Graph],
    nodes: usize,
    edges: usize,
    hops: usize,
) -> Result<(), String> {
    let teacher = &t.program.func(t.teacher).name.name;
    for width in t.hidden.widths(fit) {
        let models = hidden_graph::fit(graphs, &fit.labels, nodes, edges, hops, width)?;
        for model in models {
            let predictions = graphs
                .iter()
                .map(|g| model.predict(g).map(i64::from))
                .collect::<Option<Vec<_>>>()
                .ok_or("invalid vector graph prediction")?;
            let code = hidden_emit::emit(&model, &t.args, &t.prefix, teacher)?;
            let layers = model
                .layers
                .iter()
                .map(|l| json!({"own":l.own, "incoming":l.incoming, "bias":l.bias}))
                .collect::<Vec<_>>();
            let params = json!({
                "architecture":if t.structure==Structure::Auto {"auto"} else {"gnn"},
                "encoder":"hidden-graph", "family":"gnn", "hidden_width":width,
                "hops":layers.len(), "max_hops":hops, "layers":layers,
                "node_channels":nodes, "edge_channels":edges,
                "node_weights":model.node_weights, "edge_weights":model.edge_weights,
                "readout":{"weights":model.readout,"bias":model.bias},
                "aggregation":"incoming_sum", "activation":"clamp_u8",
                "training_rows":graphs.len()
            });
            let alternative = hidden_emit::small_graphs(&model, &t.args, &t.prefix, teacher)?;
            fit.propose(
                params,
                width * layers.len(),
                predictions,
                code,
                None,
                alternative,
            )?;
        }
        if t.hidden == HiddenWidth::Adaptive && !fit.models.is_empty() {
            break;
        }
    }
    Ok(())
}
