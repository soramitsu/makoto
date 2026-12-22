//! Learn machine-sized output lengths and stream generated rows.
//!
//! Each training example supplies a whole graph or tree, an optional
//! horizon and one target sequence. Length rules operate on raw counts
//! or nonnegative sums before any byte clipping. The encoder and recurrent
//! readouts use the same search as [`super::fit_graph`] and [`super::fit_tree`].
//! The position input to the transition is the low byte of the zero-based
//! row index. `decoder.length` is unused and fitted as a zero placeholder.
//!
//! The iterator keeps fixed-size state after encoding. For very large
//! results consume a prefix or write the rows incrementally. Flat and
//! nested collection check output sizes and reserve fallibly.
//!
//! ```
//! use makoto_learn::{fold::Node,sequence::stream::{fit_tree,Source}};
//! let leaf = |n| Node { payload: vec![n], children: vec![None] };
//! let data = [leaf(0), leaf(3), leaf(7)];
//! let labels = [0,3,7].map(|n| (0..n).map(|i| vec![i%2]).collect());
//! let model = fit_tree(&data, &[0,1,2], &labels, 1, 1, None).unwrap().remove(0);
//! assert_eq!(model.count.source, Source::Feature(0));
//! let mut rows = model.stream(&[leaf(70_000)], None).unwrap();
//! assert_eq!(rows.len(), 70_000);
//! assert_eq!(rows.nth(256).unwrap().as_ref(), &[0]);
//! ```
use super::{
    check_graphs, check_labels, check_trees, encoder, graph_encoder, hidden_fold, hidden_graph,
    search, tree_context, tree_encoder, Decoder, Graph, Node,
};
mod count;
mod rows;
pub use count::{Length, Source};
pub use rows::{Row, Rows};
#[cfg(test)]
mod tests;

/// Graph encoder with clipped-sum pooling and a machine-sized count.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GraphModel {
    pub network: hidden_graph::MultiNetwork,
    pub decoder: Decoder,
    pub count: Length,
}

impl GraphModel {
    /// Validate the fitted encoder, active decoder heads and count rule.
    pub fn valid(&self) -> bool {
        graph_encoder(&self.network)
            && self.decoder.valid_readouts(self.network.node_weights.len())
            && self.count.valid(self.network.node_weights[0].len(), true)
    }

    /// Encode one graph and generate rows on demand. Returns `None` if
    /// the model, input or count is invalid, including a missing horizon
    /// for [`Source::Horizon`].
    pub fn stream(&self, graph: &Graph, horizon: Option<usize>) -> Option<Rows<'_>> {
        let net = &self.network;
        if !self.valid() || !graph.valid(net.node_weights[0].len(), net.edge_weights[0].len()) {
            return None;
        }
        let n = self.count.apply(self.count.source.graph(graph, horizon)?)?;
        let context = encoder::pool(net, graph);
        Some(Rows::new(
            &self.decoder,
            &context[..net.node_weights.len()],
            n,
        ))
    }

    /// Generate a checked, contiguous byte vector in row-major order.
    pub fn predict_flat(&self, graph: &Graph, horizon: Option<usize>) -> Option<Vec<u8>> {
        self.stream(graph, horizon)?.try_collect_flat()
    }

    /// Materialize separate byte vectors for every output row.
    pub fn predict(&self, graph: &Graph, horizon: Option<usize>) -> Option<Vec<Vec<u8>>> {
        self.stream(graph, horizon)?.collect_rows()
    }
}

/// Postorder tree encoder with a machine-sized count.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TreeModel {
    pub network: hidden_fold::MultiNetwork,
    pub decoder: Decoder,
    pub count: Length,
}

impl TreeModel {
    /// Validate the fitted encoder, active decoder heads and count rule.
    pub fn valid(&self) -> bool {
        tree_encoder(&self.network)
            && self.decoder.valid_readouts(self.network.payload.len())
            && self.count.valid(self.network.payload[0].len(), false)
    }

    /// Encode one postorder tree and generate rows on demand. Returns
    /// `None` for an invalid model or input, arithmetic overflow or a
    /// missing required horizon. Negative selected features are invalid.
    pub fn stream(&self, nodes: &[Node], horizon: Option<usize>) -> Option<Rows<'_>> {
        if !self.valid() {
            return None;
        }
        let context = tree_context(&self.network, nodes)?;
        let n = self.count.apply(self.count.source.tree(nodes, horizon)?)?;
        Some(Rows::new(
            &self.decoder,
            &context[..self.network.payload.len()],
            n,
        ))
    }

    /// Generate a checked, contiguous byte vector for one postorder tree.
    pub fn predict_flat(&self, nodes: &[Node], horizon: Option<usize>) -> Option<Vec<u8>> {
        self.stream(nodes, horizon)?.try_collect_flat()
    }

    /// Materialize separate byte vectors for every output row.
    pub fn predict(&self, nodes: &[Node], horizon: Option<usize>) -> Option<Vec<Vec<u8>>> {
        self.stream(nodes, horizon)?.collect_rows()
    }

    /// Generate one contiguous byte vector per input tree. Both the
    /// length rule and the decoder restart independently at each root.
    pub fn predict_forest_flat(
        &self,
        nodes: &[Node],
        roots: &[usize],
        horizons: Option<&[usize]>,
    ) -> Option<Vec<Vec<u8>>> {
        if !self.valid() || horizons.is_some_and(|hs| hs.len() != roots.len()) {
            return None;
        }
        let net = &self.network;
        let contexts = encoder::Forest::new(
            nodes,
            roots,
            net.payload[0].len(),
            net.children.len(),
            net.payload.len(),
        )?
        .contexts(net);
        let mut results = Vec::new();
        results.try_reserve_exact(roots.len()).ok()?;
        for (i, x) in contexts.iter().enumerate() {
            let data = tree_at(nodes, roots, i);
            let n = self
                .count
                .apply(self.count.source.tree(data, horizons.map(|hs| hs[i]))?)?;
            results.push(Rows::new(&self.decoder, &x[..net.payload.len()], n).try_collect_flat()?);
        }
        Some(results)
    }
}

// The forest and all absolute indices have already been validated.
fn tree_at<'a>(nodes: &'a [Node], roots: &[usize], i: usize) -> &'a [Node] {
    let start = if i == 0 { 0 } else { roots[i - 1] + 1 };
    &nodes[start..=roots[i]]
}

/// Learn a graph-to-stream model. Arguments match [`super::fit_graph`]
/// with optional additional per-graph horizons. Output lengths must fit
/// exactly. An empty model list means no proposed count fits every input.
#[allow(clippy::too_many_arguments)]
pub fn fit_graph(
    graphs: &[Graph],
    labels: &[Vec<Vec<u8>>],
    node_width: usize,
    edge_width: usize,
    max_hops: usize,
    width: usize,
    channels: usize,
    horizons: Option<&[usize]>,
) -> Result<Vec<GraphModel>, String> {
    check_labels(labels, graphs.len(), width, channels, true)?;
    check_graphs(graphs, node_width, edge_width, max_hops)?;
    let Some(count) = count::learn(labels, node_width, true, horizons, |source, i| {
        source.graph(&graphs[i], horizons.map(|hs| hs[i]))
    })?
    else {
        return Ok(vec![]);
    };
    let mut search = search::Search::streaming(labels, width, channels);
    encoder::graphs(node_width, edge_width, width, max_hops, |net| {
        let contexts = graphs.iter().map(|g| encoder::pool(&net, g)).collect();
        search.consider(net, contexts)
    });
    Ok(search
        .best
        .into_iter()
        .map(|(network, decoder)| GraphModel {
            network,
            decoder,
            count,
        })
        .collect())
}

/// Learn a model from consecutive postorder trees. Each absolute root
/// index marks the end of a tree. With horizons, supply exactly one per
/// tree. An empty model list means no proposed count fits every input.
pub fn fit_tree(
    nodes: &[Node],
    roots: &[usize],
    labels: &[Vec<Vec<u8>>],
    width: usize,
    channels: usize,
    horizons: Option<&[usize]>,
) -> Result<Vec<TreeModel>, String> {
    check_labels(labels, roots.len(), width, channels, true)?;
    let (mut forest, fields, links) = check_trees(nodes, roots, width)?;
    let Some(count) = count::learn(labels, fields, false, horizons, |source, i| {
        source.tree(tree_at(nodes, roots, i), horizons.map(|hs| hs[i]))
    })?
    else {
        return Ok(vec![]);
    };
    let mut search = search::Search::streaming(labels, width, channels);
    encoder::trees(fields, links, width, |net| {
        let contexts = forest.contexts(&net);
        search.consider(net, contexts)
    });
    Ok(search
        .best
        .into_iter()
        .map(|(network, decoder)| TreeModel {
            network,
            decoder,
            count,
        })
        .collect())
}
