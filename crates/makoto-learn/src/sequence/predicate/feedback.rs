//! Use an existing stop function during encoder and decoder selection.
use super::{
    check_graphs, check_labels, check_trees, encoder, hidden_fold, hidden_graph, Context, Decoder,
    Graph, Node, Search,
};
use crate::sequence::stop::train::Classifier;

/// A fitted encoder, its decoder and the accepted predictions in input order.
/// Each prediction contains the flat row-major bytes for a single input.
/// The decoder's length head is unused.
pub type CustomFit<N> = (N, Decoder, Vec<Vec<u8>>);

struct Checked {
    width: usize,
    predictions: Vec<Vec<u8>>,
}

impl<F: FnMut(&[u8], &[u8], usize) -> Option<bool>> Classifier<F> for Checked {
    type Output = Vec<Vec<u8>>;
    const NEEDS_TERMINAL: bool = false;

    fn new(width: usize, _: usize) -> Self {
        Self {
            width,
            predictions: Vec::new(),
        }
    }

    fn start(&mut self, rows: usize, channels: usize) -> Option<()> {
        let mut bytes = Vec::new();
        bytes.try_reserve_exact(rows.checked_mul(channels)?).ok()?;
        self.predictions.try_reserve(1).ok()?;
        self.predictions.push(bytes);
        Some(())
    }

    fn observe(
        &mut self,
        row: &[u8],
        context: &Context,
        index: usize,
        terminal: bool,
        test: &mut F,
    ) -> Option<()> {
        if test(row, &context[..self.width], index)? != terminal {
            return None;
        }
        if !terminal {
            self.predictions.last_mut()?.extend_from_slice(row);
        }
        Some(())
    }

    fn select(self, _: usize) -> Option<Self::Output> {
        Some(self.predictions)
    }
}

/// Fit graph sequences using a supplied stop function. The callback receives
/// the candidate's current row, pooled context and full zero-based index.
/// Return `Some(true)` to stop before emission, `Some(false)` to continue,
/// or `None` to reject the candidate. Every decision must match the teacher's
/// observed length exactly. Distinct trial decoders can visit the same state
/// repeatedly, so provide deterministic decisions for a given argument triple.
///
/// Capped runs have no omitted state to check. All examples may be capped.
/// Supply one limit per graph or use the default of 4,096 rows per graph.
/// Returns the best candidate by row error or an empty vector on no match.
/// To run it again, install the returned network and decoder in a
/// [graph model](super::GraphModel) with a placeholder false leaf and call
/// [stream_until](super::GraphModel::stream_until) with your test.
#[allow(clippy::too_many_arguments)]
pub fn fit_graph_until(
    graphs: &[Graph],
    labels: &[Vec<Vec<u8>>],
    node_width: usize,
    edge_width: usize,
    max_hops: usize,
    width: usize,
    channels: usize,
    limits: Option<&[usize]>,
    test: impl FnMut(&[u8], &[u8], usize) -> Option<bool>,
) -> Result<Vec<CustomFit<hidden_graph::MultiNetwork>>, String> {
    check_labels(labels, graphs.len(), width, channels, true)?;
    check_graphs(graphs, node_width, edge_width, max_hops)?;
    let Some(mut search) = Search::<_, Checked, _>::new(labels, width, channels, limits, test)?
    else {
        return Ok(vec![]);
    };
    encoder::graphs(node_width, edge_width, width, max_hops, |net| {
        let contexts = graphs.iter().map(|g| encoder::pool(&net, g)).collect();
        search.consider(net, contexts)
    });
    Ok(search.best.into_iter().collect())
}

/// Fit tree sequences with the same callback contract as [fit_graph_until].
/// Children and roots are absolute indices into the postorder forest.
/// The context is the root state, and the position resets at each new tree.
pub fn fit_tree_until(
    nodes: &[Node],
    roots: &[usize],
    labels: &[Vec<Vec<u8>>],
    width: usize,
    channels: usize,
    limits: Option<&[usize]>,
    test: impl FnMut(&[u8], &[u8], usize) -> Option<bool>,
) -> Result<Vec<CustomFit<hidden_fold::MultiNetwork>>, String> {
    check_labels(labels, roots.len(), width, channels, true)?;
    let (mut forest, fields, links) = check_trees(nodes, roots, width)?;
    let Some(mut search) = Search::<_, Checked, _>::new(labels, width, channels, limits, test)?
    else {
        return Ok(vec![]);
    };
    encoder::trees(fields, links, width, |net| {
        let contexts = forest.contexts(&net);
        search.consider(net, contexts)
    });
    Ok(search.best.into_iter().collect())
}
