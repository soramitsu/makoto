//! Learn when to stop generating rows, independently of an output count.
//!
//! The decoder prepares the first row, checks the stop condition, emits
//! only when it is false, then updates all channels simultaneously. Each
//! input also has a safety limit. Reaching it reveals no information about
//! the next row. A shorter sequence, including an empty one, implies that
//! the first omitted row must satisfy the stop condition.
//!
//! Fitting uses the observed rows for the initial and transition heads.
//! It runs each proposed decoder on its own predictions, including one
//! hidden step beyond every uncapped sequence. A stop test must separate
//! every emitted row from every inferred terminal row. Missing terminal
//! values can make several rules consistent with the observations. Check
//! on independent inputs before relying on a learned stopping policy.
//!
//! ```
//! use makoto_learn::{fold::Node, sequence::stop::{fit_tree, Op, Operand, Stop}};
//! let leaf = |n| Node { payload:vec![n], children:vec![None] };
//! let nodes = [leaf(0), leaf(3), leaf(4), leaf(8), leaf(12)];
//! let labels = [0,3,4,8,12].map(|n| (4..=n).rev().map(|x|vec![x]).collect());
//! let net = fit_tree(&nodes,&[0,1,2,3,4],&labels,1,1,None).unwrap().remove(0);
//! assert_eq!(net.stop, Stop{channel:0, op:Op::Le, rhs:Operand::Constant(3)});
//! assert_eq!(net.predict_flat(&[leaf(7)],None).unwrap(), [7,6,5,4]);
//! assert_eq!(net.predict_flat(&[leaf(7)],Some(2)).unwrap(), [7,6]);
//! ```
use super::{
    check_graphs, check_labels, check_trees, encoder, graph_encoder, hidden_fold, hidden_graph,
    stream, tree_context, tree_encoder, Context, Decoder, Graph, Node, MAX_WIDTH,
};
#[cfg(test)]
mod tests;
pub(super) mod train;

/// Maximum emitted rows when the caller supplies no limit.
pub const DEFAULT_LIMIT: usize = 4096;

/// Comparison that terminates the sequence.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    /// Stop when the selected byte is at most the right operand.
    Le,
    /// Stop when the selected byte is at least the right operand.
    Ge,
}

/// Select a byte from the current row or the fixed encoder context,
/// or use an inferred constant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Operand {
    Constant(u8),
    Channel(usize),
    Context(usize),
}

/// Compare two bytes before emitting the current row.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stop {
    pub channel: usize,
    pub op: Op,
    pub rhs: Operand,
}

impl Stop {
    fn valid(self, width: usize, channels: usize) -> bool {
        self.channel < channels
            && match self.rhs {
                Operand::Constant(_) => true,
                Operand::Channel(i) => i < channels && i != self.channel,
                Operand::Context(i) => i < width,
            }
    }

    fn operands(self, row: &[u8], context: &[u8]) -> (u8, u8) {
        (
            row[self.channel],
            match self.rhs {
                Operand::Constant(v) => v,
                Operand::Channel(i) => row[i],
                Operand::Context(i) => context[i],
            },
        )
    }

    fn fires(self, row: &[u8], context: &[u8]) -> bool {
        let (a, b) = self.operands(row, context);
        match self.op {
            Op::Le => a <= b,
            Op::Ge => a >= b,
        }
    }

    /// For independent, converging unit translations, return the number
    /// of gap bytes closed per step. The first crossing occurs in
    /// ceil(gap / stride) steps, including a zero gap at the start.
    /// For `Le`, gap is left minus right floored at zero. Reverse the
    /// subtraction for `Ge`. Missing or incompatible heads return `None`.
    pub fn stride(self, decoder: &Decoder) -> Option<usize> {
        let width = decoder.initial.first()?.weights.len();
        if !self.valid(width, decoder.initial.len())
            || !decoder.valid_readouts(width)
            || !decoder.translations(width)
        {
            return None;
        }
        self.unit_stride(decoder)
    }

    fn unit_stride(self, d: &Decoder) -> Option<usize> {
        let sign = if self.op == Op::Le { 1 } else { -1 };
        let a = -sign * d.transition[self.channel].bias;
        let b = match self.rhs {
            Operand::Channel(i) => sign * d.transition[i].bias,
            _ => 0,
        };
        ((0..=1).contains(&a) && (0..=1).contains(&b) && a + b > 0).then_some((a + b) as usize)
    }

    fn generate(self, d: &Decoder, context: &[u8], limit: usize) -> Option<Vec<u8>> {
        if limit == 0 {
            return Some(vec![]);
        }
        if let Some(stride) = self
            .unit_stride(d)
            .filter(|_| d.translations(context.len()))
        {
            let a = d.initial[self.channel].value(context);
            let b = match self.rhs {
                Operand::Constant(v) => v,
                Operand::Channel(i) => d.initial[i].value(context),
                Operand::Context(i) => context[i],
            };
            let gap = match self.op {
                Op::Le => a.saturating_sub(b),
                Op::Ge => b.saturating_sub(a),
            };
            let n = limit.min(usize::from(gap).div_ceil(stride));
            return Some(d.generate_count(context, n as u8));
        }
        Rows::new(self, d, context, limit).try_collect_flat()
    }
}

#[derive(Debug, Clone)]
enum Guard<'a> {
    Comparison(Stop),
    Boolean(&'a super::predicate::Predicate),
}

/// A lazy stream of accepted rows. Its upper bound is the unused safety
/// budget. The first row satisfying the stop test is never returned.
#[derive(Debug, Clone)]
pub struct Rows<'a> {
    inner: stream::Rows<'a>,
    guard: Guard<'a>,
    index: u8,
    context: Context,
    done: bool,
}

impl<'a> Rows<'a> {
    fn new(stop: Stop, d: &'a Decoder, x: &[u8], n: usize) -> Self {
        Self::from_guard(Guard::Comparison(stop), d, x, n)
    }

    pub(super) fn boolean(
        p: &'a super::predicate::Predicate,
        d: &'a Decoder,
        x: &[u8],
        n: usize,
    ) -> Self {
        Self::from_guard(Guard::Boolean(p), d, x, n)
    }

    fn from_guard(guard: Guard<'a>, d: &'a Decoder, x: &[u8], n: usize) -> Self {
        let mut context = [0; MAX_WIDTH];
        context[..x.len()].copy_from_slice(x);
        Self {
            inner: stream::Rows::new(d, x, n),
            guard,
            index: 0,
            context,
            done: false,
        }
    }

    /// Materialize the remaining rows without reserving the full caller
    /// budget. Return `None` if the actual result cannot be reserved.
    pub fn try_collect_flat(mut self) -> Option<Vec<u8>> {
        let mut out = Vec::new();
        let mut span = 256usize;
        while !self.done && self.inner.len() != 0 {
            let checkpoint = self.inner.current()?;
            let start = out.len();
            for i in 1..=span.min(self.inner.len()) {
                let Some(row) = self.next() else {
                    return Some(out);
                };
                out.try_reserve(row.as_ref().len()).ok()?;
                out.extend_from_slice(row.as_ref());
                // The entire recurrent state consists of the row and the
                // position byte. If both repeat with no stop, only the
                // budget can terminate the remaining periodic sequence.
                if i.is_multiple_of(256) && self.inner.current() == Some(checkpoint) {
                    let remaining = self.inner.len().checked_mul(row.as_ref().len())?;
                    let bytes = out.len().checked_add(remaining)?;
                    out.try_reserve_exact(remaining).ok()?;
                    while out.len() < bytes {
                        let copy = (out.len() - start).min(bytes - out.len());
                        out.extend_from_within(start..start + copy);
                    }
                    return Some(out);
                }
            }
            span = span.saturating_mul(2);
        }
        Some(out)
    }
}

impl Iterator for Rows<'_> {
    type Item = stream::Row;
    fn next(&mut self) -> Option<Self::Item> {
        if self.done {
            return None;
        }
        let row = self.inner.current()?;
        let stop = match self.guard {
            Guard::Comparison(rule) => rule.fires(row.as_ref(), &self.context),
            Guard::Boolean(rule) => rule.fires(row.as_ref(), &self.context, self.index),
        };
        if stop {
            self.done = true;
            return None;
        }
        self.index = self.index.wrapping_add(1);
        self.inner.next()
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        (0, Some(if self.done { 0 } else { self.inner.len() }))
    }
}

impl std::iter::FusedIterator for Rows<'_> {}

pub(super) fn rows(bytes: Vec<u8>, channels: usize) -> Option<Vec<Vec<u8>>> {
    let mut ys = Vec::new();
    ys.try_reserve_exact(bytes.len() / channels).ok()?;
    for row in bytes.chunks_exact(channels) {
        let mut y = Vec::new();
        y.try_reserve_exact(channels).ok()?;
        y.extend_from_slice(row);
        ys.push(y);
    }
    Some(ys)
}

/// A graph encoder with clipped-sum pooling and a learned stop test.
/// The decoder's byte-length head is unused.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GraphModel {
    pub network: hidden_graph::MultiNetwork,
    pub decoder: Decoder,
    pub stop: Stop,
}

impl GraphModel {
    pub fn valid(&self) -> bool {
        let w = self.network.node_weights.len();
        graph_encoder(&self.network)
            && self.decoder.valid_readouts(w)
            && self.stop.valid(w, self.decoder.initial.len())
    }

    fn context(&self, g: &Graph) -> Option<Context> {
        let net = &self.network;
        (self.valid() && g.valid(net.node_weights[0].len(), net.edge_weights[0].len()))
            .then(|| encoder::pool(net, g))
    }

    /// Generate until the first stop or the safety limit.
    pub fn stream(&self, g: &Graph, limit: Option<usize>) -> Option<Rows<'_>> {
        let x = self.context(g)?;
        Some(Rows::new(
            self.stop,
            &self.decoder,
            &x[..self.network.node_weights.len()],
            limit.unwrap_or(DEFAULT_LIMIT),
        ))
    }

    /// Return accepted rows as contiguous bytes.
    pub fn predict_flat(&self, g: &Graph, limit: Option<usize>) -> Option<Vec<u8>> {
        let x = self.context(g)?;
        self.stop.generate(
            &self.decoder,
            &x[..self.network.node_weights.len()],
            limit.unwrap_or(DEFAULT_LIMIT),
        )
    }

    pub fn predict(&self, g: &Graph, limit: Option<usize>) -> Option<Vec<Vec<u8>>> {
        rows(self.predict_flat(g, limit)?, self.decoder.initial.len())
    }
}

/// A postorder tree encoder with a learned stop test. The decoder's
/// byte-length head is unused.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TreeModel {
    pub network: hidden_fold::MultiNetwork,
    pub decoder: Decoder,
    pub stop: Stop,
}

impl TreeModel {
    pub fn valid(&self) -> bool {
        let w = self.network.payload.len();
        tree_encoder(&self.network)
            && self.decoder.valid_readouts(w)
            && self.stop.valid(w, self.decoder.initial.len())
    }

    fn context(&self, nodes: &[Node]) -> Option<Context> {
        if !self.valid() {
            return None;
        }
        tree_context(&self.network, nodes)
    }

    /// Generate until the first stop or the safety limit.
    pub fn stream(&self, nodes: &[Node], limit: Option<usize>) -> Option<Rows<'_>> {
        let x = self.context(nodes)?;
        Some(Rows::new(
            self.stop,
            &self.decoder,
            &x[..self.network.payload.len()],
            limit.unwrap_or(DEFAULT_LIMIT),
        ))
    }

    /// Return accepted rows as contiguous bytes.
    pub fn predict_flat(&self, nodes: &[Node], limit: Option<usize>) -> Option<Vec<u8>> {
        let x = self.context(nodes)?;
        self.stop.generate(
            &self.decoder,
            &x[..self.network.payload.len()],
            limit.unwrap_or(DEFAULT_LIMIT),
        )
    }

    pub fn predict(&self, nodes: &[Node], limit: Option<usize>) -> Option<Vec<Vec<u8>>> {
        rows(self.predict_flat(nodes, limit)?, self.decoder.initial.len())
    }

    /// Restart both the test and decoder for each consecutive tree.
    pub fn predict_forest_flat(
        &self,
        nodes: &[Node],
        roots: &[usize],
        limits: Option<&[usize]>,
    ) -> Option<Vec<Vec<u8>>> {
        if !self.valid() || limits.is_some_and(|xs| xs.len() != roots.len()) {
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
        contexts
            .iter()
            .enumerate()
            .map(|(i, x)| {
                self.stop.generate(
                    &self.decoder,
                    &x[..net.payload.len()],
                    limits.map_or(DEFAULT_LIMIT, |xs| xs[i]),
                )
            })
            .collect()
    }
}

/// Learn from whole graph trajectories. One optional safety limit per
/// graph controls whether the end is observed. Returns no candidate if
/// every trajectory is capped or no proposed rule fits the stopping times.
#[allow(clippy::too_many_arguments)]
pub fn fit_graph(
    graphs: &[Graph],
    labels: &[Vec<Vec<u8>>],
    node_width: usize,
    edge_width: usize,
    max_hops: usize,
    width: usize,
    channels: usize,
    limits: Option<&[usize]>,
) -> Result<Vec<GraphModel>, String> {
    check_labels(labels, graphs.len(), width, channels, true)?;
    check_graphs(graphs, node_width, edge_width, max_hops)?;
    let Some(mut search) =
        train::Search::<_, train::Rules>::new(labels, width, channels, limits, ())?
    else {
        return Ok(vec![]);
    };
    encoder::graphs(node_width, edge_width, width, max_hops, |net| {
        let contexts = graphs.iter().map(|g| encoder::pool(&net, g)).collect();
        search.consider(net, contexts)
    });
    Ok(search
        .best
        .into_iter()
        .map(|(network, decoder, stop)| GraphModel {
            network,
            decoder,
            stop,
        })
        .collect())
}

/// Learn from sequences of postorder trees. Child and root indices refer
/// to the whole forest. Supply one sequence and optionally one limit per
/// root. As for [`fit_graph`], one uncapped training example is required.
pub fn fit_tree(
    nodes: &[Node],
    roots: &[usize],
    labels: &[Vec<Vec<u8>>],
    width: usize,
    channels: usize,
    limits: Option<&[usize]>,
) -> Result<Vec<TreeModel>, String> {
    check_labels(labels, roots.len(), width, channels, true)?;
    let (mut forest, fields, links) = check_trees(nodes, roots, width)?;
    let Some(mut search) =
        train::Search::<_, train::Rules>::new(labels, width, channels, limits, ())?
    else {
        return Ok(vec![]);
    };
    encoder::trees(fields, links, width, |net| {
        let contexts = forest.contexts(&net);
        search.consider(net, contexts)
    });
    Ok(search
        .best
        .into_iter()
        .map(|(network, decoder, stop)| TreeModel {
            network,
            decoder,
            stop,
        })
        .collect())
}
