//! Sequence generation conditioned on a whole graph or tree.
//!
//! A graph encoder pools its final vertex states by clipped sum. A tree
//! encoder uses the final root state. The decoder learns the number of
//! rows, the first row, and a shared update from context, previous row and
//! position. All three operations produce bytes. The learned length bounds
//! every rollout, even if a transition cycles. No per-node alignments or
//! supervision of internal states are needed. For machine-sized counts and
//! incremental decoding, use [`stream`].
//!
//! Training requires exact lengths. Coefficients are fitted with observed
//! previous rows, then candidates are ranked by errors on their own rollouts.
//! The bounded encoder and coefficient search can miss a valid solution.
//! An exact training fit alone gives no guarantee on new inputs.
//!
//! ```
//! use makoto_learn::{fold::Node, sequence::fit_tree};
//! let leaf = |n| Node { payload: vec![n], children: vec![None] };
//! let nodes = [leaf(0), leaf(1), leaf(3), leaf(6)];
//! let labels = [0u8, 1, 3, 6].map(|n| (1..=n).rev().map(|v| vec![v]).collect());
//! let model = fit_tree(&nodes, &[0, 1, 2, 3], &labels, 1, 1).unwrap().remove(0);
//! assert_eq!(model.predict_flat(&[leaf(5)]).unwrap(), [5, 4, 3, 2, 1]);
//! ```

use crate::{
    feature_graph::MAX_CHANNELS,
    fold::Node,
    graph::MAX_HOPS,
    hidden_fold,
    hidden_graph::{self, Graph, MAX_OUTPUTS, MAX_WIDTH},
};

mod encoder;
pub mod function;
pub mod predicate;
mod search;
pub mod stop;
pub mod stream;
#[cfg(test)]
mod tests;

/// One byte of length leaves room for up to 255 rows independent of input size.
pub const MAX_ROWS: usize = u8::MAX as usize;
const MAX_FEATURES: usize = MAX_WIDTH + MAX_OUTPUTS + 1;
type Context = [u8; MAX_WIDTH];

/// A dot product plus bias, clipped to an unsigned byte.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Head {
    /// One coefficient in −2..=2 per input feature.
    pub weights: Vec<i32>,
    /// Signed offset in −255..=255.
    pub bias: i32,
}

impl Head {
    fn valid(&self, features: usize) -> bool {
        self.weights.len() == features
            && (-255..=255).contains(&self.bias)
            && self.weights.iter().all(|x| (-2..=2).contains(x))
    }

    fn value(&self, features: &[u8]) -> u8 {
        self.weights
            .iter()
            .zip(features)
            .fold(self.bias, |sum, (&w, &x)| sum + w * i32::from(x))
            .clamp(0, 255) as u8
    }
}

/// A length predictor, one initial readout and a shared recurrent update.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Decoder {
    /// Receives only the context vector. A zero result emits nothing.
    pub length: Head,
    /// One head per byte of the first row, each receiving only the context.
    pub initial: Vec<Head>,
    /// One head per byte of every subsequent row. Inputs are the context,
    /// the entire previous row, and the low byte of the new row's zero-based
    /// index (1..=254 for the byte-length decoder).
    /// Channels are updated simultaneously.
    pub transition: Vec<Head>,
}

impl Decoder {
    /// Validate context width, row width, coefficient shapes and bounds.
    pub fn valid(&self, width: usize) -> bool {
        self.length.valid(width) && self.valid_readouts(width)
    }

    fn valid_readouts(&self, width: usize) -> bool {
        let channels = self.initial.len();
        (1..=MAX_WIDTH).contains(&width)
            && (1..=MAX_OUTPUTS).contains(&channels)
            && self.initial.iter().all(|h| h.valid(width))
            && self.transition.len() == channels
            && self
                .transition
                .iter()
                .all(|h| h.valid(width + channels + 1))
    }

    /// Whether every transition only adds a fixed bias to its own channel.
    /// For such updates, repeated clipping is equivalent to clipping once
    /// at the requested index because all steps have the same sign.
    pub fn indexable(&self) -> bool {
        let width = self.length.weights.len();
        self.valid(width) && self.translations(width)
    }

    fn translations(&self, width: usize) -> bool {
        self.transition.iter().enumerate().all(|(c, h)| {
            h.weights
                .iter()
                .enumerate()
                .all(|(i, &w)| w == i32::from(i == width + c))
        })
    }

    // Specialize common row sizes once so adjacent outputs can be evaluated
    // independently and without a temporary previous-row buffer.
    fn fill<const C: usize>(&self, context: &[u8], n: usize) -> Vec<u8> {
        let first: [i32; C] = std::array::from_fn(|i| self.initial[i].value(context).into());
        let step: [i32; C] = std::array::from_fn(|i| self.transition[i].bias);
        let mut bytes = vec![0; n * C];
        for (i, row) in bytes.chunks_exact_mut(C).enumerate() {
            for c in 0..C {
                row[c] = (first[c] + (i as i32) * step[c]).clamp(0, 255) as u8;
            }
        }
        bytes
    }

    // Compile maps with at most one predecessor per channel into a
    // gather from the previous row plus a position-dependent offset.
    // Keep the context contribution outside the recurrence without
    // clipping it until the complete update has been evaluated.
    fn sparse<const C: usize>(&self, context: &[u8], n: usize) -> Option<Vec<u8>> {
        #[derive(Clone, Copy, Default)]
        struct Update {
            source: usize,
            gain: i32,
            offset: i32,
            slope: i32,
        }
        let width = context.len();
        let mut updates = [Update::default(); C];
        for (step, h) in updates.iter_mut().zip(&self.transition) {
            step.offset = h.bias
                + context
                    .iter()
                    .zip(&h.weights)
                    .map(|(&x, &w)| w * i32::from(x))
                    .sum::<i32>();
            step.slope = h.weights[width + C];
            for (i, &w) in h.weights[width..width + C].iter().enumerate() {
                if w != 0 {
                    if step.gain != 0 {
                        return None;
                    }
                    step.source = i;
                    step.gain = w;
                }
            }
        }
        let mut row: [u8; C] = std::array::from_fn(|i| self.initial[i].value(context));
        let mut bytes = Vec::with_capacity(C * n);
        bytes.extend(row);
        for i in 1..n {
            let previous = row;
            for (x, step) in row.iter_mut().zip(&updates) {
                let next = step.offset
                    + step.slope * (i as i32)
                    + step.gain * i32::from(previous[step.source]);
                *x = next.clamp(0, 255) as u8;
            }
            bytes.extend(row);
        }
        Some(bytes)
    }

    /// Generate consecutive output bytes in row-major order given a
    /// context of 1..=4 bytes. Returns `None` for incompatible shapes.
    pub fn predict_flat(&self, context: &[u8]) -> Option<Vec<u8>> {
        self.valid(context.len()).then(|| self.generate(context))
    }

    fn generate(&self, context: &[u8]) -> Vec<u8> {
        self.generate_count(context, self.length.value(context))
    }

    fn generate_count(&self, context: &[u8], n: u8) -> Vec<u8> {
        let n = usize::from(n);
        let channels = self.initial.len();
        if n == 0 {
            return vec![];
        }
        if n > 1 && channels <= 2 && self.translations(context.len()) {
            return if channels == 1 {
                self.fill::<1>(context, n)
            } else {
                self.fill::<2>(context, n)
            };
        }
        if n >= 8 {
            let result = match channels {
                1 => self.sparse::<1>(context, n),
                2 => self.sparse::<2>(context, n),
                3 => self.sparse::<3>(context, n),
                4 => self.sparse::<4>(context, n),
                _ => None,
            };
            if let Some(bytes) = result {
                return bytes;
            }
        }
        let mut bytes = Vec::with_capacity(n * channels);
        bytes.extend(self.initial.iter().map(|h| h.value(context)));
        let end = context.len() + channels;
        let mut features = [0u8; MAX_FEATURES];
        features[..context.len()].copy_from_slice(context);
        for i in 1..n {
            features[context.len()..end].copy_from_slice(&bytes[bytes.len() - channels..]);
            features[end] = i as u8;
            bytes.extend(self.transition.iter().map(|h| h.value(&features)));
        }
        bytes
    }
}

fn graph_encoder(net: &hidden_graph::MultiNetwork) -> bool {
    let width = net.node_weights.len();
    net.valid()
        && net.readout.len() == width
        && hidden_graph::identity(&net.readout)
        && net.bias.iter().all(|&b| b == 0)
}

/// A graph network with identity readout followed by a sequence decoder.
/// The root index has no effect on pooled contexts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GraphModel {
    pub network: hidden_graph::MultiNetwork,
    pub decoder: Decoder,
}

impl GraphModel {
    /// Check the graph encoder, identity readout and decoder dimensions.
    pub fn valid(&self) -> bool {
        graph_encoder(&self.network) && self.decoder.valid(self.network.node_weights.len())
    }

    /// Generate flat row-major bytes for one graph.
    pub fn predict_flat(&self, graph: &Graph) -> Option<Vec<u8>> {
        let net = &self.network;
        if !self.valid() || !graph.valid(net.node_weights[0].len(), net.edge_weights[0].len()) {
            return None;
        }
        let context = encoder::pool(net, graph);
        Some(self.decoder.generate(&context[..net.node_weights.len()]))
    }

    /// Generate a sequence of byte rows for one graph.
    pub fn predict(&self, graph: &Graph) -> Option<Vec<Vec<u8>>> {
        Some(
            self.predict_flat(graph)?
                .chunks_exact(self.decoder.initial.len())
                .map(<[u8]>::to_vec)
                .collect(),
        )
    }
}

fn tree_encoder(net: &hidden_fold::MultiNetwork) -> bool {
    let width = net.payload.len();
    net.valid()
        && net.readout.len() == width
        && hidden_graph::identity(&net.readout)
        && net.output_bias.iter().all(|&b| b == 0)
}

fn tree_context(net: &hidden_fold::MultiNetwork, nodes: &[Node]) -> Option<Context> {
    if let [node] = nodes {
        // A leaf needs only its payload projection. Avoid materializing
        // the forest and decoder result lists for a single input.
        if !hidden_fold::schema(nodes, net.payload[0].len(), net.children.len()) {
            return None;
        }
        let mut context = [0u8; MAX_WIDTH];
        for ((x, weights), &bias) in context.iter_mut().zip(&net.payload).zip(&net.bias) {
            let value = weights
                .iter()
                .zip(&node.payload)
                .fold(i64::from(bias), |sum, (&w, &v)| sum + i64::from(w) * v);
            *x = value.clamp(0, 255) as u8;
        }
        return Some(context);
    }
    encoder::Forest::new(
        nodes,
        &[nodes.len().checked_sub(1)?],
        net.payload[0].len(),
        net.children.len(),
        net.payload.len(),
    )?
    .contexts(net)
    .pop()
}

/// A postorder fold with identity readout followed by a sequence decoder.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TreeModel {
    pub network: hidden_fold::MultiNetwork,
    pub decoder: Decoder,
}

impl TreeModel {
    /// Check the tree encoder, identity readout and decoder dimensions.
    pub fn valid(&self) -> bool {
        tree_encoder(&self.network) && self.decoder.valid(self.network.payload.len())
    }

    fn contexts(&self, nodes: &[Node], roots: &[usize]) -> Option<Vec<Context>> {
        let net = &self.network;
        if !self.valid() {
            return None;
        }
        Some(
            encoder::Forest::new(
                nodes,
                roots,
                net.payload[0].len(),
                net.children.len(),
                net.payload.len(),
            )?
            .contexts(net),
        )
    }

    /// Generate one flat byte vector per tree, resetting the decoder at
    /// every root. Use the same absolute postorder indices as in [`fit_tree`].
    pub fn predict_forest_flat(&self, nodes: &[Node], roots: &[usize]) -> Option<Vec<Vec<u8>>> {
        let net = &self.network;
        let contexts = self.contexts(nodes, roots)?;
        Some(
            contexts
                .iter()
                .map(|x| self.decoder.generate(&x[..net.payload.len()]))
                .collect(),
        )
    }

    /// Generate flat row-major bytes for a single postorder tree. Inference
    /// is iterative and uses no call stack proportional to tree depth.
    pub fn predict_flat(&self, nodes: &[Node]) -> Option<Vec<u8>> {
        if !self.valid() {
            return None;
        }
        let x = tree_context(&self.network, nodes)?;
        Some(self.decoder.generate(&x[..self.network.payload.len()]))
    }

    /// Generate a sequence of byte rows for one postorder tree.
    pub fn predict(&self, nodes: &[Node]) -> Option<Vec<Vec<u8>>> {
        Some(
            self.predict_flat(nodes)?
                .chunks_exact(self.decoder.initial.len())
                .map(<[u8]>::to_vec)
                .collect(),
        )
    }
}

fn check_labels(
    labels: &[Vec<Vec<u8>>],
    count: usize,
    width: usize,
    channels: usize,
    streaming: bool,
) -> Result<(), String> {
    if !(1..=MAX_WIDTH).contains(&width)
        || !(1..=MAX_OUTPUTS).contains(&channels)
        || labels.len() != count
        || labels
            .iter()
            .any(|ys| (!streaming && ys.len() > MAX_ROWS) || ys.iter().any(|y| y.len() != channels))
    {
        let rows = if streaming { "rows" } else { "0..=255 rows" };
        return Err(format!("expected 1..=4 hidden channels and one sequence of {rows} with 1..=8 bytes per row for each input"));
    }
    Ok(())
}

fn check_graphs(
    graphs: &[Graph],
    node_width: usize,
    edge_width: usize,
    max_hops: usize,
) -> Result<(), String> {
    if !(1..=MAX_CHANNELS).contains(&node_width)
        || edge_width > MAX_CHANNELS
        || !(1..=MAX_HOPS).contains(&max_hops)
        || !(1..=4096).contains(&graphs.len())
        || graphs.iter().any(|g| !g.valid(node_width, edge_width))
        || graphs
            .iter()
            .map(|g| g.nodes.len() + g.edges.len())
            .sum::<usize>()
            > 262144
    {
        return Err("expected 1..=8 hops and 1..=4096 valid graphs with at most 262144 total vertices and edges".into());
    }
    Ok(())
}

/// Fit a pooled graph encoder and an autoregressive decoder from whole
/// sequences. `node_width` and `edge_width` are the feature dimensions.
/// Tries up to `max_hops` rounds of message passing with `width` hidden bytes.
/// `channels` gives the row width even when every output sequence is empty.
/// Returns the best model found, or an empty vector if no proposed encoder
/// and length head reproduce all observed lengths at this width.
pub fn fit_graph(
    graphs: &[Graph],
    labels: &[Vec<Vec<u8>>],
    node_width: usize,
    edge_width: usize,
    max_hops: usize,
    width: usize,
    channels: usize,
) -> Result<Vec<GraphModel>, String> {
    check_labels(labels, graphs.len(), width, channels, false)?;
    check_graphs(graphs, node_width, edge_width, max_hops)?;
    let mut search = search::Search::new(labels, width, channels);
    encoder::graphs(node_width, edge_width, width, max_hops, |net| {
        let contexts = graphs.iter().map(|g| encoder::pool(&net, g)).collect();
        search.consider(net, contexts)
    });
    Ok(search
        .best
        .into_iter()
        .map(|(network, decoder)| GraphModel { network, decoder })
        .collect())
}

fn check_trees<'a>(
    nodes: &'a [Node],
    roots: &'a [usize],
    width: usize,
) -> Result<(encoder::Forest<'a>, usize, usize), String> {
    let node = nodes.first().ok_or("empty forest")?;
    let fields = node.payload.len();
    let links = node.children.len();
    if !(1..=16).contains(&fields) || !(1..=2).contains(&links) || nodes.len() > 65536 {
        return Err("expected a postorder forest with 1..=65536 nodes, 1..=16 payloads, one or two child slots and one root per tree".into());
    }
    let forest = encoder::Forest::new(nodes, roots, fields, links, width)
        .ok_or("expected consecutive trees with postorder child indices and one root per tree")?;
    Ok((forest, fields, links))
}

/// Fit a tree encoder and an autoregressive decoder from whole sequences.
/// Each input is a consecutive postorder tree with 1..=16 payload features
/// and one or two child slots. Child indices refer to the whole forest.
/// `roots[i]` is the inclusive last node of tree i. `labels[i]` contains
/// the corresponding rows of `channels` bytes. Returns the best model found,
/// or an empty vector if no exact length predictor was found at this width.
pub fn fit_tree(
    nodes: &[Node],
    roots: &[usize],
    labels: &[Vec<Vec<u8>>],
    width: usize,
    channels: usize,
) -> Result<Vec<TreeModel>, String> {
    check_labels(labels, roots.len(), width, channels, false)?;
    let (mut forest, fields, links) = check_trees(nodes, roots, width)?;
    let mut search = search::Search::new(labels, width, channels);
    encoder::trees(fields, links, width, |net| {
        let contexts = forest.contexts(&net);
        search.consider(net, contexts)
    });
    Ok(search
        .best
        .into_iter()
        .map(|(network, decoder)| TreeModel { network, decoder })
        .collect())
}
