//! Learn the number of rows to emit from each vertex or postorder tree node.
//! Supervision consists of one variable-length sequence per input. No selection
//! masks, alignments or separate length annotations are needed.
//!
//! A threshold on one input feature assigns 0..=4 copies of a row to each
//! position. All nodes participate in propagation, including silent ones.
//! The readout loss counts each emitted byte and only those bytes. Every
//! candidate must reproduce each observed length exactly. Predictions on new
//! inputs are estimates, and a split inside an unsampled gap is ambiguous.
//!
//! ```
//! use makoto_learn::{hidden_graph::Graph, length::fit_graph};
//! let pair = |x, y| Graph {
//!     nodes: vec![vec![x], vec![y]], edges: vec![[0, 1]],
//!     edge_features: vec![], root: 0,
//! };
//! let graphs = [pair(1, 4), pair(3, 5), pair(8, 6)];
//! let labels = [vec![], vec![vec![3]], vec![vec![0], vec![8]]];
//! let net = fit_graph(&graphs, &labels, 1, 0, 1, 1, 1).unwrap().remove(0);
//! assert_eq!(net.gate.threshold, 5);
//! assert_eq!(net.predict_flat(&pair(2, 12)).unwrap(), [2]);
//! ```
use crate::{
    feature_graph::MAX_CHANNELS,
    fold::Node,
    hidden_fold,
    hidden_graph::{self, Graph, Vector, MAX_OUTPUTS},
};

/// One position can be omitted, emitted once, or repeated up to this limit.
pub const MAX_COPIES: u8 = 4;

/// A count decision on a node's raw input. Features exclude child links and edges.
/// Constant rules have identical counts on both sides.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Gate {
    pub feature: usize,
    pub threshold: i64,
    /// Copies when the feature is less than the threshold.
    pub below: u8,
    /// Copies when the feature is greater than or equal to the threshold.
    pub above: u8,
}

impl Gate {
    pub fn count(&self, value: i64) -> usize {
        usize::from(if value < self.threshold {
            self.below
        } else {
            self.above
        })
    }

    fn valid(&self, features: usize) -> bool {
        self.feature < features && self.below.max(self.above) <= MAX_COPIES
    }

    // Compute only the readouts needed for output, once per selected node.
    fn emit<'a, I: Iterator<Item = u8>>(
        &self,
        rows: impl ExactSizeIterator<Item = (i64, &'a Vector)>,
        readout: &[Vec<i32>],
        bias: &[i32],
        project: impl Fn(&'a Vector) -> I,
    ) -> Vec<u8> {
        // Byte states can be copied directly for a prefix readout. A
        // rectangular projection with extra output rows still needs the
        // normal path to produce the trailing zeros.
        let channels = readout.len();
        let direct = channels <= readout[0].len()
            && hidden_graph::identity(readout)
            && bias.iter().all(|&b| b == 0);
        let mut out =
            Vec::with_capacity(rows.len() * channels * usize::from(self.above.max(self.below)));
        for (value, state) in rows {
            let copies = self.count(value);
            if copies != 0 {
                let start = out.len();
                if direct {
                    out.extend(state[..channels].iter().map(|&v| v as u8));
                } else {
                    out.extend(project(state));
                }
                for _ in 1..copies {
                    out.extend_from_within(start..start + channels);
                }
            }
        }
        out
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GraphModel {
    pub gate: Gate,
    pub network: hidden_graph::MultiNetwork,
}

impl GraphModel {
    /// Contiguous bytes in vertex order, then copy order, then channel order.
    pub fn predict_flat(&self, graph: &Graph) -> Option<Vec<u8>> {
        let net = &self.network;
        let gate = self.gate;
        if !net.valid()
            || !gate.valid(net.node_weights[0].len())
            || !graph.valid(net.node_weights[0].len(), net.edge_weights[0].len())
        {
            return None;
        }
        let values = graph.nodes.iter().map(|n| i64::from(n[gate.feature]));
        if !values.clone().any(|x| gate.count(x) != 0) {
            return Some(vec![]);
        }
        let states = net.vertex_states(graph);
        Some(
            gate.emit(values.zip(&states), &net.readout, &net.bias, |state| {
                net.row(state)
            }),
        )
    }

    /// One row per emission in vertex order.
    pub fn predict(&self, graph: &Graph) -> Option<Vec<Vec<u8>>> {
        Some(
            self.predict_flat(graph)?
                .chunks_exact(self.network.readout.len())
                .map(<[u8]>::to_vec)
                .collect(),
        )
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TreeModel {
    pub gate: Gate,
    pub network: hidden_fold::MultiNetwork,
}

impl TreeModel {
    /// Contiguous bytes in postorder, then copy order, then channel order.
    pub fn predict_flat(&self, nodes: &[Node]) -> Option<Vec<u8>> {
        let gate = self.gate;
        if !self.network.valid() || !gate.valid(self.network.payload[0].len()) {
            return None;
        }
        if !hidden_fold::schema(
            nodes,
            self.network.payload[0].len(),
            self.network.children.len(),
        ) {
            return None;
        }
        let values = nodes.iter().map(|n| n.payload[gate.feature]);
        if !values.clone().any(|x| gate.count(x) != 0) {
            return Some(vec![]);
        }
        let mut states = Vec::with_capacity(nodes.len());
        self.network.states(nodes, &mut states);
        Some(gate.emit(
            values.zip(&states),
            &self.network.readout,
            &self.network.output_bias,
            |state| self.network.row(state),
        ))
    }

    /// One row per emission, concatenating trees in the supplied order.
    pub fn predict(&self, nodes: &[Node]) -> Option<Vec<Vec<u8>>> {
        Some(
            self.predict_flat(nodes)?
                .chunks_exact(self.network.readout.len())
                .map(<[u8]>::to_vec)
                .collect(),
        )
    }
}

// For a and b copies on the two sides, an input with n positions and y rows
// needs k = (y - b*n)/(a - b) positions below the split. Intersect the allowed
// intervals across all examples. Tied feature values cannot be split apart.
fn candidates(
    counts: &[usize],
    labels: &[Vec<Vec<u8>>],
    features: usize,
    channels: usize,
    value: impl Fn(usize, usize, usize) -> i64,
) -> Result<Vec<Gate>, String> {
    if !(1..=MAX_OUTPUTS).contains(&channels)
        || labels.len() != counts.len()
        || labels.iter().zip(counts).any(|(ys, &n)| {
            ys.len() > usize::from(MAX_COPIES) * n || ys.iter().any(|y| y.len() != channels)
        })
    {
        return Err("expected one row sequence per input, 1..=8 output channels and at most four rows per node".into());
    }
    let mut gates = vec![];
    let mut splits = vec![];
    for below in 0..=MAX_COPIES {
        for above in 0..=MAX_COPIES {
            if below == above {
                if counts
                    .iter()
                    .zip(labels)
                    .all(|(&n, ys)| ys.len() == n * usize::from(below))
                {
                    gates.push(Gate {
                        feature: 0,
                        threshold: 0,
                        below,
                        above,
                    });
                }
                continue;
            }
            let k = counts
                .iter()
                .zip(labels)
                .map(|(&n, ys)| {
                    let diff = ys.len() as i64 - i64::from(above) * n as i64;
                    let slope = i64::from(below) - i64::from(above);
                    let k = diff / slope;
                    (diff % slope == 0 && (0..=n as i64).contains(&k)).then_some(k as usize)
                })
                .collect::<Option<Vec<_>>>();
            if let Some(k) = k {
                // A split with an unobserved side adds no evidence to a constant.
                if k != counts && k.iter().any(|&n| n != 0) {
                    splits.push((below, above, k));
                }
            }
        }
    }
    let mut sorted = vec![];
    for feature in 0..features {
        let mut ranges = vec![(i64::MIN, i64::MAX); splits.len()];
        for (i, &n) in counts.iter().enumerate() {
            if ranges.iter().all(|(lo, hi)| lo > hi) {
                break;
            }
            sorted.clear();
            sorted.extend((0..n).map(|j| value(i, j, feature)));
            sorted.sort_unstable();
            for ((lo, hi), (_, _, k)) in ranges.iter_mut().zip(&splits) {
                if k[i] > 0 {
                    *lo = (*lo).max(sorted[k[i] - 1] + 1);
                }
                if k[i] < n {
                    *hi = (*hi).min(sorted[k[i]]);
                }
            }
        }
        for ((threshold, upper), &(below, above, _)) in ranges.into_iter().zip(&splits) {
            if threshold <= upper {
                gates.push(Gate {
                    feature,
                    threshold,
                    below,
                    above,
                });
            }
        }
    }
    if gates.is_empty() {
        return Err(
            "no single feature threshold with 0..=4 copies fits every output length".into(),
        );
    }
    gates.sort_by_key(|g| (g.below != g.above, g.above.max(g.below), g.feature, g.below));
    // Limit simultaneous ambiguities on large inputs. Every returned rule
    // still satisfies the length constraint on the entire training set.
    gates.truncate((1_048_576 / counts.iter().sum::<usize>()).clamp(4, 32));
    Ok(gates)
}

fn loss(expected: &[u8], actual: &[u8]) -> (u8, u64) {
    debug_assert_eq!(expected.len(), actual.len());
    let mut loss = (0, 0);
    for (&x, &y) in expected.iter().zip(actual) {
        let d = x.abs_diff(y);
        loss.0 = loss.0.max(d);
        loss.1 += u64::from(d).pow(2);
    }
    loss
}

/// Fit a graph network and emission gate jointly. `labels[g]` contains
/// the observed output rows of graph g. The `channels` argument specifies
/// their width even when all outputs are empty (a constant zero gate).
/// Returns one model per tried depth for the best alignment. We try up to
/// 32 alignments in order of simplicity, stopping at an exact match.
pub fn fit_graph(
    graphs: &[Graph],
    labels: &[Vec<Vec<u8>>],
    node_width: usize,
    edge_width: usize,
    max_hops: usize,
    width: usize,
    channels: usize,
) -> Result<Vec<GraphModel>, String> {
    if !(1..=MAX_CHANNELS).contains(&node_width)
        || edge_width > MAX_CHANNELS
        || !(1..=4096).contains(&graphs.len())
        || graphs.iter().any(|g| !g.valid(node_width, edge_width))
        || graphs
            .iter()
            .map(|g| g.nodes.len() + g.edges.len())
            .sum::<usize>()
            > 262144
    {
        return Err(
            "expected 1..=4096 valid graphs with at most 262144 total vertices and edges".into(),
        );
    }
    let counts = graphs.iter().map(|g| g.nodes.len()).collect::<Vec<_>>();
    let gates = candidates(&counts, labels, node_width, channels, |i, j, f| {
        i64::from(graphs[i].nodes[j][f])
    })?;
    let expected = labels
        .iter()
        .map(|ys| ys.iter().flatten().copied().collect::<Vec<_>>())
        .collect::<Vec<_>>();
    let mut best = (u8::MAX, u64::MAX);
    let mut fitted = vec![];
    for gate in gates {
        let nets = hidden_graph::fit_gated(
            graphs,
            labels,
            (node_width, edge_width),
            max_hops,
            width,
            gate,
            channels,
        )?;
        let models = nets
            .into_iter()
            .map(|network| GraphModel { gate, network })
            .collect::<Vec<_>>();
        let mut score = (u8::MAX, u64::MAX);
        for model in &models {
            let mut errors = (0, 0);
            for (g, y) in graphs.iter().zip(&expected) {
                let bytes = model.predict_flat(g).ok_or("invalid graph output model")?;
                let (max, sum) = loss(y, &bytes);
                errors.0 = errors.0.max(max);
                errors.1 += sum;
            }
            score = score.min(errors);
        }
        if score < best {
            fitted = models;
            best = score;
        }
        if best.0 == 0 {
            break;
        }
    }
    Ok(fitted)
}

/// Fit a gate and shared tree fold on consecutive postorder trees.
/// `roots[i]` is the inclusive last index of tree i in `nodes`. Each
/// tree has one output sequence in `labels`. `channels` gives its byte
/// width even when all observations are empty (a constant zero gate).
pub fn fit_tree(
    nodes: &[Node],
    roots: &[usize],
    labels: &[Vec<Vec<u8>>],
    width: usize,
    channels: usize,
) -> Result<TreeModel, String> {
    let first = nodes.first().ok_or("empty forest")?;
    let fields = first.payload.len();
    if nodes.len() > 65536
        || !(1..=16).contains(&fields)
        || roots.last() != Some(&(nodes.len() - 1))
        || !roots.windows(2).all(|p| p[0] < p[1])
        || nodes.iter().any(|n| {
            n.payload.len() != fields
                || n.payload
                    .iter()
                    .any(|&x| !(i64::from(i32::MIN)..=i64::from(u32::MAX)).contains(&x))
        })
    {
        return Err("expected a postorder forest of 1..=65536 nodes with one final root index per tree and 1..=16 fields".into());
    }
    let mut start = 0;
    let mut counts = Vec::with_capacity(roots.len());
    for &root in roots {
        if nodes[start..=root]
            .iter()
            .any(|node| node.children.iter().flatten().any(|&child| child < start))
        {
            return Err("tree links cannot cross input boundaries".into());
        }
        counts.push(root + 1 - start);
        start = root + 1;
    }
    let gates = candidates(&counts, labels, fields, channels, |i, j, f| {
        nodes[roots[i] + 1 - counts[i] + j].payload[f]
    })?;
    let expected = labels
        .iter()
        .flatten()
        .flatten()
        .copied()
        .collect::<Vec<_>>();
    let columns = (0..channels)
        .map(|c| labels.iter().flatten().map(|y| y[c]).collect::<Vec<_>>())
        .collect::<Vec<_>>();
    let columns = columns.iter().map(Vec::as_slice).collect::<Vec<_>>();
    let mut best = (u8::MAX, u64::MAX);
    let mut fitted = None;
    for gate in gates {
        let emitted = nodes
            .iter()
            .enumerate()
            .flat_map(|(i, n)| std::iter::repeat_n(i, gate.count(n.payload[gate.feature])))
            .collect::<Vec<_>>();
        let network = hidden_fold::train(nodes, &columns, width, Some(&emitted))?;
        let model = TreeModel { gate, network };
        let bytes = model
            .predict_flat(nodes)
            .ok_or("invalid tree output model")?;
        let score = loss(&expected, &bytes);
        if score < best {
            best = score;
            fitted = Some(model);
        }
        if best.0 == 0 {
            break;
        }
    }
    fitted.ok_or_else(|| "could not align tree output rows".into())
}

#[cfg(test)]
mod tests;
