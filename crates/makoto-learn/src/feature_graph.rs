//! Quantized message passing over records of node and edge features.
//!
//! Every vertex starts with a projected byte. Before propagation each edge
//! adds a signed offset to its sender's byte and clips that message to a
//! byte. The same learned projections apply at every position. A fresh set
//! of shared weights mixes the incoming sum with the old state each round.
//! Training needs only the desired final byte at the root.
//!
//! ```
//! use makoto_learn::{feature_graph::{Graph, Network}, graph::Layer};
//! let graph = Graph {
//!     nodes: vec![vec![4, 1], vec![2, 0]],
//!     edges: vec![[0, 1]], edge_features: vec![vec![3, 8]], root: 1,
//! };
//! let model = Network {
//!     node_weights: vec![1, 2],
//!     edge_weights: vec![2, -1],
//!     layers: vec![Layer { own: 1, incoming: 1, bias: 0 }],
//! };
//! // The sender starts at 6. The edge contributes −2 and the root adds 2.
//! assert_eq!(model.predict(&graph), Some(6));
//! ```
use crate::graph::{Layer, MAX_HOPS, MAX_LEN};
use std::borrow::Cow;

pub const MAX_CHANNELS: usize = 8;

/// Feature rows follow vertex and edge order. Each edge stores its sender
/// and receiver, with indices starting at zero. Parallel edges have separate
/// features. If there are no edge channels, `edge_features` may be empty.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Graph {
    pub nodes: Vec<Vec<u8>>,
    pub edges: Vec<[usize; 2]>,
    pub edge_features: Vec<Vec<u8>>,
    pub root: usize,
}

/// Each projection coefficient is an integer between −2 and 2.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Network {
    pub node_weights: Vec<i32>,
    pub edge_weights: Vec<i32>,
    pub layers: Vec<Layer>,
}

fn widths(nodes: usize, edges: usize) -> bool {
    (1..=MAX_CHANNELS).contains(&nodes) && edges <= MAX_CHANNELS
}

impl Graph {
    pub(crate) fn valid(&self, node_width: usize, edge_width: usize) -> bool {
        let n = self.nodes.len();
        self.root < n
            && n <= MAX_LEN
            && self.edges.len() <= MAX_LEN
            && self.nodes.iter().all(|x| x.len() == node_width)
            && self.edges.iter().all(|&[u, v]| u < n && v < n)
            && ((edge_width == 0 && self.edge_features.is_empty())
                || (self.edge_features.len() == self.edges.len()
                    && self.edge_features.iter().all(|x| x.len() == edge_width)))
    }

    // A vertex can affect the answer only if it has a directed walk of
    // at most `hops` edges to the root. Compact large sparse examples once,
    // before comparing thousands of projections. Preserve edge order and
    // multiplicity and keep feature rows aligned with the surviving edges.
    fn neighborhood(&self, hops: usize) -> Cow<'_, Self> {
        if self.nodes.len() <= 16 {
            return Cow::Borrowed(self);
        }
        self.compact(hops)
    }

    pub(crate) fn compact(&self, hops: usize) -> Cow<'_, Self> {
        let mut distance = vec![usize::MAX; self.nodes.len()];
        distance[self.root] = 0;
        for d in 0..hops {
            let mut changed = false;
            for &[u, v] in &self.edges {
                if distance[v] == d && distance[u] == usize::MAX {
                    distance[u] = d + 1;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        if !distance.contains(&usize::MAX) {
            return Cow::Borrowed(self);
        }
        let mut nodes = Vec::new();
        let mut ids = vec![0; self.nodes.len()];
        for (i, &d) in distance.iter().enumerate() {
            if d <= hops {
                ids[i] = nodes.len();
                nodes.push(self.nodes[i].clone());
            }
        }
        let mut edges = vec![];
        let mut edge_features = vec![];
        for (i, &[u, v]) in self.edges.iter().enumerate() {
            if distance[v] < hops {
                edges.push([ids[u], ids[v]]);
                if !self.edge_features.is_empty() {
                    edge_features.push(self.edge_features[i].clone());
                }
            }
        }
        Cow::Owned(Self {
            nodes,
            edges,
            edge_features,
            root: ids[self.root],
        })
    }
}

impl Network {
    /// Return the final activation at the root, or `None` on malformed
    /// graphs, dimensions, depths or weights.
    pub fn predict(&self, graph: &Graph) -> Option<u8> {
        let n = self.node_weights.len();
        let e = self.edge_weights.len();
        if !widths(n, e)
            || !(1..=MAX_HOPS).contains(&self.layers.len())
            || !self.layers.iter().all(|layer| layer.valid())
            || !self
                .node_weights
                .iter()
                .chain(&self.edge_weights)
                .all(|w| (-2..=2).contains(w))
            || !graph.valid(n, e)
        {
            return None;
        }
        let (own, total) = Scratch::default().root_input(graph, self);
        Some(self.layers.last()?.activate(own, total))
    }
}

// The absolute dot product is at most 8 × 255 × 2. Even a vertex with
// 4096 incoming edges receives a sum of at most 4096 × 255.
fn project(weights: &[i32], row: &[u8]) -> i32 {
    weights
        .iter()
        .zip(row)
        .map(|(&w, &x)| w * i32::from(x))
        .sum()
}

#[derive(Default)]
struct Scratch {
    states: Vec<u8>,
    offsets: Vec<i32>,
    sums: Vec<i32>,
}

impl Scratch {
    fn root_input(&mut self, graph: &Graph, model: &Network) -> (u8, i32) {
        self.states.clear();
        self.states.extend(
            graph
                .nodes
                .iter()
                .map(|x| project(&model.node_weights, x).clamp(0, 255) as u8),
        );
        self.offsets.clear();
        if model.edge_weights.is_empty() {
            self.offsets.resize(graph.edges.len(), 0);
        } else {
            self.offsets.extend(
                graph
                    .edge_features
                    .iter()
                    .map(|x| project(&model.edge_weights, x)),
            );
        }

        self.sums.resize(graph.nodes.len(), 0);
        for &layer in &model.layers[..model.layers.len() - 1] {
            self.sums.fill(0);
            // Finish the entire scatter before updating any vertex.
            for (&[u, v], &offset) in graph.edges.iter().zip(&self.offsets) {
                self.sums[v] += (i32::from(self.states[u]) + offset).clamp(0, 255);
            }
            for (state, &sum) in self.states.iter_mut().zip(&self.sums) {
                *state = layer.activate(*state, sum);
            }
        }

        // Only the designated root needs a final update. Cache its inputs
        // in the fitter for all last-layer weights and bias candidates.
        let mut total = 0;
        for (&[u, v], &offset) in graph.edges.iter().zip(&self.offsets) {
            if v == graph.root {
                total += (i32::from(self.states[u]) + offset).clamp(0, 255);
            }
        }
        (self.states[graph.root], total)
    }
}

const PASS: Layer = Layer {
    own: 0,
    incoming: 1,
    bias: 0,
};
const WEIGHTS: [i32; 5] = [0, 1, -1, 2, -2];

type Row = (u8, i32, u8);

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Loss {
    squared: u64,
    maximum: u8,
    cost: u32,
}

fn layer_cost(layer: Layer) -> u32 {
    layer.own.unsigned_abs() + (layer.incoming - 1).unsigned_abs() + layer.bias.unsigned_abs()
}

// Every unsaturated target fixes the required bias, while 0 and 255
// impose one-sided bounds. For an inexact fit also try the mean interior
// residual. Always compare actual byte predictions, including clipped rows.
fn fit_last(rows: &[Row]) -> (Layer, Loss) {
    let mut best = (
        PASS,
        Loss {
            squared: u64::MAX,
            maximum: u8::MAX,
            cost: u32::MAX,
        },
    );
    for own in WEIGHTS {
        for incoming in [1, -1, 2, -2] {
            let mut low = -255;
            let mut high = 255;
            let mut residual = 0;
            let mut count = 0;
            for &(state, sum, label) in rows {
                let d =
                    (i32::from(label) - own * i32::from(state) - incoming * sum).clamp(-255, 255);
                if label != 0 {
                    low = low.max(d);
                }
                if label != 255 {
                    high = high.min(d);
                }
                if label != 0 && label != 255 {
                    residual += d;
                    count += 1;
                }
            }
            let adjusted = if low <= high {
                0.clamp(low, high)
            } else if count > 0 {
                residual / count
            } else {
                (low + high) / 2
            };
            for bias in std::iter::once(0).chain((adjusted != 0).then_some(adjusted)) {
                let layer = Layer {
                    own,
                    incoming,
                    bias,
                };
                let mut loss = Loss {
                    squared: 0,
                    maximum: 0,
                    cost: layer_cost(layer),
                };
                for &(state, sum, label) in rows {
                    let error = layer.activate(state, sum).abs_diff(label);
                    loss.squared += u64::from(error).pow(2);
                    loss.maximum = loss.maximum.max(error);
                    if loss.squared > best.1.squared {
                        break;
                    }
                }
                if loss < best.1 {
                    best = (layer, loss);
                    if loss.squared == 0 && loss.cost == 0 {
                        return best;
                    }
                }
            }
        }
    }
    best
}

#[derive(Default)]
struct Search<'a> {
    graphs: Vec<(&'a Graph, u8)>,
    scratch: Scratch,
    rows: Vec<Row>,
}

impl Search<'_> {
    fn evaluate(&mut self, model: &mut Network) -> Loss {
        self.rows.clear();
        for &(graph, label) in &self.graphs {
            let (own, incoming) = self.scratch.root_input(graph, model);
            self.rows.push((own, incoming, label));
        }
        let (last, mut loss) = fit_last(&self.rows);
        let (head, hidden) = model.layers.split_last_mut().expect("validated depth");
        *head = last;
        loss.cost += hidden.iter().copied().map(layer_cost).sum::<u32>();
        loss.cost += model
            .node_weights
            .iter()
            .chain(&model.edge_weights)
            .map(|w| w.unsigned_abs())
            .sum::<u32>();
        loss
    }

    fn consider(&mut self, proposal: &mut Network, best: &mut Network, score: &mut Loss) {
        let loss = self.evaluate(proposal);
        if loss < *score {
            best.clone_from(proposal);
            *score = loss;
        }
    }

    // Tune both projections, then the direction, strength and threshold
    // of each hidden update. Every proposal refits the final layer.
    fn refine(&mut self, model: &mut Network, score: &mut Loss) {
        let n = model.node_weights.len();
        let mut proposal = model.clone();
        for _ in 0..3 {
            let before = *score;
            for j in 0..n + model.edge_weights.len() {
                proposal.clone_from(model);
                for w in WEIGHTS {
                    if j < n {
                        proposal.node_weights[j] = w;
                    } else {
                        proposal.edge_weights[j - n] = w;
                    }
                    self.consider(&mut proposal, model, score);
                }
            }
            for k in 0..model.layers.len() - 1 {
                proposal.clone_from(model);
                for own in WEIGHTS {
                    for incoming in [1, -1, 2, -2] {
                        proposal.layers[k].own = own;
                        proposal.layers[k].incoming = incoming;
                        self.consider(&mut proposal, model, score);
                    }
                }
                for delta in [128, 64, 32, 16, 8, 4, 2, 1] {
                    proposal.clone_from(model);
                    let b = model.layers[k].bias;
                    for bias in [b - delta, b + delta] {
                        proposal.layers[k].bias = bias.clamp(-255, 255);
                        self.consider(&mut proposal, model, score);
                    }
                }
            }
            if *score == before || score.squared == 0 {
                break;
            }
        }
    }

    fn depth(&mut self, n: usize, e: usize, depth: usize, previous: Option<&Network>) -> Network {
        let mut best = Network {
            node_weights: vec![1; n],
            edge_weights: vec![1; e],
            layers: vec![PASS; depth],
        };
        let mut score = self.evaluate(&mut best);
        if let Some(prefix) = previous {
            let mut proposal = prefix.clone();
            proposal.layers.push(PASS);
            self.consider(&mut proposal, &mut best, &mut score);
        }
        // A deeper signal can be invisible at every earlier root. Try
        // independent propagation and residual paths at each depth.
        for own in 0..=i32::from(depth > 1) {
            let mut proposal = Network {
                node_weights: vec![0; n],
                edge_weights: vec![0; e],
                layers: vec![Layer { own, ..PASS }; depth],
            };
            if n + e <= 4 {
                // At most 625 projection pairs, including every signed
                // combination for two node and two edge channels.
                for mut code in 0..5usize.pow((n + e) as u32) {
                    for w in proposal
                        .node_weights
                        .iter_mut()
                        .chain(&mut proposal.edge_weights)
                    {
                        *w = WEIGHTS[code % 5];
                        code /= 5;
                    }
                    self.consider(&mut proposal, &mut best, &mut score);
                    if score.squared == 0 {
                        return best;
                    }
                }
            } else {
                for j in 0..=n + e {
                    for (i, w) in proposal
                        .node_weights
                        .iter_mut()
                        .chain(&mut proposal.edge_weights)
                        .enumerate()
                    {
                        *w = i32::from(i == j || j == n + e);
                    }
                    self.consider(&mut proposal, &mut best, &mut score);
                }
            }
        }
        if score.squared > 0 {
            self.refine(&mut best, &mut score);
        }
        best
    }
}

// Equally spaced indices including both endpoints when available.
fn indices(len: usize, count: usize) -> impl Iterator<Item = usize> {
    (0..count).map(move |i| i * (len - 1) / (count - 1).max(1))
}

/// Learn a network for each depth up to `max_hops`, stopping when all
/// labels match. Each row names one rooted graph with 1–8 node channels
/// and 0–8 edge channels. A graph supports 4096 nodes and 4096 edges.
///
/// The search is deterministic and bounded. For large collections it
/// estimates projections and hidden layers on up to 128 observations
/// sampled by label, then refits the last layer on every row. The search
/// can miss a feasible model. Check the returned networks' predictions
/// against the required error budget.
pub fn fit(
    graphs: &[Graph],
    labels: &[i64],
    node_width: usize,
    edge_width: usize,
    max_hops: usize,
) -> Result<Vec<Network>, String> {
    if !widths(node_width, edge_width) {
        return Err("expected 1..=8 node channels and 0..=8 edge channels".into());
    }
    if !(1..=MAX_HOPS).contains(&max_hops) {
        return Err(format!("graph fitting needs 1..={MAX_HOPS} hops"));
    }
    if !(1..=4096).contains(&graphs.len())
        || labels.len() != graphs.len()
        || labels.iter().any(|&y| !(0..=255).contains(&y))
        || graphs.iter().any(|g| !g.valid(node_width, edge_width))
    {
        return Err(
            "expected 1..=4096 valid rooted feature graphs with one byte label each".into(),
        );
    }
    let mut all: Vec<_> = graphs
        .iter()
        .zip(labels)
        .map(|(g, &y)| (g, y as u8))
        .collect();
    // Sample the range of target values, including the two extremes.
    // A fixed input stride can miss entire classes on alternating rows.
    all.sort_by_key(|&(_, y)| y);
    let count = all.len().min(128);
    let examples = indices(all.len(), count)
        .map(|i| {
            let (g, y) = all[i];
            (g.neighborhood(max_hops), y)
        })
        .collect::<Vec<_>>();
    let volume = examples
        .iter()
        .map(|(g, _)| g.nodes.len() + g.edges.len())
        .sum::<usize>();
    // Aim for 16384 vertices and edges in each trial. Keep at least
    // eight examples, if available, even for the largest dense graphs.
    let size = (count * 16384 / volume).max(8).min(count);
    let mut search = Search {
        graphs: indices(count, size)
            .map(|i| {
                let (g, y) = &examples[i];
                (g.as_ref(), *y)
            })
            .collect(),
        ..Search::default()
    };
    let mut full = Search {
        graphs: all,
        ..Search::default()
    };
    let mut models = Vec::new();
    for depth in 1..=max_hops {
        let mut model = search.depth(node_width, edge_width, depth, models.last());
        let loss = full.evaluate(&mut model);
        models.push(model);
        if loss.squared == 0 {
            break;
        }
    }
    Ok(models)
}

#[cfg(test)]
mod tests;
