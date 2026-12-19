//! Quantized message passing for a scalar prediction at a designated vertex.
//!
//! Each hidden layer shares one set of learned weights across the vertices.
//! Edges are directed from sender to receiver. The affine readout can use the
//! initial root value and the root activation after each propagation step.
//! Training needs only graph-level labels, with no supervised node states.
//!
//! ```
//! use makoto_learn::{graph::{fit, Graph}, Bounds};
//! let bounds = Bounds { min: 0, max: 255 };
//! let chain = |x| Graph {
//!     nodes: vec![x, 0, 0], edges: vec![[0, 1], [1, 2]], root: 2,
//! };
//! let examples = [chain(0), chain(36), chain(255)];
//! let models = fit(&examples, &[0, 36, 255], bounds, 4).unwrap();
//! let learned = models.last().unwrap();
//! assert_eq!(learned.layers.len(), 2);
//! assert_eq!(learned.predict(&chain(78), bounds), Some(78));
//! ```

use crate::{regression, Bounds, Linear, Model, Sample};
use std::cmp::Ordering;

pub const MAX_HOPS: usize = 8;
pub(crate) const MAX_LEN: usize = 4096;
const BEAM: usize = 12;

/// A directed multigraph. Repeated edges and self-loops contribute once
/// per occurrence. Vertex identity is its index, independent of its value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Graph {
    pub nodes: Vec<u8>,
    pub edges: Vec<[usize; 2]>,
    pub root: usize,
}

/// One synchronous step. The next state at each vertex is
/// `clamp(own * state + incoming * sum_of_sender_states + bias, 0, 255)`.
/// The two weights range from -2 through 2, with a nonzero message
/// coefficient. The bias ranges from -255 through 255.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Layer {
    pub own: i32,
    pub incoming: i32,
    pub bias: i32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Network {
    pub layers: Vec<Layer>,
    /// Weights in order of distance, starting with the input at the root.
    pub readout: Linear,
    pub divisor: i64,
}

impl Graph {
    fn valid(&self) -> bool {
        let n = self.nodes.len();
        self.root < n
            && n <= MAX_LEN
            && self.edges.len() <= MAX_LEN
            && self.edges.iter().all(|&[u, v]| u < n && v < n)
    }
}

impl Layer {
    pub(crate) fn valid(self) -> bool {
        (-2..=2).contains(&self.own)
            && matches!(self.incoming, -2 | -1 | 1 | 2)
            && (-255..=255).contains(&self.bias)
    }

    // Even with all 4096 edges incident on one vertex, the intermediate
    // magnitude is bounded by 2 * (4096 + 1) * 255 + 255, fitting i32.
    pub(crate) fn activate(self, own: u8, incoming: i32) -> u8 {
        (self.own * i32::from(own) + self.incoming * incoming + self.bias).clamp(0, 255) as u8
    }
}

#[derive(Default)]
struct Scratch {
    state: Vec<u8>,
    sums: Vec<i32>,
}

impl Scratch {
    fn run(&mut self, graph: &Graph, layers: &[Layer], roots: &mut Vec<i64>) {
        self.state.clone_from(&graph.nodes);
        self.sums.resize(graph.nodes.len(), 0);
        roots.push(i64::from(self.state[graph.root]));
        for &layer in layers {
            self.sums.fill(0);
            // Aggregate from the previous state before updating any vertex.
            for &[u, v] in &graph.edges {
                self.sums[v] += i32::from(self.state[u]);
            }
            for (state, &incoming) in self.state.iter_mut().zip(&self.sums) {
                *state = layer.activate(*state, incoming);
            }
            roots.push(i64::from(self.state[graph.root]));
        }
    }
}

impl Network {
    /// The integer output layer, also usable with the scalar source emitter.
    pub fn readout_model(&self) -> Model {
        Model::Affine {
            linear: self.readout.clone(),
            divisor: self.divisor,
        }
    }

    /// Invalid graphs, malformed layers and unsafe readouts return `None`.
    pub fn predict(&self, graph: &Graph, output: Bounds) -> Option<i64> {
        if !graph.valid()
            || !(1..=MAX_HOPS).contains(&self.layers.len())
            || !self.layers.iter().all(|l| l.valid())
            || self.divisor <= 0
            || output.min > output.max
        {
            return None;
        }
        let mut roots = Vec::with_capacity(self.layers.len() + 1);
        Scratch::default().run(graph, &self.layers, &mut roots);
        let y = self.readout.value(&roots)? / self.divisor;
        Some(y.clamp(output.min, output.max))
    }
}

// Training evaluates the same observation thousands of times. Number the
// vertices once, in breadth-first order backwards from the queried root.
// Each successive layer needs a shorter prefix of that order. In particular
// a disconnected component incurs no per-candidate work.
struct Neighborhood {
    initial: Vec<u8>,
    offsets: Vec<usize>,
    senders: Vec<usize>,
    through: [usize; MAX_HOPS + 1],
}

impl Neighborhood {
    fn new(g: &Graph, max_hops: usize) -> Self {
        let mut incoming = vec![Vec::new(); g.nodes.len()];
        for &[u, v] in &g.edges {
            incoming[v].push(u);
        }
        let mut ids = vec![usize::MAX; g.nodes.len()];
        let mut order = vec![g.root];
        ids[g.root] = 0;
        let mut through = [0; MAX_HOPS + 1];
        let mut offsets = vec![0];
        let mut senders = Vec::new();
        // Include one extra ring for scoring a tentative next layer.
        for width in &mut through[..=max_hops] {
            *width = order.len();
            for i in offsets.len() - 1..*width {
                for &u in &incoming[order[i]] {
                    if ids[u] == usize::MAX {
                        ids[u] = order.len();
                        order.push(u);
                    }
                    senders.push(ids[u]);
                }
                offsets.push(senders.len());
            }
        }
        let initial = order.into_iter().map(|v| g.nodes[v]).collect();
        Self {
            initial,
            offsets,
            senders,
            through,
        }
    }

    fn sum(&self, row: usize, state: &[u8]) -> i32 {
        self.senders[self.offsets[row]..self.offsets[row + 1]]
            .iter()
            .map(|&u| i32::from(state[u]))
            .sum()
    }

    fn evaluate(
        &self,
        layers: &[Layer],
        state: &mut Vec<u8>,
        next: &mut Vec<u8>,
    ) -> (Vec<i64>, (u8, i32)) {
        state.clone_from(&self.initial);
        next.resize(state.len(), 0);
        let mut roots = Vec::with_capacity(layers.len() + 1);
        roots.push(i64::from(state[0]));
        for (k, &layer) in layers.iter().enumerate() {
            // The last step still needs to supply the root's direct
            // senders, for the next layer's input projection.
            let width = self.through[layers.len() - k];
            for i in 0..width {
                next[i] = layer.activate(state[i], self.sum(i, state));
            }
            std::mem::swap(state, next);
            roots.push(i64::from(state[0]));
        }
        (roots, (state[0], self.sum(0, state)))
    }
}

struct Data<'a> {
    graphs: Vec<Neighborhood>,
    labels: &'a [i64],
    output: Bounds,
}

// A candidate next layer needs only the final root state and its incoming
// sum. Reuse those values over all the shared weights and thresholds being
// compared. Only surviving prefixes require updates over an entire graph.
struct Prefix {
    rows: Vec<Sample>,
    // Keep the inputs to the inner search contiguous, independent of the
    // number of columns accumulated in each sample by previous layers.
    roots: Vec<(u8, i32)>,
}

impl Data<'_> {
    fn prefix(&self, layers: &[Layer]) -> Prefix {
        let (mut state, mut next) = (Vec::new(), Vec::new());
        let mut roots = Vec::with_capacity(self.graphs.len());
        let rows = self
            .graphs
            .iter()
            .zip(self.labels)
            .map(|(g, &y)| {
                let (x, root) = g.evaluate(layers, &mut state, &mut next);
                roots.push(root);
                Sample { x, y }
            })
            .collect();
        Prefix { rows, roots }
    }
}

impl Prefix {
    fn project(&self, layer: Layer, column: &mut Vec<f64>) {
        column.clear();
        column.extend(
            self.roots
                .iter()
                .map(|&(own, incoming)| f64::from(layer.activate(own, incoming))),
        );
    }
}

struct Path {
    layers: Vec<Layer>,
    loss: f64,
}

impl Path {
    fn order(&self, other: &Self) -> Ordering {
        // Prefer inexpensive arithmetic among indistinguishable fits.
        let cost = |p: &Self| {
            p.layers
                .iter()
                .map(|l| {
                    i32::from(l.own != 0)
                        + i32::from(l.own.abs() > 1)
                        + i32::from(l.incoming != 1)
                        + i32::from(l.bias != 0)
                })
                .sum::<i32>()
        };
        self.loss
            .total_cmp(&other.loss)
            .then_with(|| cost(self).cmp(&cost(other)))
            .then_with(|| self.layers.cmp(&other.layers))
    }
}

fn biases() -> impl Iterator<Item = i32> {
    (-8i32..=8).map(|j| (32 * j).clamp(-255, 255))
}

fn seeds(previous: Vec<Path>, depth: usize) -> Vec<Vec<Layer>> {
    let mut paths: Vec<_> = previous.into_iter().map(|p| p.layers).collect();
    // A distant signal can have zero correlation with the label at any
    // shallower hop. Keep inexpensive propagation paths independent of
    // measured loss, even when earlier root activations were all constant.
    let n = depth - 1;
    // Include both constant and alternating propagation, plus every
    // possible single switch between an incoming-only and a residual
    // layer. This covers every binary prefix through depth four. Beyond
    // that the extra paths grow linearly instead of doubling at each hop.
    let pass = |own| Layer {
        own,
        incoming: 1,
        bias: 0,
    };
    for first in [0, 1] {
        for split in 0..n {
            paths.push(
                (0..n)
                    .map(|i| pass(if i < split { first } else { 1 - first }))
                    .collect(),
            );
        }
        paths.push(
            (0..n)
                .map(|i| pass(if i % 2 == 0 { first } else { 1 - first }))
                .collect(),
        );
    }
    // Also keep all signed unit directions from the first layer. This lets
    // the second hop discover a threshold that affects only non-root nodes.
    if n == 1 {
        for own in -1..=1 {
            for incoming in [-1, 1] {
                for bias in biases() {
                    paths.push(vec![Layer {
                        own,
                        incoming,
                        bias,
                    }]);
                }
            }
        }
    }
    paths.sort_unstable();
    paths.dedup();
    paths
}

fn extend(data: &Data<'_>, previous: Vec<Path>, depth: usize) -> Vec<Path> {
    let mut next: Vec<Path> = Vec::new();
    let mut column = Vec::with_capacity(data.graphs.len());
    for prefix in seeds(previous, depth) {
        let inputs = data.prefix(&prefix);
        let Some(score) = regression::incremental_loss(&inputs.rows, data.output) else {
            continue;
        };
        for own in -2..=2 {
            for incoming in [-2, -1, 1, 2] {
                for bias in biases() {
                    let layer = Layer {
                        own,
                        incoming,
                        bias,
                    };
                    inputs.project(layer, &mut column);
                    let Some(loss) = score(&column) else {
                        continue;
                    };
                    if next.len() == BEAM && next[BEAM - 1].loss < loss {
                        continue;
                    }
                    let mut layers = prefix.clone();
                    layers.push(layer);
                    let path = Path { layers, loss };
                    let i = next.partition_point(|p| p.order(&path).is_lt());
                    if i < BEAM {
                        next.insert(i, path);
                        next.truncate(BEAM);
                    }
                }
            }
        }
    }
    next
}

// Refine every hidden bias down to single-value resolution. Changing an
// earlier bias reruns all its descendants and refits the output projection.
fn refine(data: &Data<'_>, path: &mut Path) {
    if path.loss == 0. {
        return;
    }
    let mut column = Vec::with_capacity(data.graphs.len());
    let last = path.layers.len() - 1;
    for i in 0..=last {
        // Varying the last bias leaves the prefix and its QR basis intact.
        let cached = (i == last).then(|| data.prefix(&path.layers[..last]));
        let score = cached
            .as_ref()
            .and_then(|p| regression::incremental_loss(&p.rows, data.output));
        for step in [16, 8, 4, 2, 1] {
            let initial = path.layers[i].bias;
            for bias in [initial - step, initial + step] {
                if !(-255..=255).contains(&bias) {
                    continue;
                }
                let current = path.layers[i].bias;
                path.layers[i].bias = bias;
                let loss = if let Some(inputs) = &cached {
                    inputs.project(path.layers[last], &mut column);
                    score.as_ref().and_then(|s| s(&column))
                } else {
                    let inputs = data.prefix(&path.layers[..last]);
                    inputs.project(path.layers[last], &mut column);
                    let result = regression::incremental_loss(&inputs.rows, data.output)
                        .and_then(|s| s(&column));
                    result
                };
                match loss {
                    Some(better) if better < path.loss => {
                        path.loss = better;
                        if better == 0. {
                            return;
                        }
                    }
                    _ => path.layers[i].bias = current,
                }
            }
        }
    }
}

fn readout(data: &Data<'_>, layers: &[Layer]) -> Option<((u64, u64), Network)> {
    let inputs = data.prefix(layers);
    let model = regression::affine(&inputs.rows, data.output)?;
    let mut loss = (0u64, 0u64);
    for row in &inputs.rows {
        let error = row.y.abs_diff(model.predict(&row.x, data.output)?);
        loss.0 = loss.0.max(error);
        loss.1 += error;
    }
    let Model::Affine { linear, divisor } = model else {
        return None;
    };
    if *linear.weights.last()? == 0 {
        return None;
    }
    Some((
        loss,
        Network {
            layers: layers.to_owned(),
            readout: linear,
            divisor,
        },
    ))
}

/// Fit one candidate per informative hop count up to `max_hops` (1–8).
/// Search shared integer layer weights by beam search, refine the hidden
/// biases and quantize the affine readout. Rank by the maximum and then
/// total absolute error over every supplied observation. Stop at an exact
/// fit. Layers unused by the quantized readout do not add a candidate.
///
/// Each graph supports up to 4096 vertices and 4096 directed edges.
pub fn fit(
    graphs: &[Graph],
    labels: &[i64],
    output: Bounds,
    max_hops: usize,
) -> Result<Vec<Network>, String> {
    if !(1..=MAX_HOPS).contains(&max_hops) {
        return Err(format!("graph fitting needs 1..={MAX_HOPS} hops"));
    }
    if !(1..=4096).contains(&graphs.len())
        || graphs.len() != labels.len()
        || output.min < i64::from(i32::MIN)
        || output.max > i64::from(u32::MAX)
        || labels
            .iter()
            .any(|y| !(output.min..=output.max).contains(y))
        || graphs.iter().any(|g| !g.valid())
    {
        return Err("expected 1..=4096 valid rooted graphs with one bounded label each".into());
    }
    let data = Data {
        graphs: graphs
            .iter()
            .map(|g| Neighborhood::new(g, max_hops))
            .collect(),
        labels,
        output,
    };
    let mut beam = vec![];
    let mut models = vec![];
    for depth in 1..=max_hops {
        beam = extend(&data, beam, depth);
        for path in &mut beam {
            refine(&data, path);
        }
        beam.sort_by(Path::order);
        beam.dedup_by(|a, b| a.layers == b.layers);
        let mut best = None;
        for path in &beam {
            if let Some((loss, model)) = readout(&data, &path.layers) {
                if loss.0 == 0 {
                    models.push(model);
                    return Ok(models);
                }
                if best.as_ref().is_none_or(|(previous, _)| loss < *previous) {
                    best = Some((loss, model));
                }
            }
        }
        if let Some((_, model)) = best {
            models.push(model);
        }
    }
    Ok(models)
}

#[cfg(test)]
mod tests;
