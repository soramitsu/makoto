//! Quantized graph networks with a vector of hidden bytes at each vertex.
//!
//! Node features are projected once. Every edge adds a signed projection
//! of its attributes to its sender's previous state and clips each channel
//! to a byte. Receivers sum incoming messages before the layer mixes those
//! sums with the old state. The scalar output reads the final root vector.
//!
//! ```
//! use makoto_learn::hidden_graph::{Graph, fit};
//! let graph = |a, b| Graph {
//!     nodes: vec![vec![a, b], vec![0, 0]], edges: vec![[0, 1]],
//!     edge_features: vec![], root: 1,
//! };
//! let rows = [graph(0, 0), graph(7, 0), graph(11, 3), graph(1, 9)];
//! let models = fit(&rows, &[0, 7, 8, 0], 2, 0, 1, 2).unwrap();
//! assert_eq!(models[0].predict(&graph(42, 9)), Some(33));
//! ```

pub use crate::feature_graph::Graph;
use crate::{feature_graph::MAX_CHANNELS, graph::MAX_HOPS};

mod readout;
pub(crate) use readout::{fit_head, readouts};
mod search;
pub use search::fit;

pub const MAX_WIDTH: usize = 4;

/// All matrices are row-major. Row `i` computes output channel `i`.
/// Each state update clips only after both dot products and the bias.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Layer {
    pub own: Vec<Vec<i32>>,
    pub incoming: Vec<Vec<i32>>,
    pub bias: Vec<i32>,
}

/// Each weight is in −2..=2 and each bias in −255..=255. Both projections
/// have one row per hidden byte. With no edge attributes, each row of
/// `edge_weights` is empty. The final readout clips to a single byte.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Network {
    pub node_weights: Vec<Vec<i32>>,
    pub edge_weights: Vec<Vec<i32>>,
    pub layers: Vec<Layer>,
    pub readout: Vec<i32>,
    pub bias: i32,
}

impl Network {
    /// Check all matrix dimensions and arithmetic limits before prediction
    /// or native code generation.
    pub fn valid(&self) -> bool {
        let width = self.readout.len();
        let weights = |row: &[i32]| row.iter().all(|w| (-2..=2).contains(w));
        let matrix = |m: &[Vec<i32>], columns| {
            m.len() == width && m.iter().all(|r| r.len() == columns && weights(r))
        };
        let projection = |m: &[Vec<i32>], min| {
            m.first()
                .is_some_and(|r| (min..=MAX_CHANNELS).contains(&r.len()) && matrix(m, r.len()))
        };
        (2..=MAX_WIDTH).contains(&width)
            && projection(&self.node_weights, 1)
            && projection(&self.edge_weights, 0)
            && (1..=MAX_HOPS).contains(&self.layers.len())
            && self.layers.iter().all(|layer| {
                matrix(&layer.own, width)
                    && matrix(&layer.incoming, width)
                    && layer.bias.len() == width
                    && layer.bias.iter().all(|b| (-255..=255).contains(b))
            })
            && weights(&self.readout)
            && (-255..=255).contains(&self.bias)
    }

    /// Evaluate synchronous message passing. Returns `None` for malformed
    /// graphs, projections, state updates or output coefficients.
    pub fn predict(&self, graph: &Graph) -> Option<u8> {
        if !self.valid() || !graph.valid(self.node_weights[0].len(), self.edge_weights[0].len()) {
            return None;
        }
        let state = Scratch::default().run(graph, self);
        Some((dot(&self.readout, &state) + self.bias).clamp(0, 255) as u8)
    }
}

type Vector = [i32; MAX_WIDTH];

fn project(weights: &[Vec<i32>], row: &[u8]) -> Vector {
    let mut values = [0; MAX_WIDTH];
    for (slot, coefficients) in values.iter_mut().zip(weights) {
        *slot = coefficients
            .iter()
            .zip(row)
            .map(|(&w, &x)| w * i32::from(x))
            .sum();
    }
    values
}

fn dot(weights: &[i32], x: &Vector) -> i32 {
    weights.iter().zip(x).map(|(&w, &v)| w * v).sum()
}

impl Layer {
    fn update(&self, old: &Vector, incoming: &Vector) -> Vector {
        // Per component at most 4096 × 255 reaches the sum. Even four
        // signed terms of magnitude 2 × 4096 × 255 fit comfortably in i32.
        let mut state = [0; MAX_WIDTH];
        for (i, &b) in self.bias.iter().enumerate() {
            state[i] =
                (dot(&self.own[i], old) + dot(&self.incoming[i], incoming) + b).clamp(0, 255);
        }
        state
    }
}

// Reuse the state, projected offsets and per-vertex sums across trials.
#[derive(Default)]
struct Scratch {
    states: Vec<Vector>,
    offsets: Vec<Vector>,
    sums: Vec<Vector>,
}

impl Scratch {
    fn run(&mut self, g: &Graph, model: &Network) -> Vector {
        self.states.clear();
        self.states.extend(
            g.nodes
                .iter()
                .map(|x| project(&model.node_weights, x).map(|v| v.clamp(0, 255))),
        );
        self.offsets.clear();
        self.offsets.extend(
            g.edge_features
                .iter()
                .map(|x| project(&model.edge_weights, x)),
        );
        self.offsets.resize(g.edges.len(), [0; MAX_WIDTH]);
        self.sums.resize(g.nodes.len(), [0; MAX_WIDTH]);
        for (k, layer) in model.layers.iter().enumerate() {
            let last = k + 1 == model.layers.len();
            if last {
                self.sums[g.root] = [0; MAX_WIDTH];
            } else {
                self.sums.fill([0; MAX_WIDTH]);
            }
            // Finish reading all senders before overwriting a single state.
            for (&[u, v], offset) in g.edges.iter().zip(&self.offsets) {
                if last && v != g.root {
                    continue;
                }
                let sum = &mut self.sums[v];
                let sender = self.states[u];
                for c in 0..MAX_WIDTH {
                    sum[c] += (sender[c] + offset[c]).clamp(0, 255);
                }
            }
            if last {
                return layer.update(&self.states[g.root], &self.sums[g.root]);
            }
            for (state, sum) in self.states.iter_mut().zip(&self.sums) {
                *state = layer.update(state, sum);
            }
        }
        unreachable!("nonempty validated layers")
    }
}

#[cfg(test)]
mod tests;
