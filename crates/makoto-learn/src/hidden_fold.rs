//! Bottom-up vector folds. All nodes share the same payload projection,
//! one matrix per child position and up to eight clipped byte readouts.
//! Only the outputs are supervised. A parent sees its children's hidden
//! states. Every child must come before its parent in the input slice.
//!
//! ```
//! use makoto_learn::{fold::Node, hidden_fold::fit_multi};
//! let leaf = |a,b| Node { payload: vec![a,b], children: vec![None] };
//! let nodes = [leaf(13, 4), leaf(6, 12), Node {
//!     payload: vec![250, 1], children: vec![Some(0)],
//! }];
//! let labels = [vec![13, 4, 9], vec![6, 12, 0], vec![255, 5, 250]];
//! let net = fit_multi(&nodes, &labels, 2).unwrap();
//! assert_eq!(net.predict(&nodes).unwrap(), labels);
//! assert_eq!(net.predict_root(&nodes).unwrap(), labels[2]);
//! ```
use crate::{
    fold::Node,
    hidden_graph::{fit_head, readouts, Vector, MAX_WIDTH},
};

pub use crate::hidden_graph::MAX_OUTPUTS;

/// All outputs use a common hidden state, with one readout row and bias
/// per output channel. Rows and biases follow the order of the labels.
pub type MultiNetwork = Network<Vec<Vec<i32>>, Vec<i32>>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Network<R = Vec<i32>, B = i32> {
    /// Rows map the current payload to the next state.
    pub payload: Vec<Vec<i32>>,
    /// Indexed by link, destination channel and source channel.
    pub children: Vec<Vec<Vec<i32>>>,
    pub bias: Vec<i32>,
    pub readout: R,
    pub output_bias: B,
}

impl<R, B> Network<R, B> {
    fn valid_layers(&self) -> bool {
        let width = self.bias.len();
        let fields = self.payload.first().map_or(0, Vec::len);
        let weights = |row: &[i32]| row.iter().all(|v| (-2..=2).contains(v));
        let matrix =
            |m: &[Vec<i32>], n| m.len() == width && m.iter().all(|r| r.len() == n && weights(r));
        (1..=MAX_WIDTH).contains(&width)
            && (1..=16).contains(&fields)
            && (1..=2).contains(&self.children.len())
            && matrix(&self.payload, fields)
            && self.children.iter().all(|m| matrix(m, width))
            && self.bias.iter().all(|b| (-255..=255).contains(b))
    }

    fn valid_head(&self, row: &[i32], bias: i32) -> bool {
        row.len() == self.bias.len()
            && row.iter().all(|v| (-2..=2).contains(v))
            && (-255..=255).contains(&bias)
    }

    // A tree of independent totals has no cross-channel dependencies.
    // Trailing channels beyond the payload always stay zero by induction.
    fn independent_totals(&self) -> bool {
        let identity = |m: &[Vec<i32>]| {
            m.iter()
                .enumerate()
                .all(|(i, row)| row.iter().enumerate().all(|(j, &w)| w == i32::from(i == j)))
        };
        self.bias.iter().all(|&b| b == 0)
            && identity(&self.payload)
            && self.children.iter().all(|m| identity(m))
    }

    // Earlier child indices make each state available exactly once. Keep
    // one contiguous allocation and avoid recursion even for linked lists.
    pub(crate) fn states(&self, nodes: &[Node], states: &mut Vec<Vector>) {
        states.clear();
        if self.independent_totals() {
            // Specialize the common unsigned-sum structure once per forest.
            match self.bias.len().min(self.payload[0].len()) {
                1 => return totals::<1>(nodes, states),
                2 => return totals::<2>(nodes, states),
                3 => return totals::<3>(nodes, states),
                4 => return totals::<4>(nodes, states),
                _ => unreachable!("checked widths"),
            }
        }
        for node in nodes {
            let mut result = [0; MAX_WIDTH];
            for (i, dst) in result.iter_mut().take(self.bias.len()).enumerate() {
                let mut x = i64::from(self.bias[i]);
                for (&w, &v) in self.payload[i].iter().zip(&node.payload) {
                    x += i64::from(w) * v;
                }
                for (matrix, child) in self.children.iter().zip(&node.children) {
                    if let Some(j) = child {
                        for (&w, &v) in matrix[i].iter().zip(&states[*j]) {
                            x += i64::from(w * v);
                        }
                    }
                }
                *dst = x.clamp(0, 255) as i32;
            }
            states.push(result);
        }
    }

    fn checked_states(&self, nodes: &[Node]) -> Option<Vec<Vector>> {
        if !schema(nodes, self.payload[0].len(), self.children.len()) {
            return None;
        }
        let mut states = Vec::with_capacity(nodes.len());
        self.states(nodes, &mut states);
        Some(states)
    }
}

fn totals<const W: usize>(nodes: &[Node], states: &mut Vec<Vector>) {
    for node in nodes {
        let mut sums = [0i64; W];
        sums.copy_from_slice(&node.payload[..W]);
        for &child in node.children.iter().flatten() {
            for (total, &value) in sums.iter_mut().zip(&states[child]) {
                *total += i64::from(value);
            }
        }
        // Payloads may be signed. Clip after adding both child states.
        let mut state = [0; MAX_WIDTH];
        for (dst, sum) in state.iter_mut().zip(sums) {
            *dst = sum.clamp(0, 255) as i32;
        }
        states.push(state);
    }
}

fn project(state: &Vector, row: &[i32], bias: i32) -> u8 {
    let y = row.iter().zip(state).fold(bias, |x, (&w, &a)| x + w * a);
    y.clamp(0, 255) as u8
}

impl Network {
    pub fn valid(&self) -> bool {
        self.bias.len() >= 2
            && self.valid_layers()
            && self.valid_head(&self.readout, self.output_bias)
    }

    /// Return every node's byte readout, including intermediate subtrees.
    pub fn predict(&self, nodes: &[Node]) -> Option<Vec<u8>> {
        if !self.valid() {
            return None;
        }
        let states = self.checked_states(nodes)?;
        Some(
            states
                .iter()
                .map(|v| project(v, &self.readout, self.output_bias))
                .collect(),
        )
    }
}

impl MultiNetwork {
    pub fn valid(&self) -> bool {
        self.valid_layers()
            && (1..=MAX_OUTPUTS).contains(&self.readout.len())
            && self.output_bias.len() == self.readout.len()
            && self
                .readout
                .iter()
                .zip(&self.output_bias)
                .all(|(row, &b)| self.valid_head(row, b))
    }

    pub(crate) fn row<'a>(&'a self, state: &'a Vector) -> impl Iterator<Item = u8> + 'a {
        self.readout
            .iter()
            .zip(&self.output_bias)
            .map(|(row, &b)| project(state, row, b))
    }

    /// All node outputs, grouped by node in the supplied postorder.
    pub fn predict(&self, nodes: &[Node]) -> Option<Vec<Vec<u8>>> {
        if !self.valid() {
            return None;
        }
        let states = self.checked_states(nodes)?;
        Some(states.iter().map(|v| self.row(v).collect()).collect())
    }

    /// All node outputs in one contiguous buffer. The channels of node
    /// `i` begin at `i * self.readout.len()`.
    pub fn predict_flat(&self, nodes: &[Node]) -> Option<Vec<u8>> {
        if !self.valid() {
            return None;
        }
        let states = self.checked_states(nodes)?;
        let mut bytes = Vec::with_capacity(states.len() * self.readout.len());
        for state in &states {
            bytes.extend(self.row(state));
        }
        Some(bytes)
    }

    /// Only project the final node's state. For one tree this is the root.
    /// Returns `None` for empty input or invalid models or nodes.
    pub fn predict_root(&self, nodes: &[Node]) -> Option<Vec<u8>> {
        if !self.valid() {
            return None;
        }
        let states = self.checked_states(nodes)?;
        Some(self.row(states.last()?).collect())
    }
}

pub(crate) fn schema(nodes: &[Node], fields: usize, links: usize) -> bool {
    nodes.iter().enumerate().all(|(i, node)| {
        node.payload.len() == fields
            && node.children.len() == links
            && node
                .payload
                .iter()
                .all(|&x| (i64::from(i32::MIN)..=i64::from(u32::MAX)).contains(&x))
            && node.children.iter().flatten().all(|&j| j < i)
    })
}

/// Search shared recurrent matrices using labels on postorder subtrees.
/// Try independent totals, then learn signed cross-channel and position
/// weights by coordinate descent. The search is bounded and incomplete.
pub fn fit(nodes: &[Node], labels: &[u8], width: usize) -> Result<Network, String> {
    if !(2..=MAX_WIDTH).contains(&width) {
        return Err("expected 2..=4 hidden channels".into());
    }
    let mut net = train(nodes, &[labels], width, None)?;
    Ok(Network {
        payload: net.payload,
        children: net.children,
        bias: net.bias,
        readout: net.readout.remove(0),
        output_bias: net.output_bias[0],
    })
}

/// Jointly fit a shared state with 1..=4 hidden channels. Each node in
/// postorder needs one row of 1..=8 labels, all rows of the same length.
/// Each candidate is scored on all nodes and outputs, including subtrees.
pub fn fit_multi(nodes: &[Node], labels: &[Vec<u8>], width: usize) -> Result<MultiNetwork, String> {
    let outputs = labels.first().map_or(0, Vec::len);
    if !(1..=MAX_OUTPUTS).contains(&outputs)
        || nodes.len() > 65536
        || labels.len() != nodes.len()
        || labels.iter().any(|r| r.len() != outputs)
    {
        return Err("expected 1..=65536 nodes with 1..=8 byte labels per node".into());
    }
    // Transpose once, then each readout can scan contiguous labels.
    let columns: Vec<Vec<u8>> = (0..outputs)
        .map(|i| labels.iter().map(|r| r[i]).collect())
        .collect();
    let slices = columns.iter().map(Vec::as_slice).collect::<Vec<_>>();
    train(nodes, &slices, width, None)
}

// When a length gate is present, `emissions` maps supervised rows back
// to their source node. Every node still participates in propagation.
pub(crate) fn train(
    nodes: &[Node],
    columns: &[&[u8]],
    width: usize,
    emissions: Option<&[usize]>,
) -> Result<MultiNetwork, String> {
    let first = nodes.first().ok_or("empty forest")?;
    let (fields, links) = (first.payload.len(), first.children.len());
    if !(1..=MAX_WIDTH).contains(&width)
        || !(1..=16).contains(&fields)
        || !(1..=2).contains(&links)
        || !(1..=MAX_OUTPUTS).contains(&columns.len())
        || columns
            .iter()
            .any(|ys| ys.len() != emissions.map_or(nodes.len(), <[usize]>::len))
        || emissions.is_some_and(|ix| ix.iter().any(|&i| i >= nodes.len()))
        || nodes.len() > 65536
        || !schema(nodes, fields, links)
    {
        return Err("expected a postorder forest with consistent labels, 1..=16 fields, one or two links and 1..=4 hidden channels".into());
    }
    let identity = |n| {
        (0..width)
            .map(|i| (0..n).map(|j| i32::from(i == j)).collect::<Vec<_>>())
            .collect::<Vec<_>>()
    };
    let mut model = MultiNetwork {
        payload: identity(fields),
        children: vec![identity(width); links],
        bias: vec![0; width],
        readout: vec![vec![0; width]; columns.len()],
        output_bias: vec![0; columns.len()],
    };
    if columns[0].is_empty() {
        return Ok(model);
    }
    let heads = readouts(width);
    let mut states = Vec::with_capacity(nodes.len());
    let mut selected = Vec::new();
    let mut evaluate = |m: &MultiNetwork, ceiling: u64| {
        m.states(nodes, &mut states);
        let rows = if let Some(indices) = emissions {
            selected.clear();
            selected.extend(indices.iter().map(|&i| states[i]));
            &selected
        } else {
            &states
        };
        let mut weights = [[0; MAX_WIDTH]; MAX_OUTPUTS];
        let mut bias = [0; MAX_OUTPUTS];
        let mut loss = (0u64, 0u8);
        for (i, labels) in columns.iter().enumerate() {
            let (w, b, error, max) = fit_head(rows, labels, &heads);
            weights[i] = w;
            bias[i] = b;
            loss.0 += error;
            loss.1 = loss.1.max(max);
            if loss.0 > ceiling {
                break;
            }
        }
        (loss, weights, bias)
    };
    let (mut best, mut head, mut bias) = evaluate(&model, u64::MAX);
    if emissions.is_some() && best.0 != 0 {
        // A filter can simply return the selected payloads. Consider
        // that whole transition before adjusting one weight at a time.
        let mut local = model.clone();
        for child in &mut local.children {
            for row in child {
                row.fill(0);
            }
        }
        let (loss, w, b) = evaluate(&local, best.0);
        if loss < best {
            model = local;
            best = loss;
            head = w;
            bias = b;
        }
    }
    // Cap work on large forests. Every trial still computes its loss on
    // all subtrees, including predictions propagated through descendants.
    let work = nodes.len().max(columns[0].len()) * heads.len() * columns.len();
    let mut remaining = (32_000_000 / work).max(4);
    for _ in 0..2 {
        let before = best;
        let mut change = |slot: &dyn Fn(&mut MultiNetwork) -> &mut i32, v: i32, relative: bool| {
            if best.0 == 0 || remaining == 0 {
                return;
            }
            let old = *slot(&mut model);
            let next = if relative {
                (old + v).clamp(-255, 255)
            } else {
                v
            };
            if old == next {
                return;
            }
            remaining -= 1;
            *slot(&mut model) = next;
            let (loss, w, b) = evaluate(&model, best.0);
            if loss < best {
                best = loss;
                head = w;
                bias = b;
            } else {
                *slot(&mut model) = old;
            }
        };
        for i in 0..width {
            for j in 0..fields {
                for w in [0, 1, -1, 2, -2] {
                    change(&|m| &mut m.payload[i][j], w, false);
                }
            }
            for link in 0..links {
                for j in 0..width {
                    for w in [0, 1, -1, 2, -2] {
                        change(&|m| &mut m.children[link][i][j], w, false);
                    }
                }
            }
            for step in [128, 64, 32, 16, 8, 4, 2, 1] {
                for d in [-step, step] {
                    change(&|m| &mut m.bias[i], d, true);
                }
            }
        }
        if best.0 == 0 || best == before || remaining == 0 {
            break;
        }
    }
    for (row, w) in model.readout.iter_mut().zip(head) {
        row.copy_from_slice(&w[..width]);
    }
    model.output_bias.copy_from_slice(&bias[..columns.len()]);
    Ok(model)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn node(a: i64, b: i64, l: Option<usize>, r: Option<usize>) -> Node {
        Node {
            payload: vec![a, b],
            children: vec![l, r],
        }
    }
    fn sample() -> Vec<Node> {
        vec![
            node(40, 20, None, None),
            node(240, 220, None, None),
            node(30, 5, Some(0), None),
            node(30, 5, Some(1), None),
            node(7, 18, None, None),
            node(4, 1, Some(0), Some(4)),
        ]
    }
    #[test]
    fn same_child_output_can_have_different_effects_on_parents() {
        let nodes = sample();
        let labels = [20, 20, 45, 30, 0, 12];
        for width in 2..=4 {
            let net = fit(&nodes, &labels, width).unwrap();
            assert_eq!(net.predict(&nodes).unwrap(), labels);
            assert_eq!(&net.readout[..2], &[1, -1]);
            assert_eq!(
                net.predict(&[node(245, 201, None, None), node(29, 4, None, Some(0))])
                    .unwrap(),
                [44, 50]
            );
        }
    }
    #[test]
    fn four_independent_totals_feed_a_single_signed_readout() {
        let leaf = |p: [i64; 4]| Node {
            payload: p.to_vec(),
            children: vec![None],
        };
        let nodes = [
            leaf([10, 0, 0, 0]),
            leaf([0, 0, 10, 0]),
            leaf([10, 7, 0, 0]),
            leaf([0, 0, 10, 6]),
            Node {
                payload: vec![250, 1, 253, 200],
                children: vec![Some(2)],
            },
        ];
        let labels = [10, 10, 3, 4, 255];
        let net = fit(&nodes, &labels, 4).unwrap();
        assert_eq!(net.readout, [1, -1, 1, -1]);
        assert_eq!(net.predict(&nodes).unwrap(), labels);
        let parent = Node {
            payload: vec![230, 0, 4, 17],
            children: vec![Some(0)],
        };
        assert_eq!(
            net.predict(&[leaf([50, 21, 9, 5]), parent]).unwrap(),
            [33, 225]
        );
    }
    #[test]
    fn channels_mix_independently_for_each_child_position() {
        let mut net = fit(&sample(), &[20, 20, 45, 30, 0, 12], 2).unwrap();
        net.children[1].swap(0, 1);
        let nodes = [
            node(80, 10, None, None),
            node(0, 0, Some(0), None),
            node(0, 0, None, Some(0)),
        ];
        assert_eq!(net.predict(&nodes).unwrap(), [70, 70, 0]);
        net.children[0][0].pop();
        assert_eq!(net.predict(&nodes), None);
    }
    #[test]
    fn width_and_postorder_are_checked() {
        let nodes = sample();
        for width in [0, 1, 5] {
            assert!(fit(&nodes, &[0; 6], width).is_err());
        }
        assert!(fit(&nodes, &[0; 5], 2).is_err());
        assert!(fit(&[node(1, 1, Some(0), None)], &[1], 2).is_err());
        assert!(fit(&[node(i64::MIN, 1, None, None)], &[1], 2).is_err());
    }
    #[test]
    fn deep_chain_uses_iterative_postorder() {
        let net = fit(&sample(), &[20, 20, 45, 30, 0, 12], 2).unwrap();
        let mut nodes = vec![node(180, 43, None, None)];
        for i in 1..65536 {
            nodes.push(node(0, 0, None, Some(i - 1)));
        }
        assert_eq!(net.predict(&nodes).unwrap()[65535], 137);
    }
    #[test]
    fn joint_readouts_share_the_states_of_every_subtree() {
        let nodes = sample();
        let labels = [
            vec![40, 20, 20, 0],
            vec![240, 220, 20, 0],
            vec![70, 25, 45, 0],
            vec![255, 225, 30, 0],
            vec![7, 18, 0, 11],
            vec![51, 39, 12, 0],
        ];
        for width in 2..=4 {
            let model = fit_multi(&nodes, &labels, width).unwrap();
            assert_eq!(model.predict(&nodes).unwrap(), labels);
            assert_eq!(model.predict_flat(&nodes).unwrap(), labels.concat());
            assert_eq!(model.predict_root(&nodes).unwrap(), labels[5]);
            let unseen = [
                node(243, 200, None, None),
                node(25, 4, None, Some(0)),
                node(-20, 40, Some(1), None),
            ];
            // The third row clips its negative payload only after adding
            // the child's previously saturated state.
            assert_eq!(
                model.predict(&unseen).unwrap(),
                [
                    vec![243, 200, 43, 0],
                    vec![255, 204, 51, 0],
                    vec![235, 244, 0, 9]
                ]
            );
            assert_eq!(model.predict_root(&unseen).unwrap(), [235, 244, 0, 9]);
        }
    }

    #[test]
    fn later_labels_drive_shared_projection_and_single_state_supports_eight_heads() {
        // The first label is constant and gives no learning signal.
        let nodes = [
            node(0, 0, None, None),
            node(0, 7, None, None),
            node(0, 110, None, None),
            node(0, 215, None, None),
            node(0, 12, Some(1), Some(2)),
            node(0, 1, Some(2), Some(3)),
        ];
        let row = |x: u8| {
            vec![
                9,
                x,
                x.saturating_add(5),
                x.saturating_mul(2),
                255 - x,
                x.saturating_sub(5),
                42u8.saturating_sub(x),
                0,
            ]
        };
        let labels = [0, 7, 110, 215, 129, 255].map(row);
        let net = fit_multi(&nodes, &labels, 1).unwrap();
        assert_eq!(net.readout.len(), MAX_OUTPUTS);
        assert_eq!(net.predict(&nodes).unwrap(), labels);
        assert_eq!(
            net.predict_root(&[node(0, 32, None, None), node(0, 10, None, Some(0))])
                .unwrap(),
            row(42)
        );
    }

    #[test]
    fn child_position_and_cross_channel_weights_feed_multiple_heads() {
        let net = MultiNetwork {
            payload: vec![vec![1, 0], vec![0, 1]],
            children: vec![vec![vec![1, 0], vec![0, 1]], vec![vec![0, 1], vec![1, 0]]],
            bias: vec![0, 0],
            readout: vec![vec![1, -1], vec![0, 1], vec![1, 0]],
            output_bias: vec![2, -10, 7],
        };
        let nodes = [
            node(151, 80, None, None),
            node(35, 170, None, None),
            node(-45, 10, Some(0), Some(1)),
        ];
        assert_eq!(
            net.predict(&nodes).unwrap(),
            [vec![73, 70, 158], vec![0, 160, 42], vec![132, 115, 255]]
        );
        assert_eq!(net.predict_root(&nodes).unwrap(), [132, 115, 255]);
    }

    #[test]
    fn malformed_labels_and_readouts_are_rejected() {
        let nodes = sample();
        let labels = vec![vec![0, 1]; nodes.len()];
        for width in [0, 5] {
            assert!(fit_multi(&nodes, &labels, width).is_err());
        }
        assert!(fit_multi(&[], &[], 2).is_err());
        assert!(fit_multi(&nodes, &labels[1..], 2).is_err());
        for bad in [vec![vec![]; 6], vec![vec![0; 9]; 6], {
            let mut ys = labels.clone();
            ys[5].pop();
            ys
        }] {
            assert!(fit_multi(&nodes, &bad, 2).is_err());
        }
        let mut model = fit_multi(&nodes, &labels, 2).unwrap();
        assert_eq!(model.predict(&[]).unwrap(), Vec::<Vec<u8>>::new());
        assert_eq!(model.predict_root(&[]), None);
        let invalid = [node(2, 1, Some(0), None)];
        assert_eq!(model.predict(&invalid), None);
        assert_eq!(model.predict_root(&invalid), None);
        assert_eq!(model.predict_flat(&invalid), None);
        assert!(fit_multi(&invalid, &[vec![2, 1]], 2).is_err());
        model.output_bias[1] = 256;
        assert_eq!(model.predict_flat(&nodes), None);
        model.output_bias.pop();
        assert!(!model.valid());
        model.output_bias.push(0);
        model.readout[1][1] = -3;
        assert_eq!(model.predict_root(&nodes), None);
        model.readout[1].pop();
        assert_eq!(model.predict(&nodes), None);
        model.readout.clear();
        model.output_bias.clear();
        assert!(!model.valid());
    }

    #[test]
    fn flat_and_root_predictions_are_stack_safe() {
        let train = [
            node(20, 8, None, None),
            node(2, 5, None, None),
            node(4, 9, None, Some(1)),
        ];
        let net = fit_multi(&train, &[vec![20, 8], vec![2, 5], vec![6, 14]], 4).unwrap();
        let mut chain = vec![node(180, 43, None, None)];
        for i in 1..65536 {
            chain.push(node(0, 0, Some(i - 1), None));
        }
        assert_eq!(net.predict_root(&chain).unwrap(), [180, 43]);
        let flat = net.predict_flat(&chain).unwrap();
        assert_eq!(flat.len(), 2 * chain.len());
        assert!(flat.chunks_exact(2).all(|row| row == [180, 43]));
    }
}
