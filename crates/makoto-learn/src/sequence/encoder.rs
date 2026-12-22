//! Bounded structural proposals for context generation. Every proposal is
//! an ordinary hidden network, so fitting, native emission and prediction
//! can share its parameter representation.
use super::{hidden_fold, hidden_graph, Context, Graph, Node, MAX_WIDTH};
use hidden_graph::{identity, Layer};

type Matrix = Vec<Vec<i32>>;

fn columns(width: usize, n: usize, offset: usize) -> Matrix {
    (0..width)
        .map(|i| {
            (0..n)
                .map(|j| i32::from(i < n && (i + offset) % n == j))
                .collect()
        })
        .collect()
}

/// One hidden byte per channel of the clipped pooled state. Nonnegative
/// summands allow nested clipped sums to be fused, even with repeated
/// edges. The fast path needs no per-vertex intermediate storage.
pub(super) fn pool(net: &hidden_graph::MultiNetwork, graph: &Graph) -> Context {
    let mut context = [0u8; MAX_WIDTH];
    if let [layer] = net.layers.as_slice() {
        let unweighted = net.edge_weights.iter().flatten().all(|&w| w == 0);
        if identity(&net.node_weights)
            && identity(&layer.incoming)
            && (unweighted || identity(&net.edge_weights))
            && layer.own.iter().flatten().all(|&w| w == 0)
            && layer.bias.iter().all(|&b| b == 0)
        {
            let columns = if unweighted {
                0
            } else {
                net.edge_weights[0].len()
            };
            let width = net
                .node_weights
                .len()
                .min(net.node_weights[0].len().max(columns));
            let totals = &mut context[..width];
            for (i, &[u, _]) in graph.edges.iter().enumerate() {
                for (sum, &x) in totals.iter_mut().zip(&graph.nodes[u]) {
                    *sum = sum.saturating_add(x);
                }
                if !unweighted {
                    for (sum, &x) in totals.iter_mut().zip(&graph.edge_features[i]) {
                        *sum = sum.saturating_add(x);
                    }
                }
                if totals.iter().all(|&v| v == 255) {
                    break;
                }
            }
            return context;
        }
    }
    for state in net.vertex_states(graph) {
        for (sum, x) in context.iter_mut().zip(state) {
            *sum = sum.saturating_add(x as u8);
        }
    }
    context
}

/// Try unweighted, self-inclusive, edge-conditioned and multi-hop sums.
/// The last family moves less prominent features into narrow projections.
pub(super) fn graphs(
    n: usize,
    e: usize,
    w: usize,
    max_hops: usize,
    mut visit: impl FnMut(hidden_graph::MultiNetwork) -> bool,
) {
    let eye = columns(w, w, 0);
    let zeros = vec![vec![0; w]; w];
    let mut offer =
        |depth: usize, own: bool, incoming: bool, bias: i32, nodes: Matrix, edges: Matrix| {
            let layer = Layer {
                own: if own { eye.clone() } else { zeros.clone() },
                incoming: if incoming { eye.clone() } else { zeros.clone() },
                bias: vec![bias; w],
            };
            visit(hidden_graph::MultiNetwork {
                node_weights: nodes,
                edge_weights: edges,
                layers: vec![layer; depth],
                readout: eye.clone(),
                bias: vec![0; w],
            })
        };
    let empty = || vec![vec![0; e]; w];
    let nodes = || columns(w, n, 0);
    for depth in 1..=max_hops {
        if offer(depth, false, true, 0, nodes(), empty())
            || offer(depth, true, true, 0, nodes(), empty())
        {
            return;
        }
        if depth == 1
            && (offer(1, true, false, 0, nodes(), empty())
                || offer(1, false, false, 1, nodes(), empty()))
        {
            return;
        }
        if e > 0 {
            let edges = || columns(w, e, 0);
            let negative = edges()
                .iter()
                .map(|r| r.iter().map(|x| -x).collect())
                .collect();
            if offer(depth, false, true, 0, nodes(), edges())
                || offer(depth, false, true, 0, nodes(), negative)
                || offer(depth, false, true, 0, vec![vec![0; n]; w], edges())
            {
                return;
            }
        }
        if w < n {
            for offset in 1..n {
                if offer(depth, false, true, 0, columns(w, n, offset), empty())
                    || depth == 1 && offer(1, true, false, 0, columns(w, n, offset), empty())
                {
                    return;
                }
            }
        }
    }
}

/// Every subtree must end immediately before its parent or next sibling.
/// Checking with a stack of completed roots detects disconnected input,
/// references across trees and repeated child links without recursion.
pub(super) struct Forest<'a> {
    nodes: &'a [Node],
    roots: &'a [usize],
    totals: Option<Vec<Context>>,
}

impl<'a> Forest<'a> {
    pub(super) fn new(
        nodes: &'a [Node],
        roots: &'a [usize],
        fields: usize,
        links: usize,
        width: usize,
    ) -> Option<Self> {
        if nodes.is_empty() || roots.last() != Some(&(nodes.len() - 1)) {
            return None;
        }
        let mut pending = Vec::new();
        let mut contexts = Vec::new();
        let mut total = [0u8; MAX_WIDTH];
        let mut unsigned = true;
        for (i, node) in nodes.iter().enumerate() {
            if node.payload.len() != fields
                || node.children.len() != links
                || node
                    .payload
                    .iter()
                    .any(|&x| !(i64::from(i32::MIN)..=i64::from(u32::MAX)).contains(&x))
            {
                return None;
            }
            for child in node.children.iter().rev().flatten() {
                if pending.pop() != Some(*child) {
                    return None;
                }
            }
            // With nonnegative payloads, clipping each addition yields
            // the same root as clipping at every internal node. Accumulate
            // during validation and avoid allocating all intermediate states.
            for (sum, &x) in total[..width].iter_mut().zip(&node.payload) {
                unsigned &= x >= 0;
                *sum = sum.saturating_add(x.clamp(0, 255) as u8);
            }
            if roots.get(contexts.len()) == Some(&i) {
                if !pending.is_empty() {
                    return None;
                }
                contexts.push(total);
                total.fill(0);
            } else {
                pending.push(i);
            }
        }
        (contexts.len() == roots.len()).then_some(Self {
            nodes,
            roots,
            totals: unsigned.then_some(contexts),
        })
    }

    pub(super) fn contexts(&mut self, net: &hidden_fold::MultiNetwork) -> Vec<Context> {
        if identity(&net.payload)
            && net.children.iter().all(|m| identity(m))
            && net.bias.iter().all(|&x| x == 0)
        {
            if let Some(totals) = self.totals.take() {
                return totals;
            }
        }
        let mut states = Vec::with_capacity(self.nodes.len());
        net.states(self.nodes, &mut states);
        self.roots
            .iter()
            .map(|&i| states[i].map(|x| x as u8))
            .collect()
    }
}

/// Independent subtree totals, root features, child-specific totals,
/// subtree sizes and alternate payload projections.
pub(super) fn trees(
    fields: usize,
    links: usize,
    w: usize,
    mut visit: impl FnMut(hidden_fold::MultiNetwork) -> bool,
) {
    let eye = columns(w, w, 0);
    let zeros = vec![vec![0; w]; w];
    let mut net = hidden_fold::MultiNetwork {
        payload: columns(w, fields, 0),
        children: vec![eye.clone(); links],
        bias: vec![0; w],
        readout: eye.clone(),
        output_bias: vec![0; w],
    };
    for offset in 0..if w < fields { fields } else { 1 } {
        net.payload = columns(w, fields, offset);
        net.children.fill(eye.clone());
        if visit(net.clone()) {
            return;
        }
        net.children.fill(zeros.clone());
        if visit(net.clone()) {
            return;
        }
        if links == 2 {
            for i in 0..2 {
                net.children[i] = eye.clone();
                if visit(net.clone()) {
                    return;
                }
                net.children[i] = zeros.clone();
            }
        }
    }
    net.children.fill(eye);
    net.payload = columns(w, fields, 0);
    net.bias[w - 1] = 1;
    net.payload[w - 1].fill(0);
    visit(net);
}
