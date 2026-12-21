//! Learn a stop function on the current row, the fixed encoder context
//! and the complete zero-based position. The position supplied to the
//! recurrence still wraps at 256. A stop happens before emission.
//!
//! Search for byte congruences, affine deadlines, comparisons and bit
//! tests. When that search fails, the default fit remembers exactly the
//! observed terminal states. This fallback represents any consistent
//! finite decision set within the training budget.
//! On an unseen key the table continues to the next row or the safety limit.
//! Neither representation guarantees accuracy
//! on inputs outside the training data. Use [fit_graph_generalizing],
//! [fit_tree_generalizing] or [Function::fit_generalizing] to exclude tables.
//! Hold back entire inputs to test extrapolation independently.
//!
//! Each fit accepts up to 1,048,576 decisions including inferred terminal
//! states. A trajectory reaching its limit gives no terminal observation.
//! A shorter trajectory contributes one, even when it is empty.
use super::{
    check_graphs, check_labels, check_trees, encoder, graph_encoder, hidden_fold, hidden_graph,
    predicate::{self, check_decisions},
    stop::{rows, train::Search},
    stream, tree_context, tree_encoder, Context, Decoder, Graph, Node, MAX_OUTPUTS, MAX_WIDTH,
};
pub use super::{
    predicate::{Decision, Feature},
    stop::DEFAULT_LIMIT,
};
mod learn;
#[cfg(test)]
mod tests;

pub const MAX_DEPTH: usize = 12;
pub const MAX_NODES: usize = 63;
pub const MAX_DECISIONS: usize = 1 << 20;

/// One state in the fallback table, ordered by position, row and context.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Key {
    pub index: usize,
    pub row: Vec<u8>,
    pub context: Vec<u8>,
}

/// A byte comparison, a position threshold, an exact position, or a bit
/// of the full position. An absent threshold base means zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Test {
    Byte(predicate::Test),
    /// The selected current row or context byte has this remainder.
    /// The modulus is at least 2 and the remainder is less than it.
    Modulo {
        feature: Feature,
        modulus: u8,
        remainder: u8,
    },
    /// Stop when the full position reaches offset + context dot x
    /// + row dot y. Coefficients beyond the active widths must be zero.
    Deadline {
        context: [u8; MAX_WIDTH],
        row: [u8; MAX_OUTPUTS],
        offset: usize,
    },
    AtLeast {
        base: Option<Feature>,
        offset: usize,
    },
    At(usize),
    Bit(u8),
}

fn dot(weights: &[u8], values: &[u8]) -> usize {
    weights
        .iter()
        .zip(values)
        .map(|(&w, &v)| usize::from(w) * usize::from(v))
        .sum()
}
impl Test {
    fn valid(self, width: usize, channels: usize) -> bool {
        match self {
            Self::Byte(t) => t.valid(channels, width),
            Self::Modulo {
                feature,
                modulus,
                remainder,
            } => {
                matches!(feature, Feature::Channel(_) | Feature::Context(_))
                    && feature.valid(channels, width)
                    && modulus >= 2
                    && remainder < modulus
            }
            Self::Deadline {
                context,
                row,
                offset,
            } => {
                let max = 255
                    * context
                        .iter()
                        .chain(&row)
                        .map(|&v| usize::from(v))
                        .sum::<usize>();
                context[width..]
                    .iter()
                    .chain(&row[channels..])
                    .all(|&v| v == 0)
                    && offset.checked_add(max).is_some()
            }
            Self::AtLeast {
                base: Some(x),
                offset,
            } => x.valid(channels, width) && offset <= usize::MAX - 255,
            Self::Bit(i) => u32::from(i) < usize::BITS,
            _ => true,
        }
    }

    /// For a validated test and decoder, can the first positive position
    /// be computed from the initial row alone? A channel may be used if
    /// its update is an exact copy, regardless of its siblings' updates.
    /// The context is constant. The low position byte changes and wraps.
    pub fn can_precompute(self, decoder: &Decoder, width: usize) -> bool {
        use predicate::Test as Byte;
        let fixed = |i: usize| {
            decoder.transition.get(i).is_some_and(|h| {
                h.bias == 0
                    && h.weights
                        .iter()
                        .enumerate()
                        .all(|(j, &w)| w == i32::from(j.checked_sub(width) == Some(i)))
            })
        };
        let stable = |feature| match feature {
            Feature::Channel(i) => fixed(i),
            Feature::Index => false,
            _ => true,
        };
        match self {
            Self::Byte(Byte::Eq(x, y) | Byte::Le(x, y)) => stable(x) && stable(y),
            Self::Byte(Byte::Bit(x, _)) | Self::Modulo { feature: x, .. } => stable(x),
            Self::AtLeast { base, .. } => base.is_none_or(stable),
            Self::Deadline { row, .. } => row.iter().enumerate().all(|(i, &w)| w == 0 || fixed(i)),
            Self::Bit(_) | Self::At(_) => true,
        }
    }

    fn matches(self, row: &[u8], x: &[u8], i: usize) -> bool {
        match self {
            Self::Byte(t) => t.matches(row, x, i as u8),
            Self::Modulo {
                feature,
                modulus,
                remainder,
            } => feature.value(row, x, 0) % modulus == remainder,
            Self::Deadline {
                context,
                row: coeff,
                offset,
            } => i >= offset + dot(&context, x) + dot(&coeff, row),
            Self::AtLeast { base, offset } => {
                i >= offset + base.map_or(0, |b| usize::from(b.value(row, x, i as u8)))
            }
            Self::At(n) => n == i,
            Self::Bit(bit) => i & (1usize << bit) != 0,
        }
    }
}

/// An exact finite classifier. True leaves stop the current trajectory.
/// A table lists only stops, in strictly increasing key order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Function {
    Leaf(bool),
    Branch {
        test: Test,
        yes: Box<Function>,
        no: Box<Function>,
    },
    Table(Vec<Key>),
}
impl Function {
    /// Fit a program or exact finite table from individual decisions.
    pub fn fit(data: &[Decision<'_>]) -> Result<Self, String> {
        learn::fit::<false>(data)
    }

    /// Exclude the exact-state table fallback. A symbolic rule can still
    /// overfit, including by isolating a single position or byte.
    pub fn fit_generalizing(data: &[Decision<'_>]) -> Result<Self, String> {
        learn::fit::<true>(data)
    }

    /// Whether this program avoids terminal tables. This is a structural
    /// property, not an accuracy estimate or proof on unseen states.
    pub fn is_symbolic(&self) -> bool {
        fn visit(f: &Function, depth: usize) -> bool {
            match f {
                Function::Leaf(_) => true,
                Function::Branch { yes, no, .. } => {
                    depth < MAX_DEPTH && visit(yes, depth + 1) && visit(no, depth + 1)
                }
                Function::Table(_) => false,
            }
        }
        visit(self, 0)
    }

    /// Reject malformed references, oversize programs and unsorted tables.
    pub fn valid(&self, width: usize, channels: usize) -> bool {
        fn check(p: &Function, w: usize, c: usize, depth: usize, budget: &mut usize) -> bool {
            if *budget == 0 {
                return false;
            }
            *budget -= 1;
            match p {
                Function::Leaf(_) => true,
                Function::Table(keys) => {
                    depth == 0
                        && keys.len() <= MAX_DECISIONS
                        && keys.windows(2).all(|x| x[0] < x[1])
                        && keys
                            .iter()
                            .all(|k| k.row.len() == c && k.context.len() == w)
                }
                Function::Branch { test, yes, no } => {
                    depth < MAX_DEPTH
                        && test.valid(w, c)
                        && check(yes, w, c, depth + 1, budget)
                        && check(no, w, c, depth + 1, budget)
                }
            }
        }
        let mut budget = MAX_NODES;
        width <= MAX_WIDTH
            && (1..=MAX_OUTPUTS).contains(&channels)
            && check(self, width, channels, 0, &mut budget)
    }

    /// Evaluate an individual decision, validating all references first.
    pub fn evaluate(&self, row: &[u8], context: &[u8], index: usize) -> Option<bool> {
        self.valid(context.len(), row.len())
            .then(|| self.fires(row, context, index))
    }

    fn fires(&self, row: &[u8], x: &[u8], i: usize) -> bool {
        let mut p = self;
        loop {
            match p {
                Self::Leaf(stop) => return *stop,
                Self::Table(keys) => {
                    return keys
                        .binary_search_by(|k| {
                            (k.index, k.row.as_slice(), k.context.as_slice()).cmp(&(i, row, x))
                        })
                        .is_ok()
                }
                Self::Branch { test, yes, no } => {
                    p = if test.matches(row, x, i) { yes } else { no }
                }
            }
        }
    }

    /// The ordered positive tests for a simple disjunction.
    pub fn any_of(&self) -> Option<Vec<Test>> {
        let mut p = self;
        let mut tests = Vec::new();
        while let Self::Branch { test, yes, no } = p {
            if **yes != Self::Leaf(true) || tests.len() == MAX_DEPTH {
                return None;
            }
            tests.push(*test);
            p = no;
        }
        (*p == Self::Leaf(false)).then_some(tests)
    }

    // If the recurrence fixes the referenced channels, a disjunction of
    // byte tests and position events has a closed-form first hit. This
    // also lets the bulk collector reserve exactly once, even at huge caps.
    fn count(&self, d: &Decoder, x: &[u8], limit: usize) -> Option<usize> {
        if limit == 0 || *self == Self::Leaf(true) {
            return Some(0);
        }
        if *self == Self::Leaf(false) {
            return Some(limit);
        }
        let mut row = [0; MAX_OUTPUTS];
        let row = &mut row[..d.initial.len()];
        for (v, h) in row.iter_mut().zip(&d.initial) {
            *v = h.value(x);
        }
        if let Self::Table(keys) = self {
            if !d.translations(x.len()) || d.transition.iter().any(|h| h.bias != 0) {
                return None;
            }
            return Some(
                keys.iter()
                    .find(|k| k.row == row && k.context == x)
                    .map_or(limit, |k| limit.min(k.index)),
            );
        }
        let mut n = limit;
        let mut p = self;
        while let Self::Branch { test, yes, no } = p {
            if **yes != Self::Leaf(true) || !test.can_precompute(d, x.len()) {
                return None;
            }
            match *test {
                Test::Byte(_) | Test::Modulo { .. } => {
                    if test.matches(row, x, 0) {
                        return Some(0);
                    }
                }
                Test::Deadline {
                    context,
                    row: coeff,
                    offset,
                } => {
                    n = n.min(offset + dot(&context, x) + dot(&coeff, row));
                }
                Test::AtLeast { base, offset } => {
                    let threshold = offset + base.map_or(0, |b| usize::from(b.value(row, x, 0)));
                    n = n.min(threshold);
                }
                Test::At(i) => n = n.min(i),
                Test::Bit(i) => n = n.min(1usize << i),
            }
            p = no;
        }
        (*p == Self::Leaf(false)).then_some(n)
    }

    fn generate(&self, d: &Decoder, x: &[u8], limit: usize) -> Option<Vec<u8>> {
        Rows::new(self, d, x, limit).try_collect_flat()
    }
}

/// Lazy, bounded inference. Position is never truncated on a stop check.
#[derive(Clone, Debug)]
pub struct Rows<'a> {
    inner: stream::Rows<'a>,
    guard: Option<&'a Function>,
    x: Context,
    width: usize,
    index: usize,
    done: bool,
}

impl<'a> Rows<'a> {
    fn new(function: &'a Function, d: &'a Decoder, x: &[u8], limit: usize) -> Self {
        let mut context = [0; MAX_WIDTH];
        context[..x.len()].copy_from_slice(x);
        let count = function.count(d, x, limit);
        Self {
            inner: stream::Rows::new(d, x, count.unwrap_or(limit)),
            guard: count.is_none().then_some(function),
            x: context,
            width: x.len(),
            index: 0,
            done: false,
        }
    }

    /// Collect accepted rows with checked sizes and fallible allocation.
    pub fn try_collect_flat(mut self) -> Option<Vec<u8>> {
        if self.done {
            return Some(vec![]);
        }
        if self.guard.is_none() {
            return self.inner.try_collect_flat();
        }
        let mut bytes = Vec::new();
        for row in self.by_ref() {
            bytes.try_reserve(row.as_ref().len()).ok()?;
            bytes.extend_from_slice(row.as_ref());
        }
        Some(bytes)
    }
}
impl Iterator for Rows<'_> {
    type Item = stream::Row;
    fn next(&mut self) -> Option<Self::Item> {
        if self.done {
            return None;
        }
        let row = self.inner.current()?;
        if self
            .guard
            .is_some_and(|f| f.fires(row.as_ref(), &self.x[..self.width], self.index))
        {
            self.done = true;
            return None;
        }
        self.index += 1;
        self.inner.next()
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        (0, Some(if self.done { 0 } else { self.inner.len() }))
    }
}
impl std::iter::FusedIterator for Rows<'_> {}
/// A graph encoder with clipped-sum pooling and a learned stop test.
/// The decoder's byte-length head is unused.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GraphModel {
    pub network: hidden_graph::MultiNetwork,
    pub decoder: Decoder,
    pub function: Function,
}

impl GraphModel {
    pub fn valid(&self) -> bool {
        let w = self.network.node_weights.len();
        graph_encoder(&self.network)
            && self.decoder.valid_readouts(w)
            && self.function.valid(w, self.decoder.initial.len())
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
            &self.function,
            &self.decoder,
            &x[..self.network.node_weights.len()],
            limit.unwrap_or(DEFAULT_LIMIT),
        ))
    }

    /// Return accepted rows as contiguous bytes.
    pub fn predict_flat(&self, g: &Graph, limit: Option<usize>) -> Option<Vec<u8>> {
        let x = self.context(g)?;
        self.function.generate(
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
    pub function: Function,
}

impl TreeModel {
    pub fn valid(&self) -> bool {
        let w = self.network.payload.len();
        tree_encoder(&self.network)
            && self.decoder.valid_readouts(w)
            && self.function.valid(w, self.decoder.initial.len())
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
            &self.function,
            &self.decoder,
            &x[..self.network.payload.len()],
            limit.unwrap_or(DEFAULT_LIMIT),
        ))
    }

    /// Return accepted rows as contiguous bytes.
    pub fn predict_flat(&self, nodes: &[Node], limit: Option<usize>) -> Option<Vec<u8>> {
        let x = self.context(nodes)?;
        self.function.generate(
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
                self.function.generate(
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
    fit_graph_impl::<false>(
        graphs, labels, node_width, edge_width, max_hops, width, channels, limits,
    )
}

/// Like [fit_graph], restricted to programs with no exact-state table.
/// Returns no model if every candidate requires the fallback. Validate
/// the learned rule on independent inputs before relying on it.
#[allow(clippy::too_many_arguments)]
pub fn fit_graph_generalizing(
    graphs: &[Graph],
    labels: &[Vec<Vec<u8>>],
    node_width: usize,
    edge_width: usize,
    max_hops: usize,
    width: usize,
    channels: usize,
    limits: Option<&[usize]>,
) -> Result<Vec<GraphModel>, String> {
    fit_graph_impl::<true>(
        graphs, labels, node_width, edge_width, max_hops, width, channels, limits,
    )
}

#[allow(clippy::too_many_arguments)]
fn fit_graph_impl<const SYMBOLIC: bool>(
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
    check_decisions(labels, limits)?;
    let Some(mut search) =
        Search::<_, learn::Learner<SYMBOLIC>>::new(labels, width, channels, limits, ())?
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
        .map(|(network, decoder, function)| GraphModel {
            network,
            decoder,
            function,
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
    fit_tree_impl::<false>(nodes, roots, labels, width, channels, limits)
}

/// Like [fit_tree], restricted to programs with no exact-state table.
/// Returns no model if every candidate requires the fallback. Validate
/// the learned rule on independent inputs before relying on it.
pub fn fit_tree_generalizing(
    nodes: &[Node],
    roots: &[usize],
    labels: &[Vec<Vec<u8>>],
    width: usize,
    channels: usize,
    limits: Option<&[usize]>,
) -> Result<Vec<TreeModel>, String> {
    fit_tree_impl::<true>(nodes, roots, labels, width, channels, limits)
}

fn fit_tree_impl<const SYMBOLIC: bool>(
    nodes: &[Node],
    roots: &[usize],
    labels: &[Vec<Vec<u8>>],
    width: usize,
    channels: usize,
    limits: Option<&[usize]>,
) -> Result<Vec<TreeModel>, String> {
    check_labels(labels, roots.len(), width, channels, true)?;
    let (mut forest, fields, links) = check_trees(nodes, roots, width)?;
    check_decisions(labels, limits)?;
    let Some(mut search) =
        Search::<_, learn::Learner<SYMBOLIC>>::new(labels, width, channels, limits, ())?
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
        .map(|(network, decoder, function)| TreeModel {
            network,
            decoder,
            function,
        })
        .collect())
}
