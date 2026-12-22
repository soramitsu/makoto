//! Learn Boolean stopping conditions over the current decoder row,
//! encoder context and low byte of the zero-based position.
//!
//! The decoder learns from returned sequences. As in [`super::stop`],
//! a shorter sequence also constrains the first omitted state. Reaching
//! the caller's limit supplies no terminal observation. The predicate is
//! evaluated **before** emitting a row. A true result ends generation.
//!
//! The learner partitions observations with exact byte comparisons,
//! threshold tests and bit tests. Trees permit conjunction, disjunction,
//! negation and non-monotone decisions such as XOR. The learner accepts
//! at most 1,048,576 decisions per fit. A bit-split fallback can fit any
//! consistent truth table with up to eight varying bits across all inputs.
//! Beyond that, the bounded search can miss a consistent tree.
//! Observational agreement on training
//! decisions alone cannot establish how the predicate behaves elsewhere.
//!
//! ```
//! use makoto_learn::sequence::predicate::{Decision,Predicate};
//! let data=[[0,0],[0,1],[1,0],[1,1]];
//! let samples=data.each_ref().map(|x|Decision{
//!     row:x, context:&[], index:0, stop:x[0]!=x[1],
//! });
//! let guard=Predicate::fit(&samples).unwrap();
//! assert_eq!(guard.evaluate(&[0,1],&[],0),Some(true));
//! assert_eq!(guard.evaluate(&[1,1],&[],0),Some(false));
//! ```
pub use super::stop::{Rows, DEFAULT_LIMIT};
use super::{
    check_graphs, check_labels, check_trees, encoder, graph_encoder, hidden_fold, hidden_graph,
    stop::{rows, train::Search},
    stream, tree_context, tree_encoder, Context, Decoder, Graph, Node, MAX_OUTPUTS, MAX_WIDTH,
};
mod feedback;
pub use feedback::{fit_graph_until, fit_tree_until, CustomFit};
mod learn;
#[cfg(test)]
mod tests;

/// Maximum number of decisions from root to leaf.
pub const MAX_DEPTH: usize = 12;
/// Maximum number of leaves and branches combined.
pub const MAX_NODES: usize = 511;

/// One input to a test. Feature numbers start at zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Feature {
    Channel(usize),
    Context(usize),
    /// Zero-based decoder position modulo 256.
    Index,
    Constant(u8),
}

impl Feature {
    pub(super) fn valid(self, channels: usize, width: usize) -> bool {
        match self {
            Self::Channel(i) => i < channels,
            Self::Context(i) => i < width,
            _ => true,
        }
    }

    pub(super) fn value(self, row: &[u8], context: &[u8], index: u8) -> u8 {
        match self {
            Self::Channel(i) => row[i],
            Self::Context(i) => context[i],
            Self::Index => index,
            Self::Constant(v) => v,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Test {
    /// The first operand is less than or equal to the second.
    Le(Feature, Feature),
    Eq(Feature, Feature),
    /// The numbered bit (0 for the least significant, through 7) is set.
    Bit(Feature, u8),
}

impl Test {
    pub(super) fn valid(self, channels: usize, width: usize) -> bool {
        match self {
            Self::Le(a, b) | Self::Eq(a, b) => a.valid(channels, width) && b.valid(channels, width),
            Self::Bit(a, i) => i < 8 && a.valid(channels, width),
        }
    }

    pub(super) fn matches(self, row: &[u8], context: &[u8], index: u8) -> bool {
        let value = |x: Feature| x.value(row, context, index);
        match self {
            Self::Le(a, b) => value(a) <= value(b),
            Self::Eq(a, b) => value(a) == value(b),
            Self::Bit(a, i) => value(a) & (1 << i) != 0,
        }
    }
}

/// A decision tree. A true leaf stops before the current row.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Predicate {
    Leaf(bool),
    Branch {
        test: Test,
        yes: Box<Predicate>,
        no: Box<Predicate>,
    },
}

/// A fully observed decision for direct supervised predicate fitting.
/// Whole-trajectory fitting generates these examples internally.
#[derive(Clone, Copy, Debug)]
pub struct Decision<'a> {
    pub row: &'a [u8],
    pub context: &'a [u8],
    pub index: usize,
    pub stop: bool,
}

impl Predicate {
    /// Fit a decision tree with no training classification errors.
    /// Only the low eight bits of each index participate.
    pub fn fit(samples: &[Decision<'_>]) -> Result<Self, String> {
        learn::fit(samples)
    }

    /// Validate all paths and references for the specified encoder and
    /// row widths, including branches that may be unreachable on a sample.
    pub fn valid(&self, width: usize, channels: usize) -> bool {
        fn check(
            p: &Predicate,
            width: usize,
            channels: usize,
            depth: usize,
            left: &mut usize,
        ) -> bool {
            if *left == 0 {
                return false;
            }
            *left -= 1;
            match p {
                Predicate::Leaf(_) => true,
                Predicate::Branch { test, yes, no } => {
                    depth < MAX_DEPTH
                        && test.valid(channels, width)
                        && check(yes, width, channels, depth + 1, left)
                        && check(no, width, channels, depth + 1, left)
                }
            }
        }
        let mut budget = MAX_NODES;
        width <= MAX_WIDTH
            && (1..=MAX_OUTPUTS).contains(&channels)
            && check(self, width, channels, 0, &mut budget)
    }

    /// Evaluate before emitting a row. Invalid references and oversized
    /// trees return `None`, regardless of the path taken.
    pub fn evaluate(&self, row: &[u8], context: &[u8], index: usize) -> Option<bool> {
        self.valid(context.len(), row.len())
            .then(|| self.fires(row, context, index as u8))
    }

    pub(super) fn fires(&self, row: &[u8], context: &[u8], index: u8) -> bool {
        let mut p = self;
        loop {
            match p {
                Self::Leaf(value) => return *value,
                Self::Branch { test, yes, no } => {
                    p = if test.matches(row, context, index) {
                        yes
                    } else {
                        no
                    }
                }
            }
        }
    }

    /// Return the positive tests when the tree is a simple OR chain.
    /// Constant false corresponds to an empty chain.
    pub fn any_of(&self) -> Option<Vec<Test>> {
        let mut p = self;
        let mut tests = vec![];
        while let Self::Branch { test, yes, no } = p {
            if **yes != Self::Leaf(true) || tests.len() == MAX_DEPTH {
                return None;
            }
            tests.push(*test);
            p = no;
        }
        (*p == Self::Leaf(false)).then_some(tests)
    }

    // An independent channel that moves one step toward a target hits
    // it exactly after the unsigned gap. A channel moving away never
    // crosses it. Saturation cannot introduce a hit beyond this range.
    fn first_hit(&self, d: &Decoder, context: &[u8]) -> Option<usize> {
        use Feature::{Channel as C, Constant as K};
        let mut p = self;
        let mut first = usize::MAX;
        while let Self::Branch { test, yes, no } = p {
            if **yes != Self::Leaf(true) {
                return None;
            }
            let (c, target) = match *test {
                Test::Eq(C(c), K(v))
                | Test::Eq(K(v), C(c))
                | Test::Le(C(c), K(v))
                | Test::Le(K(v), C(c)) => (c, v),
                _ => return None,
            };
            let x = d.initial[c].value(context);
            let hit = match *test {
                Test::Le(C(_), _) => x <= target,
                Test::Le(K(_), _) => x >= target,
                _ => x == target,
            };
            if hit {
                return Some(0);
            }
            let step = d.transition[c].bias;
            if !(-1..=1).contains(&step) {
                return None;
            }
            if (x < target && step == 1) || (x > target && step == -1) {
                first = first.min(usize::from(x.abs_diff(target)));
            }
            p = no;
        }
        (*p == Self::Leaf(false)).then_some(first)
    }

    // After 255 independent integer translations every nonconstant
    // byte has saturated. The only remaining variable is the low position
    // byte, so 256 additional checks cover all possible future decisions.
    fn translated_count(&self, d: &Decoder, context: &[u8], limit: usize) -> usize {
        if let Some(n) = self.first_hit(d, context) {
            return limit.min(n);
        }
        let mut row = [0; MAX_OUTPUTS];
        let row = &mut row[..d.initial.len()];
        for (v, h) in row.iter_mut().zip(&d.initial) {
            *v = h.value(context);
        }
        for i in 0..limit.min(255 + 256) {
            if self.fires(row, context, i as u8) {
                return i;
            }
            for (v, h) in row.iter_mut().zip(&d.transition) {
                *v = (i32::from(*v) + h.bias).clamp(0, 255) as u8;
            }
        }
        limit
    }

    fn generate(&self, d: &Decoder, context: &[u8], limit: usize) -> Option<Vec<u8>> {
        if limit == 0 || *self == Self::Leaf(true) {
            return Some(vec![]);
        }
        if d.translations(context.len()) {
            let n = self.translated_count(d, context, limit);
            if let Ok(count) = u8::try_from(n) {
                return Some(d.generate_count(context, count));
            }
            return stream::Rows::new(d, context, n).try_collect_flat();
        }
        Rows::boolean(self, d, context, limit).try_collect_flat()
    }
}

// Caller-supplied predicates may inspect the full index or keep state.
// Never skip repeated decoder states when calling user code.
fn custom<'a, F>(
    d: &'a Decoder,
    x: Context,
    width: usize,
    limit: Option<usize>,
    mut stop: F,
) -> impl Iterator<Item = stream::Row> + 'a
where
    F: FnMut(&[u8], &[u8], usize) -> bool + 'a,
{
    stream::Rows::new(d, &x[..width], limit.unwrap_or(DEFAULT_LIMIT))
        .enumerate()
        .take_while(move |(i, row)| !stop(row.as_ref(), &x[..width], *i))
        .map(|(_, row)| row)
}

/// A graph encoder with clipped-sum pooling and a learned stop test.
/// The decoder's byte-length head is unused.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GraphModel {
    pub network: hidden_graph::MultiNetwork,
    pub decoder: Decoder,
    pub predicate: Predicate,
}

impl GraphModel {
    pub fn valid(&self) -> bool {
        let w = self.network.node_weights.len();
        graph_encoder(&self.network)
            && self.decoder.valid_readouts(w)
            && self.predicate.valid(w, self.decoder.initial.len())
    }

    fn context(&self, g: &Graph) -> Option<Context> {
        let net = &self.network;
        (self.valid() && g.valid(net.node_weights[0].len(), net.edge_weights[0].len()))
            .then(|| encoder::pool(net, g))
    }

    /// Generate until the first stop or the safety limit.
    pub fn stream(&self, g: &Graph, limit: Option<usize>) -> Option<Rows<'_>> {
        let x = self.context(g)?;
        Some(Rows::boolean(
            &self.predicate,
            &self.decoder,
            &x[..self.network.node_weights.len()],
            limit.unwrap_or(DEFAULT_LIMIT),
        ))
    }

    /// Replace the learned decision with a callback for this prediction.
    /// The arguments are current row, context and full zero-based index.
    /// The safety limit is enforced even when the callback always returns false.
    pub fn stream_until<'a, F>(
        &'a self,
        g: &Graph,
        limit: Option<usize>,
        stop: F,
    ) -> Option<impl Iterator<Item = stream::Row> + 'a>
    where
        F: FnMut(&[u8], &[u8], usize) -> bool + 'a,
    {
        let x = self.context(g)?;
        Some(custom(
            &self.decoder,
            x,
            self.network.node_weights.len(),
            limit,
            stop,
        ))
    }

    /// Return accepted rows as contiguous bytes.
    pub fn predict_flat(&self, g: &Graph, limit: Option<usize>) -> Option<Vec<u8>> {
        let x = self.context(g)?;
        self.predicate.generate(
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
    pub predicate: Predicate,
}

impl TreeModel {
    pub fn valid(&self) -> bool {
        let w = self.network.payload.len();
        tree_encoder(&self.network)
            && self.decoder.valid_readouts(w)
            && self.predicate.valid(w, self.decoder.initial.len())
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
        Some(Rows::boolean(
            &self.predicate,
            &self.decoder,
            &x[..self.network.payload.len()],
            limit.unwrap_or(DEFAULT_LIMIT),
        ))
    }

    /// Replace the learned decision with a callback for this prediction.
    /// The arguments are current row, context and full zero-based index.
    /// The safety limit is enforced even when the callback always returns false.
    pub fn stream_until<'a, F>(
        &'a self,
        nodes: &[Node],
        limit: Option<usize>,
        stop: F,
    ) -> Option<impl Iterator<Item = stream::Row> + 'a>
    where
        F: FnMut(&[u8], &[u8], usize) -> bool + 'a,
    {
        let x = self.context(nodes)?;
        Some(custom(
            &self.decoder,
            x,
            self.network.payload.len(),
            limit,
            stop,
        ))
    }

    /// Return accepted rows as contiguous bytes.
    pub fn predict_flat(&self, nodes: &[Node], limit: Option<usize>) -> Option<Vec<u8>> {
        let x = self.context(nodes)?;
        self.predicate.generate(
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
                self.predicate.generate(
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
    check_decisions(labels, limits)?;
    let Some(mut search) = Search::<_, learn::Learner>::new(labels, width, channels, limits, ())?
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
        .map(|(network, decoder, predicate)| GraphModel {
            network,
            decoder,
            predicate,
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
    check_decisions(labels, limits)?;
    let Some(mut search) = Search::<_, learn::Learner>::new(labels, width, channels, limits, ())?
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
        .map(|(network, decoder, predicate)| TreeModel {
            network,
            decoder,
            predicate,
        })
        .collect())
}

pub(super) fn check_decisions(
    labels: &[Vec<Vec<u8>>],
    limits: Option<&[usize]>,
) -> Result<(), String> {
    let mut remaining = learn::LIMIT;
    for (i, ys) in labels.iter().enumerate() {
        let cap = limits
            .and_then(|xs| xs.get(i))
            .copied()
            .unwrap_or(DEFAULT_LIMIT);
        let required = ys.len() + usize::from(ys.len() < cap);
        remaining = remaining
            .checked_sub(required)
            .ok_or("predicate training exceeds 1048576 observed and inferred decisions")?;
    }
    Ok(())
}
