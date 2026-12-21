use super::{Graph, Node};

/// Input statistic selected by the length learner.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Source {
    /// An external machine-sized scalar accompanying each graph or tree.
    Horizon,
    /// Vertex count or number of records in the current tree.
    Nodes,
    /// Number of directed edges. Available only to graph models.
    Edges,
    /// Sum of one raw nonnegative node feature or payload field. Index
    /// from zero, excluding links. Negative values invalidate this rule.
    Feature(usize),
    /// No input statistic. The bias is the fixed output size.
    Constant,
}

impl Source {
    pub(super) fn graph(self, g: &Graph, horizon: Option<usize>) -> Option<usize> {
        match self {
            Self::Horizon => horizon,
            Self::Nodes => Some(g.nodes.len()),
            Self::Edges => Some(g.edges.len()),
            Self::Feature(i) => g
                .nodes
                .iter()
                .try_fold(0usize, |s, x| s.checked_add(x[i].into())),
            Self::Constant => Some(0),
        }
    }

    pub(super) fn tree(self, nodes: &[Node], horizon: Option<usize>) -> Option<usize> {
        match self {
            Self::Horizon => horizon,
            Self::Nodes => Some(nodes.len()),
            Self::Edges => None,
            Self::Feature(i) => nodes.iter().try_fold(0usize, |s, x| {
                s.checked_add(usize::try_from(x.payload[i]).ok()?)
            }),
            Self::Constant => Some(0),
        }
    }
}

/// Scale the selected statistic and shift it by a signed offset, flooring
/// at zero. Positive overflow and overflow of the product are errors.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Length {
    pub source: Source,
    /// 1..=4, or zero for a constant.
    pub scale: usize,
    /// Magnitude at most i64::MAX. Nonnegative for constants.
    pub bias: i64,
}

impl Length {
    pub(super) fn valid(self, fields: usize, graph: bool) -> bool {
        if self.bias == i64::MIN {
            return false;
        }
        if self.source == Source::Constant {
            return self.scale == 0 && self.bias >= 0;
        }
        (1..=4).contains(&self.scale)
            && !matches!(self.source,Source::Feature(i) if i>=fields)
            && (graph || self.source != Source::Edges)
    }

    /// Apply the learned rule to an already extracted source value.
    pub fn apply(self, x: usize) -> Option<usize> {
        if !self.valid(usize::MAX, true) {
            return None;
        }
        let product = x.checked_mul(self.scale)?;
        let shift = usize::try_from(self.bias.unsigned_abs()).ok()?;
        if self.bias < 0 {
            Some(product.saturating_sub(shift))
        } else {
            product.checked_add(shift)
        }
    }
}

/// The first positive length fixes the bias for a given source and
/// scale. Every other observation, including zero lengths, must agree.
pub(super) fn learn(
    labels: &[Vec<Vec<u8>>],
    fields: usize,
    graph: bool,
    horizons: Option<&[usize]>,
    value: impl Fn(Source, usize) -> Option<usize>,
) -> Result<Option<Length>, String> {
    if horizons.is_some_and(|h| h.len() != labels.len()) {
        return Err("expected one horizon per input".into());
    }
    let fixed = |n: usize| Length {
        source: Source::Constant,
        scale: 0,
        bias: n as i64,
    };
    let Some(positive) = labels.iter().position(|ys| !ys.is_empty()) else {
        return Ok(Some(fixed(0)));
    };
    let n = labels[positive].len();
    if labels.iter().all(|ys| ys.len() == n) {
        return Ok(Some(fixed(n)));
    }
    let sources = horizons
        .map(|_| Source::Horizon)
        .into_iter()
        .chain([Source::Nodes])
        .chain(graph.then_some(Source::Edges))
        .chain((0..fields).map(Source::Feature));
    let mut best = None;
    let mut key = (u64::MAX, usize::MAX);
    let mut values = Vec::with_capacity(labels.len());
    'source: for source in sources {
        values.clear();
        for i in 0..labels.len() {
            let Some(x) = value(source, i) else {
                continue 'source;
            };
            values.push(x);
        }
        for scale in 1..=4 {
            let Some(base) = values[positive].checked_mul(scale) else {
                break;
            };
            let Ok(bias) = i64::try_from(n as i128 - base as i128) else {
                continue;
            };
            let candidate = Length {
                source,
                scale,
                bias,
            };
            let complexity = (bias.unsigned_abs(), scale);
            if complexity < key
                && values
                    .iter()
                    .zip(labels)
                    .all(|(&x, ys)| candidate.apply(x) == Some(ys.len()))
            {
                best = Some(candidate);
                key = complexity;
                if key == (0, 1) {
                    return Ok(best);
                }
            }
        }
    }
    Ok(best)
}
