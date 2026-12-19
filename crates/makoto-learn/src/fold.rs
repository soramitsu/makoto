//! A tree fold uses one shared integer model for every node. Training uses
//! teacher results on subtrees. Inference feeds back the model's own results.
use crate::{search, Architecture, Bounds, Config, Model, Sample};

/// Children are earlier indices in a postorder traversal. A forest can hold
/// several independent trees. Each row has the same payload and link arity.
#[derive(Clone, Debug)]
pub struct Node {
    pub payload: Vec<i64>,
    pub children: Vec<Option<usize>>,
}

impl Node {
    fn features(&self, results: &[i64], x: &mut Vec<i64>) -> Option<()> {
        x.clear();
        x.reserve(self.payload.len() + 2 * self.children.len());
        x.extend_from_slice(&self.payload);
        for child in &self.children {
            x.push(match child {
                Some(i) => *results.get(*i)?,
                None => 0,
            });
        }
        x.extend(self.children.iter().map(|c| i64::from(c.is_some())));
        Some(())
    }
}

/// Iterative evaluation requires one scalar per node and no depth-dependent
/// call stack. Missing links have value zero and a separate presence bit.
pub fn predict(nodes: &[Node], model: &Model, output: Bounds) -> Option<Vec<i64>> {
    let mut results = Vec::with_capacity(nodes.len());
    // Only the child predictions survive the current step. Reuse the
    // same feature buffer for leaves, internal nodes and successive roots.
    let mut x = Vec::new();
    for node in nodes {
        node.features(&results, &mut x)?;
        results.push(model.predict(&x, output)?);
    }
    Some(results)
}

#[derive(Debug)]
pub struct Rule {
    pub model: Model,
    pub architecture: Architecture,
    pub capacity: usize,
    pub predictions: Vec<i64>,
}

/// Learn local rules and recompute the entire forest. A small error in one
/// child can be amplified at each ancestor, so check the budget again after
/// propagation. At the output limits a clipped sum loses its magnitude.
/// Estimate a second affine rule using only the unclipped observations.
pub fn fit(
    nodes: &[Node],
    labels: &[i64],
    inputs: &[Bounds],
    output: Bounds,
    config: Config,
) -> Result<Vec<Rule>, String> {
    if nodes.is_empty() || nodes.len() != labels.len() || nodes.len() > 65536 {
        return Err("expected one label per tree node, up to 65536 nodes".into());
    }
    let mut rows = Vec::with_capacity(nodes.len());
    for (i, node) in nodes.iter().enumerate() {
        if node.payload.len() != nodes[0].payload.len()
            || node.children.len() != nodes[0].children.len()
        {
            return Err("inconsistent tree schema".into());
        }
        let mut x = Vec::new();
        node.features(&labels[..i], &mut x)
            .ok_or("children must precede their parent")?;
        rows.push(Sample { x, y: labels[i] });
    }
    let mut rules = vec![];
    let full = search(&rows, inputs, output, config)?;
    let mut proposals = vec![];
    if matches!(
        config.architecture,
        Architecture::Auto | Architecture::Affine
    ) {
        let interior: Vec<_> = rows
            .iter()
            .filter(|s| s.y > output.min && s.y < output.max)
            .cloned()
            .collect();
        if !interior.is_empty() && interior.len() < rows.len() {
            if let Some(model) = crate::regression::affine(&interior, output) {
                proposals.push((model, Architecture::Affine, 0));
            }
        }
    }
    for c in full.ranked {
        let trial = &full.trials[c.trial];
        proposals.push((c.model, trial.architecture, trial.capacity));
    }
    for (model, architecture, capacity) in proposals {
        if rules.iter().any(|r: &Rule| r.model == model) {
            continue;
        }
        let Some(predictions) = predict(nodes, &model, output) else {
            continue;
        };
        if predictions
            .iter()
            .zip(labels)
            .all(|(a, b)| a.abs_diff(*b) <= u64::from(config.max_error))
        {
            rules.push(Rule {
                model,
                architecture,
                capacity,
                predictions,
            });
        }
    }
    Ok(rules)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Linear, Objective};
    const BYTE: Bounds = Bounds { min: 0, max: 255 };
    const BIT: Bounds = Bounds { min: 0, max: 1 };
    fn node(x: i64, l: Option<usize>, r: Option<usize>) -> Node {
        Node {
            payload: vec![x],
            children: vec![l, r],
        }
    }
    fn config() -> Config {
        Config {
            architecture: Architecture::Affine,
            objective: Objective::Latency,
            max_error: 0,
        }
    }
    #[test]
    fn clipped_fold_extrapolates_to_unseen_depth_without_a_depth_feature() {
        let leaf = |x| node(x, None, None);
        let train = [
            leaf(4),
            leaf(13),
            leaf(7),
            node(2, Some(0), None),
            node(5, None, Some(1)),
            node(9, Some(1), None),
            node(18, None, Some(2)),
            node(3, Some(2), Some(0)),
            node(241, Some(1), Some(0)),
        ];
        let labels = [4, 13, 7, 6, 18, 22, 25, 14, 255];
        let rules = fit(
            &train,
            &labels,
            &[BYTE, BYTE, BYTE, BIT, BIT],
            BYTE,
            config(),
        )
        .unwrap();
        let mut chain = vec![leaf(0)];
        for i in 0..10000 {
            chain.push(node(1, Some(i), None));
        }
        let output = predict(&chain, &rules[0].model, BYTE).unwrap();
        for (depth, value) in output.iter().enumerate() {
            assert_eq!(*value, (depth as i64).min(255));
        }
    }
    #[test]
    fn rejects_forward_links_and_uses_predictions_instead_of_labels() {
        let m = Model::Affine {
            linear: Linear {
                bias: 0,
                weights: vec![1, 2, 0, 0, 0],
            },
            divisor: 1,
        };
        let invalid = [node(0, Some(0), None)];
        assert!(predict(&invalid, &m, BYTE).is_none());
        assert!(fit(
            &invalid,
            &[0],
            &[BYTE, BYTE, BYTE, BIT, BIT],
            BYTE,
            config()
        )
        .is_err());
        let chain = [
            node(1, None, None),
            node(0, Some(0), None),
            node(0, Some(1), None),
        ];
        assert_eq!(predict(&chain, &m, BYTE).unwrap(), [1, 2, 4]);
    }
}
