//! Order-sensitive features for a scalar slice or vector. These reductions
//! have constant state and return counts bounded by the input length.
//! Append [`summarize`] to the ordinary input columns in [`FOLDS`] order.
use crate::{Bounds, Config, Linear, Model, Sample, Search};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fold {
    Rises,
    Drops,
    Changes,
    EqualPairs,
    NondecreasingPairs,
    NonincreasingPairs,
    NonzeroRuns,
    LongestNonzero,
    LongestEqual,
}

use Fold::*;

pub const FOLDS: [Fold; 9] = [
    Rises,
    Drops,
    Changes,
    EqualPairs,
    NondecreasingPairs,
    NonincreasingPairs,
    NonzeroRuns,
    LongestNonzero,
    LongestEqual,
];

impl Fold {
    pub fn name(self) -> &'static str {
        match self {
            Rises => "rises",
            Drops => "drops",
            Changes => "changes",
            EqualPairs => "equal_pairs",
            NondecreasingPairs => "nondecreasing_pairs",
            NonincreasingPairs => "nonincreasing_pairs",
            NonzeroRuns => "nonzero_runs",
            LongestNonzero => "longest_nonzero",
            LongestEqual => "longest_equal",
        }
    }
}

/// A pair is (previous, current). Runs include the first element when it
/// qualifies. An empty input returns zero for every fold.
pub fn summarize(xs: &[i64]) -> [i64; FOLDS.len()] {
    let mut previous = None;
    let (mut rises, mut drops, mut equal) = (0, 0, 0);
    let (mut runs, mut nonzero, mut same) = (0, 0, 0);
    let (mut longest_nonzero, mut longest_equal) = (0, 0);
    for &x in xs {
        if let Some(p) = previous {
            rises += i64::from(p < x);
            drops += i64::from(p > x);
            equal += i64::from(p == x);
        }
        if x == 0 {
            nonzero = 0;
        } else {
            runs += i64::from(nonzero == 0);
            nonzero += 1;
            longest_nonzero = longest_nonzero.max(nonzero);
        }
        same = if previous == Some(x) { same + 1 } else { 1 };
        longest_equal = longest_equal.max(same);
        previous = Some(x);
    }
    FOLDS.map(|f| match f {
        Rises => rises,
        Drops => drops,
        Changes => rises + drops,
        EqualPairs => equal,
        NondecreasingPairs => rises + equal,
        NonincreasingPairs => drops + equal,
        NonzeroRuns => runs,
        LongestNonzero => longest_nonzero,
        LongestEqual => longest_equal,
    })
}

/// Run the ordinary scalar search with an extra single-column readout
/// for affine and automatic fits. On binary inputs, for instance, drops
/// can also be written as rises + first - last. Test the simpler fold
/// independently before relying on linear relationships between columns.
pub fn search(
    rows: &[Sample],
    inputs: &[Bounds],
    output: Bounds,
    config: Config,
) -> Result<Search, String> {
    crate::general::search_with_projections(rows, inputs, output, config, true)
}

pub(crate) fn projection(rows: &[Sample]) -> Option<Model> {
    let width = rows.first()?.x.len();
    let index = (0..width).find(|&i| rows.iter().all(|s| s.x[i] == s.y))?;
    let mut weights = vec![0; width];
    weights[index] = 1;
    Some(Model::Affine {
        linear: Linear { weights, bias: 0 },
        divisor: 1,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Architecture, Objective};

    #[test]
    fn empty_singleton_signed_and_repeated_values() {
        assert_eq!(summarize(&[]), [0; 9]);
        assert_eq!(summarize(&[0]), [0, 0, 0, 0, 0, 0, 0, 0, 1]);
        assert_eq!(summarize(&[-2]), [0, 0, 0, 0, 0, 0, 1, 1, 1]);
        assert_eq!(
            summarize(&[0, 0, -1, 2, 2, 0, -3]),
            [1, 3, 4, 2, 3, 5, 2, 3, 2]
        );
        assert_eq!(
            summarize(&[i64::MAX, i64::MIN]),
            [0, 1, 1, 0, 0, 1, 1, 2, 1]
        );
    }

    #[test]
    fn short_binary_traces_learn_rules_for_longer_inputs() {
        let traces = |n: usize| {
            (0..1 << n).map(move |bits| {
                let xs: Vec<i64> = (0..n).map(|k| (bits >> k) & 1).collect();
                summarize(&xs)
            })
        };
        let bounds = Bounds { min: 0, max: 4096 };
        let config = Config {
            architecture: Architecture::Auto,
            objective: Objective::Latency,
            max_error: 0,
        };
        for (j, fold) in FOLDS.iter().enumerate() {
            let rows: Vec<_> = (0..=3)
                .flat_map(traces)
                .map(|x| Sample {
                    x: x.to_vec(),
                    y: x[j],
                })
                .collect();
            let result = search(&rows, &[bounds; FOLDS.len()], bounds, config).unwrap();
            for x in traces(8) {
                assert_eq!(
                    result.ranked[0].model.predict(&x, bounds),
                    Some(x[j]),
                    "{fold:?} {x:?}"
                );
            }
        }
    }
}
