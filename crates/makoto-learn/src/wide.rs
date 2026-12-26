//! Exact architecture selection on anonymous unsigned records. The numeric
//! search sees training-selected scalar features. The binary search retains
//! every input bit. Neither search needs field names or a teacher expression.
mod numeric;

use crate::{bit_tree, general, Bounds, Objective, Score};

#[derive(Debug)]
pub enum Model {
    Numeric {
        model: crate::Model,
        columns: Vec<usize>,
        inputs: Vec<Bounds>,
        output: Bounds,
    },
    BitTree(bit_tree::Forest),
    Graph(crate::discover::Graph),
    Expansion(crate::representation::Model),
    Program(crate::induction::Program),
    Memory(crate::memory::Model),
}

impl Model {
    pub fn predict(&self, row: &[u64]) -> Option<u64> {
        match self {
            Self::BitTree(forest) => forest.predict(row),
            Self::Graph(g) => g.predict(row),
            Self::Expansion(m) => m.predict(row),
            Self::Program(m) => m.predict(row),
            Self::Memory(m) => m.predict(row),
            Self::Numeric {
                model,
                columns,
                output,
                ..
            } => {
                let values = columns
                    .iter()
                    .map(|&i| i64::try_from(*row.get(i)?).ok())
                    .collect::<Option<Vec<_>>>()?;
                model.predict(&values, *output)?.try_into().ok()
            }
        }
    }
}

/// Whole-result scores. For u64 outputs even two errors can overflow a
/// u64 sum, so compare worst error and exact counts directly.
#[derive(Clone, Copy, Debug, Default)]
pub struct Metrics {
    pub exact: usize,
    pub max_error: u64,
}

impl From<Score> for Metrics {
    fn from(s: Score) -> Self {
        Self {
            exact: s.exact,
            max_error: s.max_error,
        }
    }
}

#[derive(Debug)]
pub struct Trial {
    pub family: &'static str,
    pub capacity: Option<usize>,
    pub depth_limit: Option<usize>,
    pub refit_rows: usize,
    pub validation: Option<Metrics>,
    pub score: Option<Metrics>,
    pub cost: Option<usize>,
    pub size: Option<usize>,
    pub rejection: Option<String>,
}

#[derive(Debug)]
pub struct Report {
    pub training_rows: usize,
    pub validation_rows: usize,
    pub numeric_columns: Vec<usize>,
    pub trials: Vec<Trial>,
    pub selected: usize,
}

fn splits(t: &bit_tree::Tree) -> usize {
    match t {
        bit_tree::Tree::Leaf(_) => 0,
        bit_tree::Tree::Split { low, high, .. } => 1 + splits(low) + splits(high),
    }
}

/// Compare exact refits by predictive accuracy before refitting, then by
/// static complexity. No subsequent verification examples enter selection.
pub fn search(
    rows: &[Vec<u64>],
    widths: &[u32],
    outputs: &[u64],
    output_width: u32,
    objective: Objective,
) -> Result<(Model, Report), String> {
    bit_tree::check(rows, widths, outputs, output_width)?;
    if rows.len() < 2
        || !matches!(output_width, 8 | 16 | 32 | 64)
        || widths.iter().any(|w| !matches!(w, 1 | 8 | 16 | 32 | 64))
    {
        return Err("wide search needs at least two rows and Makoto unsigned widths".into());
    }
    let (indices, split) = general::partition(rows.len());
    let (train, valid) = indices[..indices.len().min(4096)].split_at(split);
    let mut trials = Vec::new();
    let mut candidates = Vec::new();
    let mut numeric_columns = vec![];
    if let Some((columns, result)) =
        numeric::search(rows, widths, outputs, output_width, objective, train)?
    {
        numeric_columns = columns;
        for t in result.trials {
            trials.push(Trial {
                family: t.architecture.name(),
                capacity: Some(t.capacity),
                depth_limit: t.depth_limit,
                refit_rows: t.refit_rows,
                validation: t.validation.map(Into::into),
                score: t.score.map(Into::into),
                cost: t.cost,
                size: t.size,
                rejection: t.rejection.map(str::to_owned),
            });
        }
        for c in result.ranked {
            candidates.push((
                c.trial,
                Model::Numeric {
                    model: c.model,
                    columns: numeric_columns.clone(),
                    inputs: numeric_columns
                        .iter()
                        .map(|&j| numeric::bounds(widths[j]))
                        .collect(),
                    output: numeric::bounds(output_width),
                },
            ));
        }
    }

    let fit = |subset: &[usize]| bit_tree::fit_checked(rows, widths, outputs, output_width, subset);
    let measure = |forest: &bit_tree::Forest, subset: &[usize]| {
        let mut metrics = Metrics::default();
        for &i in subset {
            let err = outputs[i].abs_diff(forest.predict(&rows[i])?);
            metrics.exact += usize::from(err == 0);
            metrics.max_error = metrics.max_error.max(err);
        }
        Some(metrics)
    };
    let mut bits = Trial {
        family: "bit-tree",
        capacity: None,
        depth_limit: None,
        refit_rows: rows.len(),
        validation: fit(train).ok().and_then(|m| measure(&m, valid)),
        score: None,
        cost: None,
        size: None,
        rejection: None,
    };
    match fit(&indices) {
        Ok(forest) => {
            let names: Vec<_> = (0..widths.len()).map(|j| format!("x{j}")).collect();
            bits.size = Some(forest.expression(&names, widths)?.len());
            bits.cost = Some(forest.trees.iter().map(splits).sum());
            bits.score = measure(&forest, &indices);
            if bits.score.is_some_and(|s| s.exact == rows.len()) {
                candidates.push((trials.len(), Model::BitTree(forest)));
            } else {
                bits.rejection = Some("error budget".into());
            }
        }
        Err(reason) => bits.rejection = Some(reason),
    }
    trials.push(bits);
    let (selected, model) = candidates
        .into_iter()
        .min_by_key(|(i, _)| {
            let t = &trials[*i];
            let v = t.validation;
            let cost = t.cost.unwrap_or(usize::MAX);
            let size = t.size.unwrap_or(usize::MAX);
            let complexity = if objective == Objective::Size {
                (size, cost)
            } else {
                (cost, size)
            };
            (
                valid.len() - v.map_or(0, |s| s.exact),
                v.map_or(u64::MAX, |s| s.max_error),
                complexity,
                *i,
            )
        })
        .ok_or_else(|| {
            format!(
                "no exact wide-record model: {}",
                trials
                    .last()
                    .unwrap()
                    .rejection
                    .as_deref()
                    .unwrap_or("error budget")
            )
        })?;
    Ok((
        model,
        Report {
            training_rows: split,
            validation_rows: valid.len(),
            numeric_columns,
            trials,
            selected,
        },
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn same_inputs_choose_distinct_families_from_labels() {
        let rows: Vec<_> = (0..256u64)
            .map(|x| {
                let mut row = vec![0; 24];
                row[19] = x;
                row
            })
            .collect();
        for (labels, expected) in [
            (vec![13; 256], "constant"),
            ((0..256).collect(), "affine"),
            (
                (0..256u64).map(|x| x.reverse_bits() >> 56).collect(),
                "bit-tree",
            ),
        ] {
            let (model, report) = search(&rows, &[8; 24], &labels, 8, Objective::Latency).unwrap();
            let t = &report.trials[report.selected];
            assert_eq!(t.family, expected);
            assert_eq!(t.validation.unwrap().exact, report.validation_rows);
            assert!(report.trials.iter().any(|t| t.family == "bit-tree"));
            assert!(report.trials.iter().any(|t| t.family == "tree"));
            for (row, &y) in rows.iter().zip(&labels) {
                assert_eq!(model.predict(row), Some(y));
            }
        }
    }

    #[test]
    fn numeric_ensembles_keep_their_limits_in_wide_search() {
        let rows: Vec<Vec<u64>> = (0..256u64)
            .map(|i| (0..4).map(|j| (i >> (2 * j)) & 3).collect())
            .collect();
        let labels: Vec<_> = rows
            .iter()
            .map(|xs| xs.iter().filter(|&&x| x >= 2).count() as u64)
            .collect();
        let (_, report) = search(&rows, &[8; 4], &labels, 8, Objective::Size).unwrap();
        assert!(report.trials.iter().all(|t| t.refit_rows == rows.len()));
        for depth in [1, 2] {
            assert!(report.trials.iter().any(|t| t.family == "boosted"
                && t.depth_limit == Some(depth)
                && t.capacity == Some(8)));
        }
    }

    #[test]
    fn unsupported_numeric_width_and_malformed_observations() {
        let rows = vec![vec![0], vec![u64::MAX]];
        let (_, report) = search(&rows, &[64], &[0, u64::MAX], 64, Objective::Accuracy).unwrap();
        assert!(report.numeric_columns.is_empty());
        assert_eq!(report.trials[report.selected].family, "bit-tree");
        assert!(search(&rows, &[8], &[0, 1], 8, Objective::Size).is_err());
        assert!(search(&[vec![0], vec![0]], &[8], &[0, 1], 8, Objective::Size).is_err());
    }
}
