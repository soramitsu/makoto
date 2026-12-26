//! Scalar-output architecture search. The driver fits each result field independently.
use crate::{regression, tree, Tree};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bounds {
    pub min: i64,
    pub max: i64,
}

impl Bounds {
    fn contains(self, value: i64) -> bool {
        (self.min..=self.max).contains(&value)
    }
    fn supported(self) -> bool {
        self.min <= self.max && self.min >= i32::MIN as i64 && self.max <= u32::MAX as i64
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sample {
    pub x: Vec<i64>,
    pub y: i64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Linear {
    pub bias: i64,
    pub weights: Vec<i64>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Model {
    Constant(i64),
    Affine {
        linear: Linear,
        divisor: i64,
    },
    /// A skip connection and a weighted sum of rectified affine functions.
    Relu {
        linear: Linear,
        hidden: Vec<(Linear, i64)>,
        divisor: i64,
    },
    /// Rectified hidden layers with skip connections. Each unit consumes
    /// the inputs followed by all earlier layers in layer-major order.
    /// The affine readout consumes that vector including the last layer.
    Deep {
        layers: Vec<Vec<Linear>>,
        readout: Linear,
        divisor: i64,
    },
    Tree(Tree),
    /// Sum signed corrections in order. Only the final result is saturated.
    Boosted {
        bias: i64,
        trees: Vec<Tree>,
    },
    Conic(crate::conic::Cut),
    Radial(crate::radial::Cut),
    /// Learn a decision tree in integer coordinates derived from the inputs.
    Geometry {
        coordinates: Vec<crate::oblique::Coordinate>,
        tree: Tree,
    },
}

impl Linear {
    pub(crate) fn value(&self, row: &[i64]) -> Option<i64> {
        if row.len() != self.weights.len() {
            return None;
        }
        self.weights
            .iter()
            .zip(row)
            .try_fold(self.bias, |s, (w, x)| s.checked_add(w.checked_mul(*x)?))
    }
}

impl Model {
    /// Checked integer arithmetic, truncating division and final saturation.
    pub fn predict(&self, row: &[i64], output: Bounds) -> Option<i64> {
        if output.min > output.max {
            return None;
        }
        let raw = match self {
            Self::Constant(c) => *c,
            Self::Tree(tree) => tree.predict(row)?,
            Self::Boosted { bias, trees } => trees
                .iter()
                .try_fold(*bias, |sum, t| sum.checked_add(t.predict(row)?))?,
            Self::Conic(cut) => cut.predict(row)?,
            Self::Radial(cut) => cut.predict(row)?,
            Self::Geometry { coordinates, tree } => {
                tree.evaluate(|i| coordinates.get(i)?.value(row))?
            }
            Self::Affine { linear, divisor } if *divisor > 0 => linear.value(row)? / divisor,
            Self::Relu {
                linear,
                hidden,
                divisor,
            } if *divisor > 0 => {
                let mut total = linear.value(row)?;
                for (unit, weight) in hidden {
                    total = total.checked_add(unit.value(row)?.max(0).checked_mul(*weight)?)?;
                }
                total / divisor
            }
            Self::Deep {
                layers,
                readout,
                divisor,
            } if *divisor > 0 && layers.len() >= 2 => {
                let mut values = row.to_vec();
                for layer in layers {
                    if layer.is_empty() {
                        return None;
                    }
                    let start = values.len();
                    for unit in layer {
                        let value = unit.value(&values[..start])?.max(0);
                        values.push(value);
                    }
                }
                readout.value(&values)? / divisor
            }
            _ => return None,
        };
        Some(raw.clamp(output.min, output.max))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Architecture {
    Auto,
    Constant,
    Affine,
    /// Compare greedy regression trees and the error-bounded fit.
    Tree,
    /// Only search for trees fitted directly to the maximum error.
    ErrorTree,
    /// Stagewise residual fitting with stumps or depth-two trees.
    Boosted,
    Relu,
    Deep,
    Scale,
    Geometry,
    Conic,
    Radial,
}
impl Architecture {
    pub fn name(self) -> &'static str {
        match self {
            Self::Auto => "auto",
            Self::Constant => "constant",
            Self::Affine => "affine",
            Self::Tree => "tree",
            Self::ErrorTree => "error-tree",
            Self::Boosted => "boosted",
            Self::Relu => "relu",
            Self::Deep => "deep",
            Self::Scale => "scale",
            Self::Geometry => "geometry",
            Self::Conic => "conic",
            Self::Radial => "radial",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Objective {
    Latency,
    Accuracy,
    Size,
}
impl Objective {
    pub fn name(self) -> &'static str {
        match self {
            Self::Latency => "latency",
            Self::Accuracy => "accuracy",
            Self::Size => "size",
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Config {
    pub architecture: Architecture,
    pub objective: Objective,
    pub max_error: u32,
}

#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct Score {
    pub max_error: u64,
    pub total_error: u64,
    pub exact: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Trial {
    pub architecture: Architecture,
    /// Width, depth or tree count limit. ErrorTree reports actual fitted depth.
    pub capacity: usize,
    /// Maximum depth of each tree in a boosted trial.
    pub depth_limit: Option<usize>,
    /// Rows used for this final fit. ErrorTree uses all observations.
    pub refit_rows: usize,
    /// Error on rows excluded from the first fit, before the final refit.
    pub validation: Option<Score>,
    /// Error of the final integer model on all supplied observations.
    pub score: Option<Score>,
    pub cost: Option<usize>,
    pub size: Option<usize>,
    pub rejection: Option<&'static str>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Candidate {
    pub trial: usize,
    pub model: Model,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Search {
    pub training_rows: usize,
    pub validation_rows: usize,
    /// Default refit size. For mixed searches see each trial's refit_rows.
    pub refit_rows: usize,
    pub trials: Vec<Trial>,
    /// Distinct feasible proposals, best first.
    pub ranked: Vec<Candidate>,
}

fn score(model: &Model, rows: &[Sample], output: Bounds) -> Option<Score> {
    let mut stats = Score::default();
    for row in rows {
        let error = row.y.abs_diff(model.predict(&row.x, output)?);
        stats.max_error = stats.max_error.max(error);
        stats.total_error += error;
        stats.exact += usize::from(error == 0);
    }
    Some(stats)
}

const DEPTHS: &[usize] = &[1, 2, 3, 4, 6, 8];
const WIDTHS: &[usize] = &[1, 2, 4, 8];
const TREE_COUNTS: &[usize] = &[2, 4, 8];

fn fit(
    rows: &[Sample],
    inputs: &[Bounds],
    output: Bounds,
    config: Config,
) -> Vec<(Architecture, usize, Option<Model>)> {
    use Architecture::*;
    let mut models = Vec::new();
    let wants = |kind| config.architecture == Auto || config.architecture == kind;
    if wants(Constant) {
        let low = rows.iter().map(|s| s.y).min().unwrap();
        let high = rows.iter().map(|s| s.y).max().unwrap();
        models.push((Constant, 0, Some(Model::Constant(low + (high - low) / 2))));
    }
    if wants(Scale)
        && inputs == [Bounds { min: 0, max: 65535 }]
        && output == (Bounds { min: 0, max: 255 })
    {
        let pairs: Vec<_> = rows.iter().map(|s| (s.x[0] as u16, s.y as u8)).collect();
        let m = crate::fit_scale(&pairs, config.max_error.min(255) as u8)
            .ok()
            .map(|d| Model::Affine {
                linear: Linear {
                    bias: 0,
                    weights: vec![1],
                },
                divisor: d.into(),
            });
        models.push((Scale, 0, m));
    }
    if wants(Affine) {
        models.push((Affine, 0, regression::affine(rows, output)));
    }
    if wants(Tree) {
        let path = tree::path(rows, DEPTHS);
        for (&depth, m) in DEPTHS.iter().zip(path) {
            models.push((Tree, depth, Some(Model::Tree(m))));
        }
    }
    // Opt in explicitly. Keep ordinary auto searches and their costs stable.
    if config.architecture == Conic {
        models.push((Conic, 2, crate::conic::fit(rows, inputs)));
    }
    if config.architecture == Radial {
        let model = crate::radial::fit(rows, inputs);
        let capacity = match &model {
            Some(Model::Radial(cut)) => cut.thresholds.len(),
            _ => 0,
        };
        models.push((Radial, capacity, model));
    }
    if config.architecture == Geometry {
        let path = crate::oblique::path(rows, DEPTHS);
        for (&depth, model) in DEPTHS.iter().zip(path) {
            models.push((Geometry, depth, Some(model)));
        }
    }
    if wants(Relu) {
        let path = regression::relu_path(rows, output, WIDTHS);
        for &width in WIDTHS {
            let model = path
                .iter()
                .find(|(w, _)| *w == width)
                .map(|(_, m)| m.clone());
            models.push((Relu, width, model));
        }
    }
    if wants(Deep) {
        for (i, model) in regression::deep::path(rows, inputs, output)
            .into_iter()
            .enumerate()
        {
            models.push((Deep, i + 2, model));
        }
    }
    models
}

/// Reproducible permutation used for training and validation partitions.
fn shuffle(rows: &mut [usize]) {
    let mut seed = 0x7261_6e6b_7365_6564u64;
    for i in (1..rows.len()).rev() {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        rows.swap(i, (seed % (i as u64 + 1)) as usize);
    }
}

/// Use the same initial training indices for feature screening and fitting.
pub(crate) fn partition(count: usize) -> (Vec<usize>, usize) {
    let mut indices: Vec<_> = (0..count).collect();
    shuffle(&mut indices);
    let n = count.min(4096);
    (indices, n - n.div_ceil(5).min(n - 1))
}

/// Fit on a bounded, shuffled partition. Compare pre-refit errors on a disjoint
/// validation set. Refit with those rows included, then enforce the error
/// budget over every supplied row. Unobserved inputs have no error guarantee.
pub fn search(
    rows: &[Sample],
    inputs: &[Bounds],
    output: Bounds,
    config: Config,
) -> Result<Search, String> {
    search_with_projections(rows, inputs, output, config, false)
}

pub(crate) fn search_with_projections(
    rows: &[Sample],
    inputs: &[Bounds],
    output: Bounds,
    config: Config,
    ordered: bool,
) -> Result<Search, String> {
    if !(1..=65536).contains(&rows.len())
        || !(1..=16).contains(&inputs.len())
        || !output.supported()
        || !inputs.iter().all(|b| b.supported())
        || rows.iter().any(|row| {
            row.x.len() != inputs.len()
                || !output.contains(row.y)
                || row.x.iter().zip(inputs).any(|(&x, b)| !b.contains(x))
        })
    {
        return Err("expected 1..=65536 bounded observations with 1..=16 integer features".into());
    }
    if config.architecture == Architecture::Conic {
        crate::conic::domain(inputs)?;
    }
    if config.architecture == Architecture::Radial {
        crate::radial::domain(inputs)?;
    }
    let (indices, split) = partition(rows.len());
    // A single boundary point can determine an exact radial cutoff.
    // Keep the training split bounded but include every row in that refit.
    let limit = if config.architecture == Architecture::Radial {
        rows.len()
    } else {
        4096
    };
    let subset: Vec<_> = indices
        .iter()
        .take(limit)
        .map(|&i| rows[i].clone())
        .collect();
    let n = subset.len().min(4096);
    let (train, valid) = subset[..n].split_at(split);
    // Explicit interval searches need every observed boundary on refit.
    let refit = if matches!(
        config.architecture,
        Architecture::Scale | Architecture::ErrorTree
    ) {
        rows
    } else {
        &subset
    };
    let mut result = Search {
        training_rows: split,
        validation_rows: valid.len(),
        refit_rows: refit.len(),
        trials: vec![],
        ranked: vec![],
    };
    let labels: Vec<String> = (0..inputs.len()).map(|i| format!("x{i}")).collect();
    let mut initial = fit(train, inputs, output, config);
    let mut final_models = fit(refit, inputs, output, config);
    if ordered
        && matches!(
            config.architecture,
            Architecture::Auto | Architecture::Affine
        )
    {
        // Choose a fold on the training split independently of final refitting.
        let direct = |data: &[Sample]| (Architecture::Affine, 0, crate::ordered::projection(data));
        initial.push(direct(train));
        final_models.push(direct(refit));
    }
    if matches!(
        config.architecture,
        Architecture::Auto | Architecture::Tree | Architecture::ErrorTree
    ) {
        // Even one omitted label can change the feasible intervals. Keep the
        // same validation split, then use all observations for this fit only.
        let bounded = |data: &[Sample]| {
            let model = tree::bounded(data, config.max_error);
            let depth = model.as_ref().map_or(0, Tree::depth);
            (Architecture::ErrorTree, depth, model.map(Model::Tree))
        };
        initial.push(bounded(train));
        final_models.push(bounded(rows));
    }
    if final_models.is_empty() && config.architecture == Architecture::Scale {
        return Err("scale requires a u16 input and u8 output".into());
    }
    let mut proposals: Vec<_> = initial
        .into_iter()
        .zip(final_models)
        .map(|((_, _, before), (family, capacity, model))| (family, capacity, None, before, model))
        .collect();
    // A sum on one axis is another interval partition. In auto mode the
    // scalar interval fitter already searches that case directly.
    let auto = config.architecture == Architecture::Auto;
    if config.architecture == Architecture::Boosted || (auto && inputs.len() > 1) {
        for depth in [1, 2] {
            let path = |data: &[Sample]| crate::boosted::path(data, depth, TREE_COUNTS);
            for ((&limit, before), model) in TREE_COUNTS.iter().zip(path(train)).zip(path(refit)) {
                // Auto already tries individual trees and a constant.
                if auto && matches!(&model, Some(Model::Boosted { trees, .. }) if trees.len() < 2) {
                    continue;
                }
                proposals.push((Architecture::Boosted, limit, Some(depth), before, model));
            }
        }
    }
    for (architecture, capacity, depth_limit, before, model) in proposals {
        let validation = before
            .filter(|_| !valid.is_empty())
            .and_then(|m| score(&m, valid, output));
        let mut trial = Trial {
            architecture,
            capacity,
            depth_limit,
            refit_rows: if architecture == Architecture::ErrorTree {
                rows.len()
            } else {
                refit.len()
            },
            validation,
            score: None,
            cost: None,
            size: None,
            rejection: None,
        };
        if let Some(model) = model {
            if let Some(code) = model.emit(&labels, inputs, output, "v") {
                trial.cost = Some(code.cost);
                trial.size = Some(code.statements.len() + code.value.len());
                let metrics =
                    score(&model, rows, output).ok_or("invalid arithmetic in candidate")?;
                trial.score = Some(metrics);
                if metrics.max_error > config.max_error.into() {
                    trial.rejection = Some("error budget");
                } else if result.ranked.iter().any(|c| c.model == model) {
                    trial.rejection = Some("duplicate model");
                } else {
                    result.ranked.push(Candidate {
                        trial: result.trials.len(),
                        model,
                    });
                }
            } else {
                trial.rejection = Some("unsafe arithmetic");
            }
        } else {
            trial.rejection = Some("no fit");
        }
        result.trials.push(trial);
    }
    result.ranked.sort_by_key(|c| {
        let t = &result.trials[c.trial];
        let s = t.score.unwrap();
        let cost = t.cost.unwrap() as u64;
        let size = t.size.unwrap() as u64;
        let validation = t.validation.map_or(u64::MAX, |v| v.total_error);
        match config.objective {
            Objective::Latency => [cost, validation, s.max_error, s.total_error, size],
            Objective::Size => [size, validation, s.max_error, s.total_error, cost],
            Objective::Accuracy => [s.max_error, s.total_error, validation, cost, size],
        }
    });
    Ok(result)
}
