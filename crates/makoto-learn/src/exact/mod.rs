//! Fit integer functions of any magnitude without leaving exact arithmetic.
//!
//! Observations, coefficients, thresholds, predictions and errors are all
//! [`BigInt`]. A model computes `numerator / divisor`, rounding toward zero
//! like Makoto's executable `/`. No value passes through a float or a machine
//! word, so an offset near `2^4096` is as precise as one near zero.
//!
//! A score describes the supplied observations only. Rendering, clamping to
//! the result type, contracts and proofs belong to the caller.

mod algebra;
mod compact;
mod minimax;
mod pieces;
mod refine;
mod sample;
#[cfg(test)]
mod tests;

pub use refine::{refine, Refinement};
pub use sample::{stencil, Axis, Sampler};

use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};

/// Exponents of each input. The constant term is kept separately.
pub type Monomial = Vec<u8>;

/// `(sum of coefficient * monomial + constant) / divisor`, truncated toward zero.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Formula {
    /// Distinct nonconstant monomials with nonzero coefficients.
    pub terms: Vec<(Monomial, BigInt)>,
    pub constant: BigInt,
    /// Always positive.
    pub divisor: BigInt,
}

/// Rows with `weights . x < limit` take the first branch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cut {
    pub weights: Vec<BigInt>,
    pub limit: BigInt,
    /// Largest observed value below the cut and smallest one above. Any limit
    /// in `(low, high]` separates the observations equally well.
    pub gap: (BigInt, BigInt),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Model {
    Leaf(Formula),
    Split {
        cut: Cut,
        below: Box<Model>,
        above: Box<Model>,
    },
}

/// The values a result type can hold. Predictions are clamped to it.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Range {
    pub min: Option<BigInt>,
    pub max: Option<BigInt>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Family {
    Auto,
    Constant,
    Affine,
    Polynomial,
    Piecewise,
    /// One constant per observed cell. This memorizes the table.
    Table,
}

impl Family {
    pub fn name(self) -> &'static str {
        match self {
            Self::Auto => "auto",
            Self::Constant => "constant",
            Self::Affine => "affine",
            Self::Polynomial => "polynomial",
            Self::Piecewise => "piecewise",
            Self::Table => "table",
        }
    }
}

#[derive(Clone, Debug)]
pub struct Config {
    /// Largest permitted absolute error on each observation.
    pub max_error: BigInt,
    pub family: Family,
    /// Prefer the lowest error to the smallest model within the budget.
    pub accurate: bool,
    pub range: Range,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Score {
    pub exact: usize,
    pub max_error: BigInt,
    pub total_error: BigInt,
}

#[derive(Clone, Debug)]
pub struct Candidate {
    pub family: Family,
    pub model: Model,
    pub score: Score,
    /// Bits in the constants plus a fixed charge for each operation.
    pub size: u64,
}

#[derive(Debug, Default)]
pub struct Search {
    /// Preferred first. Models outside the error budget come last, in
    /// increasing order of error, so that a caller can report the best one.
    pub candidates: Vec<Candidate>,
    /// Observations no discovered piece explains. Labels near these inputs
    /// are the most useful addition to the training set.
    pub unexplained: Vec<usize>,
}

pub const MAX_INPUTS: usize = 16;
pub const MAX_LEAVES: usize = 32;
pub const MAX_TABLE: usize = 64;

fn cost(n: &BigInt) -> u64 {
    n.bits() + 1
}

impl Formula {
    pub fn constant(value: BigInt) -> Self {
        Self {
            terms: Vec::new(),
            constant: value,
            divisor: BigInt::one(),
        }
    }

    /// The exact dividend before rounding.
    pub fn numerator(&self, x: &[BigInt]) -> BigInt {
        self.terms
            .iter()
            .fold(self.constant.clone(), |sum, (powers, c)| {
                sum + c * power(powers, x)
            })
    }

    pub fn predict(&self, x: &[BigInt]) -> BigInt {
        let n = self.numerator(x);
        if self.divisor.is_one() {
            n
        } else {
            n / &self.divisor
        }
    }

    pub fn degree(&self) -> u32 {
        self.terms
            .iter()
            .map(|(p, _)| p.iter().map(|&e| u32::from(e)).sum())
            .max()
            .unwrap_or(0)
    }

    pub fn size(&self) -> u64 {
        let terms: u64 = self
            .terms
            .iter()
            .map(|(p, c)| cost(c) + 8 * p.iter().map(|&e| u64::from(e)).sum::<u64>())
            .sum();
        let division = if self.divisor.is_one() {
            0
        } else {
            cost(&self.divisor) + 16
        };
        terms + cost(&self.constant) + division
    }
}

impl Cut {
    pub fn value(&self, x: &[BigInt]) -> BigInt {
        dot(&self.weights, x)
    }

    pub fn below(&self, x: &[BigInt]) -> bool {
        self.value(x) < self.limit
    }
}

impl Model {
    pub fn leaf(&self, x: &[BigInt]) -> &Formula {
        let mut node = self;
        loop {
            match node {
                Self::Leaf(f) => return f,
                Self::Split { cut, below, above } => {
                    node = if cut.below(x) { below } else { above };
                }
            }
        }
    }

    pub fn predict(&self, x: &[BigInt]) -> BigInt {
        self.leaf(x).predict(x)
    }

    pub fn leaves(&self) -> Vec<&Formula> {
        match self {
            Self::Leaf(f) => vec![f],
            Self::Split { below, above, .. } => {
                let mut all = below.leaves();
                all.extend(above.leaves());
                all
            }
        }
    }

    pub fn size(&self) -> u64 {
        match self {
            Self::Leaf(f) => f.size(),
            Self::Split { cut, below, above } => {
                16 + cost(&cut.limit)
                    + cut
                        .weights
                        .iter()
                        .filter(|w| !w.is_zero())
                        .map(|w| cost(w) + 8)
                        .sum::<u64>()
                    + below.size()
                    + above.size()
            }
        }
    }
}

impl Range {
    pub fn clamp(&self, mut n: BigInt) -> BigInt {
        if let Some(lo) = &self.min {
            if n < *lo {
                n.clone_from(lo);
            }
        }
        if let Some(hi) = &self.max {
            if n > *hi {
                n.clone_from(hi);
            }
        }
        n
    }

    pub fn contains(&self, n: &BigInt) -> bool {
        self.min.as_ref().is_none_or(|lo| lo <= n) && self.max.as_ref().is_none_or(|hi| n <= hi)
    }
}

/// Exact error statistics of a model after clamping.
pub fn score(model: &Model, range: &Range, rows: &[Vec<BigInt>], labels: &[BigInt]) -> Score {
    let mut result = Score {
        exact: 0,
        max_error: BigInt::zero(),
        total_error: BigInt::zero(),
    };
    for (x, y) in rows.iter().zip(labels) {
        let error = (range.clamp(model.predict(x)) - y).abs();
        if error.is_zero() {
            result.exact += 1;
        }
        result.total_error += &error;
        if error > result.max_error {
            result.max_error = error;
        }
    }
    result
}

fn dot(a: &[BigInt], b: &[BigInt]) -> BigInt {
    a.iter()
        .zip(b)
        .filter(|(w, _)| !w.is_zero())
        .fold(BigInt::zero(), |sum, (w, x)| sum + w * x)
}

fn power(exponents: &[u8], x: &[BigInt]) -> BigInt {
    exponents
        .iter()
        .zip(x)
        .filter(|(&e, _)| e != 0)
        .fold(BigInt::one(), |product, (&e, x)| {
            product * x.pow(u32::from(e))
        })
}

/// All nonconstant monomials up to a total degree, lowest degree first.
fn monomials(arity: usize, degree: u8) -> Vec<Monomial> {
    let mut all = Vec::new();
    for total in 1..=degree {
        let mut row = vec![0; arity];
        extend(&mut row, 0, total, &mut all);
    }
    all
}

fn extend(row: &mut Monomial, axis: usize, left: u8, all: &mut Vec<Monomial>) {
    if axis + 1 == row.len() {
        row[axis] = left;
        all.push(row.clone());
        row[axis] = 0;
        return;
    }
    for e in (0..=left).rev() {
        row[axis] = e;
        extend(row, axis + 1, left - e, all);
    }
    row[axis] = 0;
}

/// Largest total degree searched at each arity. It bounds the exact linear
/// systems to at most 45 unknowns.
fn max_degree(arity: usize) -> u8 {
    match arity {
        1 => 6,
        2 => 4,
        3 => 3,
        4..=8 => 2,
        _ => 1,
    }
}

fn check(rows: &[Vec<BigInt>], labels: &[BigInt], config: &Config) -> Result<usize, String> {
    let arity = rows.first().map_or(0, Vec::len);
    if rows.is_empty() || rows.len() != labels.len() {
        return Err("exact fitting needs one label for each of at least one row".into());
    }
    if !(1..=MAX_INPUTS).contains(&arity) || rows.iter().any(|r| r.len() != arity) {
        return Err(format!(
            "exact fitting needs the same 1..={MAX_INPUTS} inputs in every row"
        ));
    }
    if config.max_error.is_negative() {
        return Err("the error budget must be nonnegative".into());
    }
    if labels.iter().any(|y| !config.range.contains(y)) {
        return Err("a label is outside the result type".into());
    }
    Ok(arity)
}

/// Search the requested families in order of structural complexity. `Auto`
/// stops at the first family that meets the budget unless `accurate` is set.
/// It never selects a table, which would only repeat the observations.
pub fn search(rows: &[Vec<BigInt>], labels: &[BigInt], config: &Config) -> Result<Search, String> {
    let arity = check(rows, labels, config)?;
    let mut found = Search::default();
    let wanted = |f: Family| config.family == Family::Auto || config.family == f;
    let done = |found: &Search| {
        config.family == Family::Auto
            && !config.accurate
            && found
                .candidates
                .iter()
                .any(|c| c.score.max_error <= config.max_error)
    };
    let add = |found: &mut Search, family: Family, model: Model| {
        let candidate = Candidate {
            family,
            score: score(&model, &config.range, rows, labels),
            size: model.size(),
            model,
        };
        if !found.candidates.iter().any(|c| c.model == candidate.model) {
            found.candidates.push(candidate);
        }
    };
    if wanted(Family::Constant) {
        let low = labels.iter().min().expect("nonempty labels");
        let high = labels.iter().max().expect("nonempty labels");
        let middle = low + (high - low) / 2u8;
        let model = Model::Leaf(Formula::constant(middle));
        add(&mut found, Family::Constant, model);
    }
    for degree in 1..=max_degree(arity) {
        let family = if degree == 1 {
            Family::Affine
        } else {
            Family::Polynomial
        };
        if done(&found) {
            break;
        }
        if !wanted(family) {
            continue;
        }
        let features = monomials(arity, degree);
        // A curve through as many points as it has coefficients explains
        // nothing. An affine fit keeps the simplest answer for tiny tables.
        if degree > 1 && rows.len() < features.len() + 2 {
            break;
        }
        // Curves of high degree are only worth approximating with a budget.
        let approximate = degree <= 2 || !config.max_error.is_zero();
        for f in compact::fit(rows, labels, &features, config, approximate, false) {
            add(&mut found, family, Model::Leaf(f));
        }
    }
    if wanted(Family::Piecewise) && !done(&found) {
        let pieces = pieces::search(rows, labels, config);
        for model in pieces.models {
            add(&mut found, Family::Piecewise, model);
        }
        found.unexplained = pieces.unexplained;
    }
    if config.family == Family::Table {
        if rows.len() > MAX_TABLE {
            return Err(format!("a table model takes at most {MAX_TABLE} rows"));
        }
        let order: Vec<usize> = (0..rows.len()).collect();
        add(
            &mut found,
            Family::Table,
            pieces::table(rows, labels, &order)?,
        );
    }
    found.candidates.sort_by_cached_key(|c| {
        let excess = (&c.score.max_error - &config.max_error).max(BigInt::zero());
        let error = config.accurate.then(|| c.score.max_error.clone());
        (excess, error, c.size)
    });
    Ok(found)
}
