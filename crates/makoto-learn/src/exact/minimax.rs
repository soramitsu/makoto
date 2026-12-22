//! Minimize the largest absolute residual of a linear model, exactly.
//!
//! The problem `min t` subject to `|y - a . f(x)| <= t` is solved through its
//! dual by the revised simplex method. The basis inverse is kept as integers
//! over a common determinant, so there is no rounding and no fraction to
//! reduce. Every dual basis also proves a lower bound on the achievable error.

use super::algebra;
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};

pub(super) struct Fit {
    /// Coefficients over `divisor`, in column order.
    pub coefficients: Vec<BigInt>,
    /// No coefficients can achieve a largest residual below `level / divisor`.
    pub level: BigInt,
    pub divisor: BigInt,
}

const MAX_PIVOTS: usize = 400;
// Dantzig's rule converges quickly but can cycle on ties. Bland's rule
// always terminates. Switch after this many pivots without progress.
const STALLED: usize = 24;

struct Basis {
    /// Observation and residual sign of each basic column.
    columns: Vec<(usize, bool)>,
    /// `determinant * inverse(basis)`, one row per basic column.
    inverse: Vec<Vec<BigInt>>,
    determinant: BigInt,
}

fn signed(positive: bool, n: BigInt) -> BigInt {
    if positive {
        n
    } else {
        -n
    }
}

impl Basis {
    /// `rows` are linearly independent and as many as the coefficients.
    fn new(matrix: &[Vec<BigInt>], rows: &[usize]) -> Option<Self> {
        let n = rows.len() + 1;
        // Opposite signs of one residual are feasible with weight one half.
        let columns: Vec<_> = std::iter::once((rows[0], false))
            .chain(rows.iter().map(|&i| (i, true)))
            .collect();
        let mut a = vec![vec![BigInt::zero(); n]; n];
        for (j, &(i, positive)) in columns.iter().enumerate() {
            for (k, x) in matrix[i].iter().enumerate() {
                a[k][j] = signed(positive, x.clone());
            }
            a[n - 1][j] = BigInt::one();
        }
        let identity = (0..n)
            .map(|i| (0..n).map(|j| BigInt::from(u8::from(i == j))).collect())
            .collect();
        let (inverse, determinant) = algebra::solve(a, identity)?;
        Some(Self {
            columns,
            inverse,
            determinant,
        })
    }

    /// Multipliers over the determinant: the coefficients, then the level.
    fn multipliers(&self, labels: &[BigInt]) -> Vec<BigInt> {
        let mut total = vec![BigInt::zero(); self.columns.len()];
        for (&(i, positive), row) in self.columns.iter().zip(&self.inverse) {
            let weight = signed(positive, labels[i].clone());
            for (sum, x) in total.iter_mut().zip(row) {
                *sum += &weight * x;
            }
        }
        total
    }

    fn enter(&mut self, column: (usize, bool), features: &[BigInt]) -> Option<bool> {
        let last = features.len();
        let direction: Vec<BigInt> = self
            .inverse
            .iter()
            .map(|row| signed(column.1, super::dot(row, features)) + &row[last])
            .collect();
        let mut leaving: Option<usize> = None;
        for r in (0..direction.len()).filter(|&r| direction[r].is_positive()) {
            let better = leaving.is_none_or(|b| {
                let left = &self.inverse[r][last] * &direction[b];
                let right = &self.inverse[b][last] * &direction[r];
                (left, self.columns[r]) < (right, self.columns[b])
            });
            if better {
                leaving = Some(r);
            }
        }
        // The dual is bounded by its convexity row.
        let r = leaving?;
        let progress = !self.inverse[r][last].is_zero();
        let pivot = direction[r].clone();
        let base = self.inverse[r].clone();
        for (i, row) in self.inverse.iter_mut().enumerate() {
            if i != r {
                for (x, p) in row.iter_mut().zip(&base) {
                    *x = (&*x * &pivot - &direction[i] * p) / &self.determinant;
                }
            }
        }
        self.determinant = pivot;
        self.columns[r] = column;
        Some(progress)
    }
}

/// `matrix` holds one feature row per observation with full column rank and
/// `rows` names independent rows. Returns `None` only if a step would fail.
pub(super) fn fit(matrix: &[Vec<BigInt>], labels: &[BigInt], rows: &[usize]) -> Option<Fit> {
    let mut basis = Basis::new(matrix, rows)?;
    let n = rows.len();
    let mut stalled = 0;
    for _ in 0..MAX_PIVOTS {
        let multipliers = basis.multipliers(labels);
        let (coefficients, level) = (&multipliers[..n], &multipliers[n]);
        let mut entering: Option<((usize, bool), BigInt)> = None;
        for (i, (x, y)) in matrix.iter().zip(labels).enumerate() {
            let residual = y * &basis.determinant - super::dot(coefficients, x);
            let size = residual.abs();
            if size > *level && entering.as_ref().is_none_or(|(_, worst)| size > *worst) {
                entering = Some(((i, residual.is_positive()), size));
                if stalled >= STALLED {
                    break;
                }
            }
        }
        let Some((column, _)) = entering else {
            return Some(Fit {
                coefficients: coefficients.to_vec(),
                level: level.clone(),
                divisor: basis.determinant,
            });
        };
        if basis.enter(column, &matrix[column.0])? {
            stalled = 0;
        } else {
            stalled += 1;
        }
    }
    // The current multipliers still define a model and a valid lower bound.
    let mut multipliers = basis.multipliers(labels);
    let level = multipliers.pop()?;
    Some(Fit {
        coefficients: multipliers,
        level,
        divisor: basis.determinant,
    })
}
