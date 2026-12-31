//! Exact solutions of small linear systems.

use super::curve::round;
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};

/// An eliminated system. Row `k` starts at the variable `order[k]`.
struct Triangle {
    rows: Vec<Vec<BigInt>>,
    order: Vec<usize>,
}

/// Solve `m x = r` and return the numerators of `x` and their common positive
/// denominator. Return nothing unless every leading minor is positive, so `m`
/// has no direction of negative curvature. Rows may be scaled by different
/// positive factors.
pub(super) fn positive(m: &[Vec<BigInt>], r: &[BigInt]) -> Option<(Vec<BigInt>, BigInt)> {
    let Triangle { rows, order } = eliminate(m, r, true)?;
    // With the determinant as denominator, back substitution stays integral.
    let n = order.len();
    let det = rows[n - 1][n - 1].clone();
    let mut x = vec![BigInt::zero(); n];
    for i in (0..n).rev() {
        let known: BigInt = (i + 1..n).map(|j| &rows[i][j] * &x[order[j]]).sum();
        x[order[i]] = (&rows[i][n] * &det - known) / &rows[i][i];
    }
    Some((x, det))
}

/// An integer point near the solution. Rounding one coordinate changes the
/// solution for the others, so round the one with the least curvature first
/// and let the steeper ones follow it.
pub(super) fn nearest(m: &[Vec<BigInt>], r: &[BigInt], definite: bool) -> Option<Vec<BigInt>> {
    let Triangle { rows, order } = eliminate(m, r, definite)?;
    let n = order.len();
    let mut x = vec![BigInt::zero(); n];
    for i in (0..n).rev() {
        let known: BigInt = (i + 1..n).map(|j| &rows[i][j] * &x[order[j]]).sum();
        x[order[i]] = round(&(&rows[i][n] - known), &rows[i][i]);
    }
    Some(x)
}

// Fraction-free elimination with the smallest remaining diagonal as pivot.
fn eliminate(m: &[Vec<BigInt>], r: &[BigInt], definite: bool) -> Option<Triangle> {
    let n = m.len();
    let mut rows = m.to_vec();
    for (row, r) in rows.iter_mut().zip(r) {
        row.push(r.clone());
    }
    let mut order: Vec<usize> = (0..n).collect();
    let mut previous = BigInt::one();
    for k in 0..n {
        let mut left = (k..n).filter(|&i| definite || !rows[i][i].is_zero());
        let first = left.next()?;
        let pivot = left.fold(first, |a, b| {
            if rows[b][b].magnitude() < rows[a][a].magnitude() {
                b
            } else {
                a
            }
        });
        if definite && !rows[pivot][pivot].is_positive() {
            return None;
        }
        rows.swap(k, pivot);
        for row in &mut rows {
            row.swap(k, pivot);
        }
        order.swap(k, pivot);
        let (head, tail) = rows.split_at_mut(k + 1);
        let pivot = &head[k];
        for row in tail {
            for j in k + 1..=n {
                // Bareiss: the division is exact.
                row[j] = (&row[j] * &pivot[k] - &row[k] * &pivot[j]) / &previous;
            }
            row[k] = BigInt::zero();
        }
        previous.clone_from(&rows[k][k]);
    }
    Some(Triangle { rows, order })
}

/// Solve after enlarging a symmetric system's diagonal just enough to make it
/// positive definite. Proportional changes respect coordinates of very
/// different scales. A dominant diagonal always suffices.
pub(super) fn damped(m: &[Vec<BigInt>], r: &[BigInt]) -> Option<Vec<BigInt>> {
    if m.iter().flatten().all(BigInt::is_zero) {
        return None;
    }
    let shifts = [Some(20), Some(8), Some(2), Some(0), None];
    shifts.into_iter().find_map(|shift| {
        let mut m = m.to_vec();
        for (i, row) in m.iter_mut().enumerate() {
            // Turn a negative curvature around before adding to it.
            let size = row[i].abs();
            let extra: BigInt = match shift {
                Some(k) => &size >> k,
                None => row.iter().map(BigInt::abs).sum(),
            };
            row[i] = size + extra + 1u8;
        }
        nearest(&m, r, true)
    })
}
