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

#[cfg(test)]
mod tests {
    use super::*;

    fn rows(m: [[i64; 3]; 3]) -> Vec<Vec<BigInt>> {
        m.map(|r| r.map(BigInt::from).to_vec()).to_vec()
    }

    #[test]
    fn solutions_are_exact() {
        let m = rows([[4, 1, -2], [1, 3, 0], [-2, 0, 5]]);
        let wide = BigInt::one() << 5000u32;
        let want: [BigInt; 3] = [&wide * 3u8, -&wide, &wide + 7u8];
        let r: Vec<BigInt> = m
            .iter()
            .map(|row| row.iter().zip(&want).map(|(a, x)| a * x).sum())
            .collect();
        let (x, det) = positive(&m, &r).unwrap();
        assert_eq!(det, 43.into());
        assert_eq!(x, want.clone().map(|x| x * 43u8));
        assert_eq!(nearest(&m, &r, true).unwrap(), want);
    }

    #[test]
    fn curvature_decides_which_systems_qualify() {
        let saddle = rows([[1, 3, 0], [3, 1, 0], [0, 0, 1]]);
        let r = [4, 4, 5].map(BigInt::from);
        assert!(positive(&saddle, &r).is_none());
        assert_eq!(
            nearest(&saddle, &r, false).unwrap(),
            [1, 1, 5].map(BigInt::from)
        );
        assert!(damped(&saddle, &r).is_some());
        assert!(nearest(&rows([[0; 3]; 3]), &r, false).is_none());
        assert!(damped(&rows([[0; 3]; 3]), &r).is_none());
    }

    #[test]
    fn steep_coordinates_follow_the_rounded_ones() {
        // Minimize 1000 (y - 10 x)^2 + (x - 1/2)^2. Rounding x to 0 or 1
        // moves y by 10. Rounding both separately would leave y near 5.
        let m = [[200_002, -20_000], [-20_000, 2_000]].map(|r| r.map(BigInt::from).to_vec());
        let x = nearest(&m, &[BigInt::one(), BigInt::zero()], true).unwrap();
        assert_eq!(x[1], &x[0] * 10u8);
    }
}
