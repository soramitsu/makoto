//! Integer linear algebra. Elimination divides exactly at every step, so
//! entries stay determinants of the original matrix instead of growing twice
//! as long at each pivot.

use num_bigint::BigInt;
use num_traits::{Euclid, One, Signed, ToPrimitive, Zero};

pub(super) fn gcd(a: &BigInt, b: &BigInt) -> BigInt {
    let (mut a, mut b) = (a.abs(), b.abs());
    while !b.is_zero() {
        let r = &a % &b;
        a = std::mem::replace(&mut b, r);
    }
    a
}

pub(super) fn lcm(a: &BigInt, b: &BigInt) -> BigInt {
    a / gcd(a, b) * b
}

pub(super) fn floor(n: &BigInt, d: &BigInt) -> BigInt {
    n.div_euclid(d)
}

pub(super) fn ceil(n: &BigInt, d: &BigInt) -> BigInt {
    -(-n).div_euclid(d)
}

/// Nearest integer to `n / d`, with ties upward. The divisor is positive.
pub(super) fn nearest(n: &BigInt, d: &BigInt) -> BigInt {
    floor(&(n * 2 + d), &(d * 2))
}

const PRIME: u64 = (1 << 61) - 1;

fn residue(n: &BigInt) -> u64 {
    n.rem_euclid(&BigInt::from(PRIME))
        .to_u64()
        .expect("residue below the modulus")
}

fn mul(a: u64, b: u64) -> u64 {
    (u128::from(a) * u128::from(b) % u128::from(PRIME)) as u64
}

fn inverse(a: u64) -> u64 {
    let (mut result, mut base, mut e) = (1, a, PRIME - 2);
    while e != 0 {
        if e & 1 == 1 {
            result = mul(result, base);
        }
        base = mul(base, base);
        e >>= 1;
    }
    result
}

/// The first rows and matching columns with linearly independent minors, in
/// the given row order. Ranks are computed modulo a prime. A coincidence can
/// only drop a usable row. Every fit is checked in integers afterwards.
pub(super) fn independent(
    matrix: &[Vec<BigInt>],
    order: impl IntoIterator<Item = usize>,
    columns: usize,
) -> (Vec<usize>, Vec<usize>) {
    let mut basis: Vec<(usize, Vec<u64>)> = Vec::new();
    let mut rows = Vec::new();
    for i in order {
        if rows.len() == columns {
            break;
        }
        let mut row: Vec<u64> = matrix[i].iter().map(residue).collect();
        for (pivot, base) in &basis {
            let k = row[*pivot];
            if k != 0 {
                for (x, b) in row.iter_mut().zip(base) {
                    *x = (*x + PRIME - mul(k, *b)) % PRIME;
                }
            }
        }
        if let Some(pivot) = row.iter().position(|&x| x != 0) {
            let k = inverse(row[pivot]);
            for x in &mut row {
                *x = mul(*x, k);
            }
            basis.push((pivot, row));
            rows.push(i);
        }
    }
    let mut pivots: Vec<usize> = basis.into_iter().map(|(p, _)| p).collect();
    pivots.sort_unstable();
    (rows, pivots)
}

/// Solve `a * x = b * d` for each column of `b`, where `d = det(a) > 0` up to
/// a common sign. Returns `None` for a singular matrix.
pub(super) fn solve(
    mut a: Vec<Vec<BigInt>>,
    mut b: Vec<Vec<BigInt>>,
) -> Option<(Vec<Vec<BigInt>>, BigInt)> {
    let n = a.len();
    let mut previous = BigInt::one();
    for k in 0..n {
        let pivot = (k..n)
            .filter(|&i| !a[i][k].is_zero())
            .min_by_key(|&i| a[i][k].bits())?;
        a.swap(k, pivot);
        b.swap(k, pivot);
        let (base, extra) = (a[k].clone(), b[k].clone());
        for i in (0..n).filter(|&i| i != k) {
            let factor = a[i][k].clone();
            for (x, p) in a[i].iter_mut().zip(&base) {
                *x = (&*x * &base[k] - &factor * p) / &previous;
            }
            for (x, p) in b[i].iter_mut().zip(&extra) {
                *x = (&*x * &base[k] - &factor * p) / &previous;
            }
        }
        previous = base[k].clone();
    }
    // Every diagonal entry now equals the final pivot.
    if previous.is_negative() {
        previous = -previous;
        for x in b.iter_mut().flatten() {
            *x = -std::mem::take(x);
        }
    }
    Some((b, previous))
}

/// Exact least squares as integer numerators over one positive denominator.
pub(super) fn least_squares(
    matrix: &[Vec<BigInt>],
    labels: &[BigInt],
) -> Option<(Vec<BigInt>, BigInt)> {
    let n = matrix.first()?.len();
    let mut normal = vec![vec![BigInt::zero(); n]; n];
    let mut rhs = vec![vec![BigInt::zero()]; n];
    for (row, y) in matrix.iter().zip(labels) {
        for i in 0..n {
            for j in i..n {
                normal[i][j] += &row[i] * &row[j];
            }
            rhs[i][0] += &row[i] * y;
        }
    }
    for i in 1..n {
        for j in 0..i {
            normal[i][j] = normal[j][i].clone();
        }
    }
    let (solution, d) = solve(normal, rhs)?;
    Some((solution.into_iter().flatten().collect(), d))
}

/// The rational with the smallest denominator in a closed interval, as a
/// numerator and positive denominator. Bounds are `(numerator, denominator)`.
pub(super) fn simplest(lo: (BigInt, BigInt), hi: (BigInt, BigInt)) -> (BigInt, BigInt) {
    if !lo.0.is_positive() && !hi.0.is_negative() {
        return (BigInt::zero(), BigInt::one());
    }
    if hi.0.is_negative() {
        let (n, d) = simplest((-hi.0, hi.1), (-lo.0, lo.1));
        return (-n, d);
    }
    // Continued fraction digits common to both bounds, iteratively because a
    // long coefficient can have thousands of them.
    let mut digits = Vec::new();
    let (mut a, mut b) = (lo, hi);
    loop {
        let whole = floor(&a.0, &a.1);
        let rest = &a.0 - &whole * &a.1;
        if rest.is_zero() {
            digits.push(whole);
            break;
        }
        if whole < floor(&b.0, &b.1) {
            digits.push(whole + 1);
            break;
        }
        let other = &b.0 - &whole * &b.1;
        digits.push(whole);
        // Reciprocals exchange the lower and upper ends.
        (a, b) = ((b.1, other), (a.1, rest));
    }
    let mut digits = digits.into_iter().rev();
    let mut n = digits.next().expect("at least one digit");
    let mut d = BigInt::one();
    for q in digits {
        (n, d) = (q * &n + d, n);
    }
    (n, d)
}
