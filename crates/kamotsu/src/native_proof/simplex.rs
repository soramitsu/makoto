//! Exact Farkas search for the lifted systems (A3 §5), whose product rows exceed what
//! elimination keeps live. Phase one of the simplex method looks for nonnegative weights
//! under which the variable coefficients cancel and the constants add up to `−1`. The weights
//! are then scaled to integers. This is untrusted search: the verifier recomputes the rows,
//! and the embedded kernel checks the combination.
use num_bigint::{BigInt, Sign};

const MAX_ROWS: usize = 256;
const MAX_COLUMNS: usize = 65;
const MAX_PIVOTS: usize = 600;
/// Pivots by the steepest reduced cost before Bland's rule, which cannot cycle.
const GREEDY_PIVOTS: usize = 300;
/// The weights of a vertex grow with the coefficients of its rows. Rows within this bound
/// are tried alone first, so that a result fits the certificate when one exists there.
const SMALL_COEFFICIENT: u128 = 1 << 20;
const MAX_ENTRY_BITS: u64 = 4096;
const MAX_WEIGHT: u64 = i64::MAX as u64;

/// Each input is `constant + coefficients · variables ≥ 0`, constant first.
pub(super) fn refute(rows: &[Vec<i128>]) -> Option<Vec<u64>> {
    let width = rows.first()?.len();
    if rows.len() > MAX_ROWS
        || !(1..=MAX_COLUMNS).contains(&width)
        || rows.iter().any(|r| r.len() != width)
    {
        return None;
    }
    let attempts = [
        (SMALL_COEFFICIENT, 0),
        (u128::MAX, 0),
        (u128::MAX, GREEDY_PIVOTS),
    ];
    attempts.into_iter().find_map(|(bound, greedy)| {
        let used: Vec<usize> = (0..rows.len())
            .filter(|&i| rows[i][1..].iter().all(|c| c.unsigned_abs() <= bound))
            .collect();
        let found = vertex(
            &used.iter().map(|&i| &rows[i][..]).collect::<Vec<_>>(),
            width,
            greedy,
        )?;
        let mut weights = vec![0; rows.len()];
        used.iter().zip(found).for_each(|(&i, w)| weights[i] = w);
        Some(weights)
    })
}

fn vertex(rows: &[&[i128]], width: usize, greedy: usize) -> Option<Vec<u64>> {
    // One equation per column of the system: the negated constants sum to one, and each
    // variable's coefficients to zero. An artificial variable starts in every basis position.
    // Entries are integers over the common denominator `d`, the previous pivot.
    let n = rows.len();
    let mut table: Vec<Vec<BigInt>> = (0..width)
        .map(|j| {
            let mut line: Vec<BigInt> = rows
                .iter()
                .map(|r| {
                    if j == 0 {
                        -BigInt::from(r[0])
                    } else {
                        r[j].into()
                    }
                })
                .collect();
            line.push(if j == 0 { 1.into() } else { 0.into() });
            line
        })
        .collect();
    // The sum of the artificial variables is to reach zero.
    let mut cost: Vec<BigInt> = (0..=n)
        .map(|i| table.iter().map(|line| &line[i]).sum())
        .collect();
    let mut basis: Vec<Option<usize>> = vec![None; width];
    let mut d = BigInt::from(1);
    let zero = BigInt::from(0);
    for step in 0..MAX_PIVOTS {
        if cost[n] == zero {
            return weights(&table, &basis, n);
        }
        let entering = if step < greedy {
            (0..n)
                .filter(|&i| cost[i] > zero)
                .max_by(|&a, &b| cost[a].cmp(&cost[b]).then(b.cmp(&a)))?
        } else {
            (0..n).find(|&i| cost[i] > zero)?
        };
        // The smallest ratio. Artificial variables leave first, then the lowest index.
        let mut leaving: Option<usize> = None;
        for j in (0..width).filter(|&j| table[j][entering] > zero) {
            let better = leaving.is_none_or(|k| {
                let (a, b) = (
                    &table[j][n] * &table[k][entering],
                    &table[k][n] * &table[j][entering],
                );
                a < b || a == b && basis[j] < basis[k]
            });
            if better {
                leaving = Some(j);
            }
        }
        let leaving = leaving?;
        let pivot = table[leaving][entering].clone();
        let row = table[leaving].clone();
        let eliminate = |line: &mut Vec<BigInt>| {
            let factor = line[entering].clone();
            for (value, r) in line.iter_mut().zip(&row) {
                *value = (&*value * &pivot - &factor * r) / &d;
            }
            line.iter().all(|v| v.bits() <= MAX_ENTRY_BITS)
        };
        for (j, line) in table.iter_mut().enumerate() {
            if j != leaving && !eliminate(line) {
                return None;
            }
        }
        if !eliminate(&mut cost) {
            return None;
        }
        basis[leaving] = Some(entering);
        d = pivot;
    }
    None
}

/// The basic solution without its common denominator and content.
fn weights(table: &[Vec<BigInt>], basis: &[Option<usize>], n: usize) -> Option<Vec<u64>> {
    let mut common = BigInt::from(0);
    for (line, b) in table.iter().zip(basis) {
        if b.is_some() {
            common = gcd(common, line[n].clone());
        }
    }
    if common.sign() != Sign::Plus {
        return None;
    }
    let mut out = vec![0; n];
    for (line, b) in table.iter().zip(basis) {
        if let Some(i) = b {
            out[*i] = u64::try_from(&line[n] / &common)
                .ok()
                .filter(|w| *w <= MAX_WEIGHT)?;
        }
    }
    Some(out)
}

fn gcd(mut a: BigInt, mut b: BigInt) -> BigInt {
    while b.sign() != Sign::NoSign {
        (a, b) = (b.clone(), a % b);
    }
    BigInt::from(a.magnitude().clone())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn next(seed: &mut u64) -> u64 {
        *seed = seed
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        *seed >> 33
    }

    #[test]
    fn every_result_is_accepted_by_the_kernel_and_agrees_with_elimination() {
        let mut seed = 7;
        let (mut found, mut open) = (0, 0);
        for _ in 0..400 {
            let (n, width) = (
                2 + next(&mut seed) as usize % 6,
                1 + next(&mut seed) as usize % 4,
            );
            let rows: Vec<Vec<i128>> = (0..n)
                .map(|_| {
                    (0..width)
                        .map(|_| next(&mut seed) as i128 % 9 - 4)
                        .collect()
                })
                .collect();
            let simplex = refute(&rows);
            assert_eq!(
                simplex.is_some(),
                super::super::search::refute(&rows).is_some(),
                "{rows:?}"
            );
            match simplex {
                Some(w) => {
                    assert!(
                        super::super::kernel::check(&rows, &w).unwrap(),
                        "{rows:?} {w:?}"
                    );
                    found += 1;
                }
                None => open += 1,
            }
        }
        assert!(found > 50 && open > 50, "{found} {open}");
    }

    #[test]
    fn limits_and_unbounded_weights_leave_a_system_open() {
        assert_eq!(refute(&[]), None);
        assert_eq!(refute(&[vec![], vec![]]), None);
        assert_eq!(refute(&[vec![-1, 1], vec![0]]), None);
        assert_eq!(refute(&vec![vec![-1]; MAX_ROWS + 1]), None);
        assert_eq!(refute(&[vec![-1; MAX_COLUMNS + 1]]), None);
        let rows = |factor: i128| [vec![-1, 1], vec![0, -factor]];
        assert_eq!(refute(&rows(i64::MAX.into())), Some(vec![MAX_WEIGHT, 1]));
        assert_eq!(refute(&rows(i128::from(i64::MAX) + 1)), None);
    }
}
