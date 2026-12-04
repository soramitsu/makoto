//! Derive integer cuts by cancelling one coordinate in two nonnegative rows.
//! For integer variables, dividing all variable coefficients by their common
//! divisor permits rounding the constant down. Keep bounded, replayable cuts
//! and send their final contradiction to the embedded arithmetic checker.
use super::{lower, matrices, Branches, Translation};
use std::collections::BTreeMap;
use ukehi::{DefinitionBodies, Goal};

fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

fn cancel(a: &[i128], b: &[i128], i: usize) -> Option<Vec<i128>> {
    if a[i].signum() * b[i].signum() != -1 {
        return None;
    }
    let (x, y) = (a[i].unsigned_abs(), b[i].unsigned_abs());
    let g = gcd(x, y);
    let (m, n) = (i128::try_from(y / g).ok()?, i128::try_from(x / g).ok()?);
    let mut row = a
        .iter()
        .zip(b)
        .map(|(a, b)| a.checked_mul(m)?.checked_add(b.checked_mul(n)?))
        .collect::<Option<Vec<_>>>()?;
    let div = row[1..].iter().fold(0, |g, v| gcd(g, v.unsigned_abs()));
    if div <= 1 || row[0].unsigned_abs() % div == 0 {
        return None;
    }
    lower::reduce_integer_row(&mut row);
    Some(row)
}

fn extend(rows: &mut Vec<Vec<i128>>, work: &mut usize) {
    if rows.is_empty() || rows.len() > 128 || rows[0].len() > 65 {
        return;
    }
    let n = rows[0].len();
    let mut start = 0;
    for _ in 0..3 {
        let end = rows.len();
        let mut best = BTreeMap::<Vec<i128>, i128>::new();
        for j in start..end {
            for i in 0..j {
                for k in 1..n {
                    if *work == 0 {
                        break;
                    }
                    *work -= 1;
                    if let Some(r) = cancel(&rows[i], &rows[j], k) {
                        let coeff = r[1..].to_vec();
                        let c = best.entry(coeff).or_insert(r[0]);
                        *c = (*c).min(r[0]);
                    }
                }
            }
        }
        let mut new = best
            .into_iter()
            .map(|(xs, c)| {
                let mut row = vec![c];
                row.extend(xs);
                row
            })
            .filter(|cut| !rows.iter().any(|r| r[1..] == cut[1..] && r[0] <= cut[0]))
            .collect::<Vec<_>>();
        if new.is_empty() {
            return;
        }
        new.sort_by_key(|r| r[1..].iter().filter(|x| **x != 0).count());
        rows.extend(new.into_iter().take(24.min(192 - end)));
        start = end;
        if rows.len() == 192 || *work == 0 {
            return;
        }
    }
}
pub(super) fn checked(
    source: &Goal,
    defs: &DefinitionBodies,
    t: Translation,
) -> Result<(Branches, Option<String>), String> {
    let (mut branches, note) = matrices(t, defs, source)?;
    let mut work = 120_000;
    let mut found = false;
    for rows in &mut branches {
        let n = rows.len();
        extend(rows, &mut work);
        found |= rows.len() > n;
    }
    if !found {
        return Err("no tighter integer cuts".into());
    }
    Ok((branches, note))
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn the_half_integer_intersection_has_no_integer_model() {
        // x+y=1 and x-y=0 have the unique rational solution (1/2,1/2).
        let mut rows = vec![
            vec![-1, 1, 1],
            vec![1, -1, -1],
            vec![0, 1, -1],
            vec![0, -1, 1],
        ];
        assert!(super::super::search::refute(&rows).is_none());
        extend(&mut rows, &mut 1000);
        let w = super::super::search::refute(&rows).unwrap();
        assert!(super::super::kernel::check(&rows, &w).unwrap());
        for c in -3..=3 {
            for d in -3..=3 {
                let mut r = vec![
                    vec![c, 1, 1],
                    vec![d, 1, -1],
                    vec![d, -1, 1],
                    vec![c, -1, -1],
                ];
                let old = r.clone();
                extend(&mut r, &mut 4096);
                for x in -3..=3 {
                    for y in -3..=3 {
                        let ok = |a: &Vec<i128>| a[0] + a[1] * x + a[2] * y >= 0;
                        if old.iter().all(ok) {
                            assert!(r.iter().all(ok));
                        }
                    }
                }
            }
        }
    }
}
