//! Bounded Fourier–Motzkin search. Every live inequality is a nonnegative
//! integer combination of the original rows, so a negative constant supplies
//! the weights for an independently checkable contradiction.

use std::collections::BTreeMap;

const MAX_INPUT_ROWS: usize = 256;
const MAX_VARIABLES: usize = 128;
const MAX_LIVE_ROWS: usize = 512;
const MAX_PAIRS: usize = 4096;
// The canonical JSON evidence format represents integers through i64::MAX.
const MAX_WEIGHT: u64 = i64::MAX as u64;

struct Witness {
    constant: i128,
    weights: Vec<u64>,
}

// The key holds the variable coefficients. A smaller constant gives a
// stronger inequality when the coefficients match.
type Frontier = BTreeMap<Vec<i128>, Witness>;

fn insert(frontier: &mut Frontier, coefficients: Vec<i128>, witness: Witness) -> Option<Vec<u64>> {
    if coefficients.iter().all(|&x| x == 0) {
        return (witness.constant < 0).then_some(witness.weights);
    }
    if let Some(existing) = frontier.get_mut(&coefficients) {
        if witness.constant < existing.constant {
            *existing = witness;
        }
    } else if frontier.len() < MAX_LIVE_ROWS {
        frontier.insert(coefficients, witness);
    }
    None
}

fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

fn combine(
    (pos, positive_witness): &(Vec<i128>, Witness),
    (neg, negative_witness): &(Vec<i128>, Witness),
    column: usize,
) -> Option<(Vec<i128>, Witness)> {
    let a = pos[column].unsigned_abs();
    let b = neg[column].unsigned_abs();
    let common = gcd(a, b);
    let positive_factor = u64::try_from(b / common).ok()?;
    let negative_factor = u64::try_from(a / common).ok()?;
    let scaled_sum = |p: i128, n: i128| {
        p.checked_mul(i128::from(positive_factor))?
            .checked_add(n.checked_mul(i128::from(negative_factor))?)
    };
    let constant = scaled_sum(positive_witness.constant, negative_witness.constant)?;
    let coefficients = pos
        .iter()
        .zip(neg)
        .map(|(&p, &n)| scaled_sum(p, n))
        .collect::<Option<_>>()?;
    let weights = positive_witness
        .weights
        .iter()
        .zip(&negative_witness.weights)
        .map(|(&p, &n)| {
            p.checked_mul(positive_factor)?
                .checked_add(n.checked_mul(negative_factor)?)
                .filter(|&weight| weight <= MAX_WEIGHT)
        })
        .collect::<Option<_>>()?;
    Some((coefficients, Witness { constant, weights }))
}

// Eliminating a one-sided variable simply drops its rows. Otherwise prefer
// the variable yielding the fewest pairs to keep intermediate systems small.
fn best_column(frontier: &Frontier, variables: usize) -> Option<usize> {
    let mut counts = vec![(0usize, 0usize); variables];
    for coefficients in frontier.keys() {
        for (&coefficient, (positive, negative)) in coefficients.iter().zip(&mut counts) {
            *positive += usize::from(coefficient > 0);
            *negative += usize::from(coefficient < 0);
        }
    }
    counts
        .iter()
        .enumerate()
        .filter(|(_, &(positive, negative))| positive + negative > 0)
        .min_by_key(|(_, &(positive, negative))| positive * negative)
        .map(|(column, _)| column)
}

/// Each input is `constant + coefficients · variables ≥ 0`, constant first.
/// Failure to find a combination leaves the branch open.
pub(super) fn refute(rows: &[Vec<i128>]) -> Option<Vec<u64>> {
    let width = rows.first()?.len();
    if rows.len() > MAX_INPUT_ROWS
        || !(1..=MAX_VARIABLES + 1).contains(&width)
        || rows.iter().any(|row| row.len() != width)
    {
        return None;
    }
    let mut frontier = Frontier::new();
    for (index, row) in rows.iter().enumerate() {
        // An assumption and the negation of the goal frequently give two
        // opposing bounds immediately, even on paths with many other variables.
        let opposite: Option<Vec<_>> = row[1..].iter().map(|x| x.checked_neg()).collect();
        if let Some(other) = opposite
            .as_ref()
            .and_then(|coefficients| frontier.get(coefficients))
        {
            if row[0]
                .checked_add(other.constant)
                .is_some_and(|sum| sum < 0)
            {
                let mut weights = other.weights.clone();
                weights[index] = 1;
                return Some(weights);
            }
        }
        let mut weights = vec![0; rows.len()];
        weights[index] = 1;
        if let Some(proof) = insert(
            &mut frontier,
            row[1..].to_vec(),
            Witness {
                constant: row[0],
                weights,
            },
        ) {
            return Some(proof);
        }
    }
    let mut remaining = MAX_PAIRS;
    while let Some(column) = best_column(&frontier, width - 1) {
        let mut positive = Vec::new();
        let mut negative = Vec::new();
        let mut next = Frontier::new();
        for (coefficients, witness) in frontier {
            match coefficients[column].cmp(&0) {
                std::cmp::Ordering::Equal => {
                    next.insert(coefficients, witness);
                }
                std::cmp::Ordering::Greater => positive.push((coefficients, witness)),
                std::cmp::Ordering::Less => negative.push((coefficients, witness)),
            }
        }
        for pos in &positive {
            for neg in &negative {
                remaining = remaining.checked_sub(1)?;
                if let Some((coefficients, witness)) = combine(pos, neg, column) {
                    if let Some(proof) = insert(&mut next, coefficients, witness) {
                        return Some(proof);
                    }
                }
            }
        }
        frontier = next;
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    fn verify_witness(rows: &[Vec<i128>]) {
        let weights = refute(rows).expect("contradictory linear system");
        assert_eq!(weights.len(), rows.len());
        let mut sum = vec![0i128; rows[0].len()];
        for (row, weight) in rows.iter().zip(weights) {
            for (value, entry) in sum.iter_mut().zip(row) {
                *value += i128::from(weight) * entry;
            }
        }
        assert!(sum[0] < 0);
        assert!(sum[1..].iter().all(|&coefficient| coefficient == 0));
    }

    #[test]
    fn several_eliminations_preserve_original_row_weights() {
        // 2x ≥ 3y, y ≥ 1, x ≤ 1, with a redundant y bound and an unrelated variable.
        verify_witness(&[
            vec![0, 2, -3, 0],
            vec![0, 0, 1, 0],
            vec![-1, 0, 1, 0],
            vec![1, -1, 0, 0],
            vec![-90, 0, 0, 1],
        ]);
        verify_witness(&[vec![0], vec![-1]]);
    }

    #[test]
    fn leaves_open_and_invalid_systems_open() {
        assert_eq!(refute(&[]), None);
        assert_eq!(refute(&[vec![], vec![]]), None);
        assert_eq!(refute(&[vec![0], vec![-1, 1]]), None);
        assert_eq!(refute(&[vec![-1, 1], vec![1, -1]]), None);
        assert_eq!(refute(&[vec![-1, 1], vec![0, i128::MIN]]), None);
        assert_eq!(refute(&vec![vec![0]; MAX_INPUT_ROWS + 1]), None);
    }

    #[test]
    fn skips_overflowing_pairs_and_finds_other_witnesses() {
        // The strongest upper bound has a coefficient whose elimination
        // multiplier exceeds u64. A weaker bound still yields a certificate.
        verify_witness(&[vec![-1, 1], vec![0, i128::MIN], vec![0, -2]]);
    }

    #[test]
    fn only_emits_multipliers_in_the_certificate_wire_range() {
        // Cancellation requires the first weight to equal factor * the second.
        let largest = i128::from(i64::MAX);
        let rows = |factor: i128| [vec![-1, 1], vec![0, -factor]];
        assert_eq!(refute(&rows(largest)), Some(vec![MAX_WEIGHT, 1]));
        assert_eq!(refute(&rows(largest + 1)), None);
    }
}
