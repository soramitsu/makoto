//! Two opposite inequalities give an equality. Use exact elementary row
//! operations to compare the affine values of already typed integer classes.
//! Reducing expressions modulo these equalities preserves their value on every
//! assignment satisfying this path.
use super::{Classes, Id};
use std::collections::{BTreeMap, HashMap, HashSet};

fn eliminate(row: &mut [i128], pivot: usize, equation: &[i128]) -> Option<()> {
    let k = row[pivot];
    if k != 0 {
        for (x, &y) in row.iter_mut().zip(equation) {
            if y != 0 {
                *x = x.checked_sub(k.checked_mul(y)?)?;
            }
        }
    }
    Some(())
}

fn merges(
    columns: &BTreeMap<Id, usize>,
    literals: &BTreeMap<Id, i128>,
    rows: &[Vec<i128>],
) -> Option<Vec<(Id, Id)>> {
    let seen: HashSet<_> = rows.iter().map(Vec::as_slice).collect();
    let mut basis = BTreeMap::<usize, Vec<i128>>::new();
    for r in rows {
        if r.iter().skip(1).all(|&n| n == 0) {
            continue;
        }
        let opposite: Vec<i128> = r.iter().map(|v| v.checked_neg()).collect::<Option<_>>()?;
        // Visit one orientation. An unpaired inequality cannot supply an equation.
        if r >= &opposite || !seen.contains(opposite.as_slice()) {
            continue;
        }
        let mut row = r.clone();
        for (&j, law) in &basis {
            eliminate(&mut row, j, law)?;
        }
        let Some(j) = (1..row.len()).rev().find(|&j| matches!(row[j], 1 | -1)) else {
            continue;
        };
        if row[j] == -1 {
            for x in &mut row {
                *x = x.checked_neg()?;
            }
        }
        for law in basis.values_mut() {
            eliminate(law, j, &row)?;
        }
        basis.insert(j, row);
    }
    if basis.is_empty() {
        return Some(vec![]);
    }
    let mut representatives = HashMap::new();
    let mut found = Vec::new();
    let width = columns.len() + 1;
    for (&id, &value) in literals {
        let mut row = vec![0; width];
        row[0] = value;
        representatives.insert(row, id);
    }
    for (&id, &col) in columns {
        let mut row = vec![0; width];
        row[col] = 1;
        if let Some(law) = basis.get(&col) {
            eliminate(&mut row, col, law)?;
        }
        if let Some(other) = representatives.insert(row, id) {
            found.push((id, other));
        }
    }
    Some(found)
}

pub(super) fn propagate(
    cs: &mut Classes,
    columns: &BTreeMap<Id, usize>,
    literals: &BTreeMap<Id, i128>,
    rows: &[Vec<i128>],
) -> bool {
    let Some(pairs) = merges(columns, literals, rows) else {
        return false;
    };
    for (a, b) in pairs {
        cs.merge(a, b);
    }
    cs.changed
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn only_paired_rows_propagate_equality_to_another_term() {
        // a=b+c and d=a-c give b=d. Dropping either opposite allows b≠d.
        let cols = (1..=4).map(|i| (i, i)).collect();
        let mut rows = vec![
            vec![0, 1, -1, -1, 0],
            vec![0, -1, 1, 1, 0],
            vec![0, 1, 0, -1, -1],
            vec![0, -1, 0, 1, 1],
        ];
        assert_eq!(
            merges(&cols, &BTreeMap::new(), &rows).unwrap(),
            vec![(4, 2)]
        );
        rows.pop();
        assert!(merges(&cols, &BTreeMap::new(), &rows).unwrap().is_empty());
    }
}
