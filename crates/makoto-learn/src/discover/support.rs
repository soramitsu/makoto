//! Induce dependencies by refining the partition of observations. Each new
//! parent is chosen jointly across all mixed cells of the current partition.
use crate::bit_tree::Bit;

const MAX_PARENTS: usize = 10;
const MAX_SCANS: usize = 1 << 29;

#[derive(Clone)]
struct Cell {
    // Each pair marks the rows in this cell and the subset with a set label.
    masks: Vec<(u64, u64)>,
    n: u64,
    p: u64,
}

fn choose(cells: &[Cell], columns: &[u64], words: usize) -> Result<usize, String> {
    let mut best = None;
    for (i, feature) in columns.chunks_exact(words).enumerate() {
        let (mut gain, mut balance) = (0u128, 0u64);
        for cell in cells {
            let (mut high, mut hits) = (0u64, 0u64);
            for (&x, &(all, yes)) in feature.iter().zip(&cell.masks) {
                high += u64::from((x & all).count_ones());
                hits += u64::from((x & yes).count_ones());
            }
            let split = high * (cell.n - high);
            if split > 0 {
                // Sample-weighted Gini reduction, omitting the common factor
                // 2 / row_count. Use fixed point for deterministic ranking.
                let delta = (cell.n * hits).abs_diff(cell.p * high);
                gain += (u128::from(delta).pow(2) << 48) / u128::from(cell.n * split);
                balance += split;
            }
        }
        // Zero immediate gain can still reveal interactions. Require at
        // least one real subdivision and prefer balanced splits on ties.
        let key = (gain, balance);
        if balance > 0 && best.is_none_or(|(_, score)| key > score) {
            best = Some((i, key));
        }
    }
    best.map(|(i, _)| i)
        .ok_or_else(|| "identical input rows have conflicting outputs".into())
}

// A parent is redundant if merging its paired cells never mixes two labels.
// Preserve unseen cells when merging so missing evidence can't imply a value.
fn prune(mut parents: Vec<Bit>, mut table: Vec<Option<bool>>) -> Result<Vec<Bit>, String> {
    for j in (0..parents.len()).rev() {
        let stride = 1 << j;
        let mut merged = Vec::with_capacity(table.len() / 2);
        for pair in table.chunks_exact(2 * stride) {
            let (low, high) = pair.split_at(stride);
            for (&a, &b) in low.iter().zip(high) {
                if a.is_some() && b.is_some() && a != b {
                    break;
                }
                merged.push(a.or(b));
            }
        }
        if merged.len() == table.len() / 2 {
            parents.remove(j);
            table = merged;
        }
    }
    if table.contains(&None) {
        return Err("incomplete coverage of discovered parent assignments".into());
    }
    parents.sort_unstable();
    Ok(parents)
}

/// Dimensions and scalar ranges are checked by the caller. Pack one bitmap
/// per input bit and reuse it across all output positions.
pub(super) fn infer(
    rows: &[Vec<u64>],
    widths: &[u32],
    labels: &[u64],
    output_width: u32,
) -> Result<Vec<Vec<Bit>>, String> {
    let words = rows.len().div_ceil(64);
    let bits: Vec<_> = widths
        .iter()
        .enumerate()
        .flat_map(|(column, &width)| (0..width).map(move |bit| Bit { column, bit }))
        .collect();
    let mut columns = vec![0u64; bits.len() * words];
    for (i, row) in rows.iter().enumerate() {
        let mut offset = 0;
        for (&x, &w) in row.iter().zip(widths) {
            let mut value = x;
            while value != 0 {
                let j = offset + value.trailing_zeros() as usize;
                columns[j * words + i / 64] |= 1 << (i % 64);
                value &= value - 1;
            }
            offset += w as usize;
        }
    }

    let mut remaining = MAX_SCANS;
    let mut supports = Vec::new();
    for output in 0..output_width {
        let mut parents = Vec::new();
        let mut membership = vec![0usize; rows.len()];
        loop {
            let empty = Cell {
                masks: vec![(0, 0); words],
                n: 0,
                p: 0,
            };
            let mut cells = vec![empty; 1 << parents.len()];
            for (i, (&group, &label)) in membership.iter().zip(labels).enumerate() {
                let value = (label >> output) & 1;
                let cell = &mut cells[group];
                cell.n += 1;
                cell.p += value;
                cell.masks[i / 64].0 |= 1 << (i % 64);
                cell.masks[i / 64].1 |= value << (i % 64);
            }
            let mixed = |c: &Cell| c.p != 0 && c.p != c.n;
            if !cells.iter().any(mixed) {
                let table = cells.iter().map(|c| (c.n > 0).then_some(c.p > 0)).collect();
                supports.push(prune(parents, table)?);
                break;
            }
            if parents.len() == MAX_PARENTS {
                return Err("discovery exceeded ten parents for a local map".into());
            }
            cells.retain(mixed);
            remaining = remaining
                .checked_sub(columns.len().saturating_mul(cells.len()))
                .ok_or("discovery exceeded the packed scan budget")?;
            let j = choose(&cells, &columns, words)?;
            let feature = &columns[j * words..];
            for (i, group) in membership.iter_mut().enumerate() {
                let value = (feature[i / 64] >> (i % 64)) & 1;
                *group |= (value as usize) << parents.len();
            }
            parents.push(bits[j]);
        }
    }
    Ok(supports)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn arbitrary_positions_and_different_parent_counts() {
        let rows: Vec<_> = (0..68u64).map(|i| vec![i & 2, (i & 1) << 63]).collect();
        let labels: Vec<_> = rows
            .iter()
            .map(|r| {
                let high = r[1] >> 63;
                4 | high | (r[0] & (high << 1))
            })
            .collect();
        let a = Bit { column: 0, bit: 1 };
        let b = Bit { column: 1, bit: 63 };
        assert_eq!(
            infer(&rows, &[8, 64], &labels, 3).unwrap(),
            [vec![b], vec![a, b], vec![]]
        );
    }

    #[test]
    fn rejects_unknown_assignments_and_conflicting_rows() {
        let rows = [vec![0], vec![1], vec![2]];
        let err = infer(&rows, &[2], &[0, 1, 1], 1).unwrap_err();
        assert!(err.contains("incomplete coverage"));
        assert!(infer(&[vec![0], vec![0]], &[1], &[0, 1], 1).is_err());
    }
}
