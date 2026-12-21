//! Screen scalar coordinates for the ordinary numeric architecture search.
use crate::{Architecture, Bounds, Config, Objective, Sample, Search};

pub(super) fn bounds(width: u32) -> Bounds {
    Bounds {
        min: 0,
        max: (1i64 << width) - 1,
    }
}

// Rank by squared Pearson correlation, dropping the common output variance.
// Form centered sums exactly before division, even for nearly constant u32s.
fn screen(rows: &[Vec<u64>], widths: &[u32], outputs: &[u64], train: &[usize]) -> Vec<usize> {
    let n = train.len() as u128;
    let sy: u128 = train.iter().map(|&i| u128::from(outputs[i])).sum();
    let mut ranked = Vec::new();
    for (column, &width) in widths.iter().enumerate() {
        if width > 32 {
            continue;
        }
        let (mut sx, mut xx, mut xy) = (0u128, 0u128, 0u128);
        let mut identity = true;
        for &i in train {
            let x = u128::from(rows[i][column]);
            let y = u128::from(outputs[i]);
            sx += x;
            xx += x * x;
            xy += x * y;
            identity &= x == y;
        }
        let variance = n * xx - sx * sx;
        let covariance = (n * xy).abs_diff(sx * sy) as f64;
        let score = covariance * covariance / variance.max(1) as f64;
        ranked.push((column, identity, score));
    }
    // An exact copy has maximal correlation. Prefer it over other perfect
    // predictors and keep declaration order for all remaining ties.
    ranked.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| b.2.total_cmp(&a.2)));
    ranked.into_iter().take(16).map(|(i, _, _)| i).collect()
}

pub(super) fn search(
    rows: &[Vec<u64>],
    widths: &[u32],
    outputs: &[u64],
    output_width: u32,
    objective: Objective,
    train: &[usize],
) -> Result<Option<(Vec<usize>, Search)>, String> {
    if output_width > 32 {
        return Ok(None);
    }
    let columns = screen(rows, widths, outputs, train);
    if columns.is_empty() {
        return Ok(None);
    }
    let inputs: Vec<_> = columns.iter().map(|&j| bounds(widths[j])).collect();
    // Preserve row order so the numeric search uses the same training split.
    let samples: Vec<_> = rows
        .iter()
        .zip(outputs)
        .map(|(row, &y)| Sample {
            x: columns.iter().map(|&j| row[j] as i64).collect(),
            y: y as i64,
        })
        .collect();
    let config = Config {
        architecture: Architecture::Auto,
        max_error: 0,
        objective,
    };
    let result = crate::search(&samples, &inputs, bounds(output_width), config)?;
    Ok(Some((columns, result)))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn selection_uses_only_training_rows_and_prefers_a_copy() {
        let mut widths = [32; 19];
        widths[0] = 64;
        let outputs = [0, 1, 2, 3];
        let mut rows: Vec<_> = outputs.iter().map(|&y| vec![3 - y; 19]).collect();
        for (row, &y) in rows.iter_mut().zip(&outputs) {
            row[0] = y;
            row[1] = 0;
            row[18] = y;
        }
        rows[1][18] = u64::from(u32::MAX);
        let selected = screen(&rows, &widths, &outputs, &[3, 0, 2]);
        assert_eq!(selected[0], 18);
        assert_eq!(selected[1..], (2..=16).collect::<Vec<_>>());
    }

    #[test]
    fn constant_output_breaks_ties_in_input_order() {
        let rows = [vec![1, 2, 3], vec![0, 2, 4]];
        assert_eq!(screen(&rows, &[8; 3], &[9, 9], &[0, 1]), [0, 1, 2]);
    }
}
