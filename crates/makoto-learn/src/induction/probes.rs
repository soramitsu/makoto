//! Whole-record probes for domains too large to enumerate. Probe every
//! column, including ones with no observed effect on the original rows.

fn edges(width: u32) -> [u64; 8] {
    let max = u64::MAX >> (64 - width);
    let high = 1 << (width - 1);
    let alternating = 0x5555_5555_5555_5555 & max;
    [
        0,
        max,
        1,
        high,
        high - 1,
        max - 1,
        alternating,
        max ^ alternating,
    ]
}

/// Stream a deterministic prefix using one scratch record. The caller owns
/// deduplication, so repeated rows also count towards the generation limit.
pub(super) fn boundary(
    widths: &[u32],
    rows: &[Vec<u64>],
    limit: usize,
    mut visit: impl FnMut(&[u64]) -> Result<(), String>,
) -> Result<(), String> {
    let n = widths.len();
    if n == 0 || limit == 0 {
        return Ok(());
    }
    let mut left = limit;
    let mut send = |row: &[u64]| -> Result<bool, String> {
        visit(row)?;
        left -= 1;
        Ok(left == 0)
    };
    let mut row = vec![0; n];
    // Simultaneous extremes and opposing neighboring fields.
    for k in 0..10 {
        for (i, &w) in widths.iter().enumerate() {
            row[i] = edges(w)[if k < 8 { k } else { (i + k) % 2 }];
        }
        if send(&row)? {
            return Ok(());
        }
    }

    // Interleave the three families so a small limit reaches each. Sweep
    // fields before advancing to the next boundary or observation.
    const SHIFTS: [u64; 14] = [2, 3, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65];
    let distances = n / 2;
    let rounds = (7 + SHIFTS.len() + 2 * 64)
        .max(25 * distances)
        .max(3 * rows.len());
    for round in 0..rounds {
        for (i, &width) in widths.iter().enumerate() {
            let edge = edges(width);
            let max = edge[1];
            // Isolate word edges, valid and invalid shift counts, powers
            // of two and the values immediately below those powers.
            if round < 7 + SHIFTS.len() + 2 * width as usize {
                row.fill(0);
                row[i] = if round < 7 {
                    edge[round + 1]
                } else if let Some(&shift) = SHIFTS.get(round - 7) {
                    shift & max
                } else {
                    let bit = round - 7 - SHIFTS.len();
                    (1u64 << (bit / 2)) - (bit % 2) as u64
                };
                if send(&row)? {
                    return Ok(());
                }
            }

            // Cycle around the record for each distance. On an even-sized
            // ring the diametrically opposite pair needs only one visit.
            if round < 25 * distances {
                let d = 1 + round % distances;
                let j = (i + d) % n;
                if d * 2 != n || i < j {
                    let pair = round / distances;
                    row.fill(0);
                    row[i] = edge[1 + pair % 5];
                    row[j] = edges(widths[j])[1 + pair / 5];
                    if send(&row)? {
                        return Ok(());
                    }
                }
            }

            // Try the observed value in isolation, then perturb it while
            // retaining the other fields of the original observation.
            if let Some(base) = rows.get(round / 3) {
                let value = base[i];
                match round % 3 {
                    0 => {
                        row.fill(0);
                        row[i] = value;
                    }
                    1 => {
                        row.copy_from_slice(base);
                        row[i] = value.wrapping_sub(1) & max;
                    }
                    _ => {
                        row.copy_from_slice(base);
                        row[i] = value.wrapping_add(1) & max;
                    }
                }
                if send(&row)? {
                    return Ok(());
                }
            }
        }
    }
    Ok(())
}

/// Change one field relative to another, preserving the surrounding
/// record. Try both directions, including pairs of different word widths.
pub(super) fn related(
    widths: &[u32],
    rows: &[Vec<u64>],
    mut limit: usize,
    mut visit: impl FnMut(&[u64], Option<u32>) -> Result<(), String>,
) -> Result<(), String> {
    let n = widths.len();
    if n < 2 || limit == 0 {
        return Ok(());
    }
    let mut row = vec![0; n];
    for base in rows.iter().take(8) {
        row.copy_from_slice(base);
        for d in 1..n {
            for (i, &x) in base.iter().enumerate() {
                let j = (i + d) % n;
                let mask = u64::MAX >> (64 - widths[j]);
                let shifted = [1u32, 2, 4, 8, 16, 32]
                    .into_iter()
                    .take_while(|&k| k < widths[i])
                    .flat_map(|k| [(x >> k, Some(k)), (x << k, Some(k))]);
                let direct = [
                    x,
                    x.wrapping_sub(1),
                    x.wrapping_add(1),
                    !x,
                    x.wrapping_neg(),
                    x ^ 1,
                ];
                for (v, shift) in direct.into_iter().map(|v| (v, None)).chain(shifted) {
                    row[j] = v & mask;
                    visit(&row, shift)?;
                    limit -= 1;
                    if limit == 0 {
                        return Ok(());
                    }
                }
                row[j] = base[j];
            }
        }
    }
    Ok(())
}

/// Probe candidate scalar values in every compatible field. The callback returns
/// true on a disagreement. A sparse repair is allowed only after checking
/// the *entire* one-step neighborhood of every exceptional record.
pub(super) fn combinations(
    widths: &[u32],
    values: &[u64],
    limit: usize,
    mut misses: Vec<Vec<u64>>,
    mut visit: impl FnMut(&[u64]) -> Result<bool, String>,
) -> Result<bool, String> {
    // At most 3^6 records per neighborhood, including diagonal neighbors.
    if values.is_empty() || widths.is_empty() || widths.len() > 6 || limit == 0 {
        return Ok(false);
    }
    let axes: Vec<Vec<_>> = widths
        .iter()
        .map(|&w| {
            let max = u64::MAX >> (64 - w);
            if w == 1 {
                return vec![0, 1];
            }
            let mut axis: Vec<_> = values
                .iter()
                .copied()
                .filter(|&x| x > 0 && x <= max)
                .collect();
            // Leave the complete 64 x 64 product reachable under the
            // 4,096-proposal cap. Zero is implicit only when it fits.
            if axis.len() < 64 {
                axis.push(0);
            }
            axis
        })
        .collect();
    let count = axes
        .iter()
        .fold(1usize, |n, axis| n.saturating_mul(axis.len()));
    let attempts = count.min(4096).min(limit);
    let mut row = vec![0; widths.len()];
    for mut index in 0..attempts {
        for (v, axis) in row.iter_mut().zip(&axes).rev() {
            *v = axis[index % axis.len()];
            index /= axis.len();
        }
        if visit(&row)? && misses.len() < 5 && !misses.contains(&row) {
            misses.push(row.clone());
        }
    }
    isolated(widths, &misses, limit - attempts, visit)
}

pub(super) fn isolated(
    widths: &[u32],
    misses: &[Vec<u64>],
    mut left: usize,
    mut visit: impl FnMut(&[u64]) -> Result<bool, String>,
) -> Result<bool, String> {
    if !(1..=4).contains(&misses.len()) || widths.len() > 6 || widths.contains(&1) {
        return Ok(false);
    }
    let mut row = vec![0; widths.len()];
    for point in misses {
        for mut index in 0..3usize.pow(widths.len() as u32) {
            let mut valid = true;
            for ((v, &x), &width) in row.iter_mut().zip(point).zip(widths) {
                let max = u64::MAX >> (64 - width);
                *v = match index % 3 {
                    0 if x > 0 => x - 1,
                    1 => x,
                    2 if x < max => x + 1,
                    _ => {
                        valid = false;
                        break;
                    }
                };
                index /= 3;
            }
            if !valid || &row == point {
                continue;
            }
            if left == 0 || visit(&row)? {
                return Ok(false);
            }
            left -= 1;
        }
    }
    Ok(true)
}

/// Largest uniform zero-based grid fitting the remaining call budget.
/// Boolean axes always cover both values. Never report a partial grid.
pub(super) fn compact_grid(
    widths: &[u32],
    limit: usize,
    mut visit: impl FnMut(&[u64]) -> Result<(), String>,
) -> Result<usize, String> {
    if widths.is_empty() || widths.len() > 16 || limit < 1 << widths.len() {
        return Ok(0);
    }
    let flags = widths.iter().filter(|&&w| w == 1).count();
    let words = (widths.len() - flags) as u32;
    if words == 0 {
        return Ok(0);
    }
    let capacity = limit >> flags;
    let mut side = 2usize;
    let mut high = if widths.contains(&8) { 256 } else { capacity };
    while side < high {
        let mid = side + (high - side).div_ceil(2);
        if mid.saturating_pow(words) <= capacity {
            side = mid;
        } else {
            high = mid - 1;
        }
    }
    let mut row = vec![0; widths.len()];
    for mut index in 0..(side.pow(words) << flags) {
        for (v, &width) in row.iter_mut().zip(widths).rev() {
            let radix = if width == 1 { 2 } else { side };
            *v = (index % radix) as u64;
            index /= radix;
        }
        visit(&row)?;
    }
    Ok(side)
}
