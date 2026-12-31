//! Black-box probes after the cheap boundary and relationship passes.
//! The caller deduplicates labels and handles any local follow-up checks.

fn mask(width: u32) -> u64 {
    u64::MAX >> (64 - width)
}

// SplitMix64 finalizer, for deterministic bin permutations and offsets.
fn mix(mut x: u64) -> u64 {
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

/// One point per equal-width bin on each axis. Odd strides permute
/// the 4096 bins independently of the within-bin offsets. Narrower
/// coordinates cycle through their domain equally often.
fn stratified(sample: u64, column: usize, width: u32) -> u64 {
    let key = mix(column as u64 + 1);
    let order = sample.reverse_bits() >> 52;
    let bin = order.wrapping_mul(key | 1).wrapping_add(key >> 32);
    let offset = mix(key ^ sample) >> 12;
    ((bin << 52) | offset) >> (64 - width)
}

type Visitor<'a> = &'a mut dyn FnMut(&[u64], Option<u32>) -> Result<bool, String>;

fn transform(x: u64, src: u32, dst: u32, k: u32, right: bool) -> u64 {
    let v = if right { x >> k } else { (x << k) & mask(src) };
    v & mask(dst)
}

/// Cover shift counts omitted by the cheap pass, cycling over fields
/// before increasing the distance. Once a relation fails, vary its
/// source on up to eight fresh anchors per direction and stop suggesting other shifts.
fn shifts(
    widths: &[u32],
    rows: &[Vec<u64>],
    row: &mut [u64],
    left: &mut usize,
    visit: Visitor<'_>,
) -> Result<bool, String> {
    let words: Vec<_> = (0..widths.len()).filter(|&i| widths[i] > 1).collect();
    if words.len() < 2 {
        return Ok(false);
    }
    // Include one independent source with both ends set. The observations
    // may all be too small to survive a long right shift.
    let anchor: Vec<_> = widths
        .iter()
        .enumerate()
        .map(|(i, &w)| stratified(0, i, w) | 1 | (1 << (w - 1)))
        .collect();
    let mut attempts = 2048;
    let longest = widths.iter().copied().max().unwrap();
    for k in (3u32..longest).filter(|k| !k.is_power_of_two()) {
        for d in 1..words.len() {
            for (p, &i) in words.iter().enumerate() {
                let j = words[(p + d) % words.len()];
                if k >= widths[i] {
                    continue;
                }
                for right in [true, false] {
                    if !right && k >= widths[j] {
                        continue;
                    }
                    for base in rows.iter().take(3).chain([&anchor]) {
                        if *left == 0 || attempts == 0 {
                            return Ok(false);
                        }
                        attempts -= 1;
                        let y = transform(base[i], widths[i], widths[j], k, right);
                        if y == 0 || y == base[j] {
                            continue;
                        }
                        row.copy_from_slice(base);
                        row[j] = y;
                        *left -= 1;
                        if visit(row, Some(k))? {
                            // A lossless shift also satisfies the reverse
                            // relation. Test both with fresh sources whose
                            // discarded bits can vary independently.
                            let inverse = if right { y << k } else { y >> k };
                            for (src, dst, shr) in [(i, j, right), (j, i, !right)] {
                                if src == j && (widths[i] != widths[j] || inverse != base[i]) {
                                    break;
                                }
                                let bit = if shr { k } else { 0 };
                                let mut x = base[src];
                                // Vary the lowest surviving bit in both
                                // directions, even for very long shifts.
                                for n in 0..8.min(*left) {
                                    row.copy_from_slice(rows.get(n).unwrap_or(&anchor));
                                    x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
                                    row[src] = (x & mask(widths[src]) & !(1 << bit))
                                        | ((n as u64 & 1) << bit);
                                    row[dst] =
                                        transform(row[src], widths[src], widths[dst], k, shr);
                                    *left -= 1;
                                    visit(row, Some(k))?;
                                }
                            }
                            return Ok(true);
                        }
                    }
                }
            }
        }
    }
    Ok(false)
}

fn axis(width: u32, high_end: bool) -> Vec<u64> {
    let max = mask(width);
    if high_end {
        return (0..=64.min(max)).map(|d| max - d).collect();
    }
    let mut values = vec![];
    for bit in (0..width).rev() {
        let power = 1u64 << bit;
        for value in [power, power - 1, power + 1] {
            if value <= max && !values.contains(&value) {
                values.push(value);
            }
        }
    }
    values
}

/// Cross axes in diagonal order, prioritizing large powers. Rotate
/// around the record at each distance to spread short prefixes across
/// fields. Only the axes for distinct widths are stored.
fn pairs(
    widths: &[u32],
    row: &mut [u64],
    high_end: bool,
    left: &mut usize,
    follow_up: usize,
    visit: Visitor<'_>,
) -> Result<bool, String> {
    let mut axes: [Vec<u64>; 65] = std::array::from_fn(|_| Vec::new());
    for &w in widths {
        let a = &mut axes[w as usize];
        if a.is_empty() {
            *a = axis(w, high_end);
        }
    }
    let at = |i: usize| &axes[widths[i] as usize];
    let n = widths.len();
    row.fill(0);
    // A sparse cluster can have several exceptions on this grid.
    // Finish the current family within the exploration allowance, stopping
    // once there are too many disagreements for point corrections.
    let mut found = 0;
    if n == 1 {
        for &x in at(0).iter().take(*left) {
            row[0] = x;
            *left -= 1;
            found += usize::from(visit(row, None)?);
            if found > 4 {
                return Ok(true);
            }
        }
        return Ok(found != 0);
    }
    // On many-field inputs leave room for the powers pass.
    let reserve = if high_end {
        left.saturating_sub(8192)
    } else {
        0
    };
    let longest = axes.iter().map(Vec::len).max().unwrap();
    for diagonal in 0..2 * longest - 1 {
        for d in 1..=n / 2 {
            let count = if d * 2 == n { d } else { n };
            for i in 0..count {
                let j = (i + d) % n;
                let (xs, ys) = (at(i), at(j));
                let low = diagonal.saturating_sub(ys.len() - 1);
                for (a, &x) in xs.iter().enumerate().take(diagonal + 1).skip(low) {
                    if *left == reserve {
                        return Ok(found != 0);
                    }
                    row[i] = x;
                    row[j] = ys[diagonal - a];
                    *left -= 1;
                    if visit(row, None)? {
                        // The small-value grid only runs on a clean sweep.
                        // Release its share once, on the first disagreement.
                        found += 1;
                        if found == 1 {
                            *left += follow_up;
                        } else if found > 4 {
                            return Ok(true);
                        }
                    }
                }
                row[i] = 0;
                row[j] = 0;
            }
        }
    }
    Ok(found != 0)
}

pub(super) fn explore(
    widths: &[u32],
    rows: &[Vec<u64>],
    limit: usize,
    mut visit: impl FnMut(&[u64], Option<u32>) -> Result<bool, String>,
) -> Result<(), String> {
    if widths.is_empty() || limit == 0 {
        return Ok(());
    }
    // Reserve two fifths of the remaining calls for small pairs on
    // wide words. Even after a hit, never exceed 46,000 proposals.
    let cap = limit.min(46_000);
    let mut left = if widths.len() == 2 && widths.iter().all(|&w| w > 8) {
        cap.min(limit * 3 / 5)
    } else {
        cap
    };
    let follow_up = cap - left;
    let mut row = vec![0; widths.len()];
    if shifts(widths, rows, &mut row, &mut left, &mut visit)? {
        return Ok(());
    }
    for sample in 0..4096.min(left) {
        for (i, (&w, x)) in widths.iter().zip(&mut row).enumerate() {
            *x = stratified(sample as u64, i, w);
        }
        left -= 1;
        if visit(&row, None)? {
            return Ok(());
        }
    }
    for high_end in [true, false] {
        if left == 0 || pairs(widths, &mut row, high_end, &mut left, follow_up, &mut visit)? {
            break;
        }
    }
    Ok(())
}
