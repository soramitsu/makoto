//! Isolate anonymous input fields by changing full records.
use std::collections::BTreeSet;

pub(crate) type Response<'a> = &'a mut dyn FnMut(&[u64]) -> Result<i128, String>;

// Compare each observed row with the same row projected onto the fields
// known so far. Bisect any discrepancy to find two records differing in
// exactly one causal field. No ranking, top-k or field names are involved.
pub(crate) fn support(
    rows: &[Vec<u64>],
    labels: &[u64],
    origin: i128,
    query: Response<'_>,
) -> Result<BTreeSet<usize>, String> {
    let mut active = BTreeSet::new();
    let mut probe = vec![0; rows[0].len()];
    loop {
        let before = active.len();
        for (row, &label) in rows.iter().zip(labels) {
            loop {
                probe.fill(0);
                for &j in &active {
                    probe[j] = row[j];
                }
                if probe == *row {
                    break;
                }
                let left = if active.is_empty() {
                    origin
                } else {
                    query(&probe)?
                };
                if left == i128::from(label) {
                    break;
                }
                let (mut lo, mut hi) = (0, row.len());
                while hi - lo > 1 {
                    let mid = (lo + hi) / 2;
                    probe[lo..mid].copy_from_slice(&row[lo..mid]);
                    let value = query(&probe)?;
                    if value == left {
                        lo = mid;
                    } else {
                        for (j, value) in probe.iter_mut().enumerate().take(mid).skip(lo) {
                            if !active.contains(&j) {
                                *value = 0;
                            }
                        }
                        hi = mid;
                    }
                }
                if !active.insert(lo) || row[lo] == 0 {
                    return Err("inconsistent scalar intervention".into());
                }
            }
        }
        // Adding a coordinate can expose previously cancelling effects.
        if before == active.len() || active.len() == probe.len() {
            return Ok(active);
        }
    }
}
