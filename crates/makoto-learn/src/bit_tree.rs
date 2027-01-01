//! Exact binary decision trees over unsigned observations. Every output bit
//! can read every bit of every input. No field names or source code enter fit.

mod emit;

use std::collections::BTreeSet;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Bit {
    pub column: usize,
    pub bit: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Tree {
    Leaf(bool),
    Split {
        test: Bit,
        low: Box<Tree>,
        high: Box<Tree>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Forest {
    /// Least significant output bit first.
    pub trees: Vec<Tree>,
}

impl Forest {
    pub fn predict(&self, row: &[u64]) -> Option<u64> {
        if !(1..=64).contains(&self.trees.len()) {
            return None;
        }
        let mut result = 0;
        for (i, mut tree) in self.trees.iter().enumerate() {
            loop {
                match tree {
                    Tree::Leaf(value) => {
                        result |= u64::from(*value) << i;
                        break;
                    }
                    Tree::Split { test, low, high } => {
                        tree = if row.get(test.column)?.checked_shr(test.bit)? & 1 == 0 {
                            low
                        } else {
                            high
                        };
                    }
                }
            }
        }
        Some(result)
    }

    pub fn active(&self) -> Vec<Bit> {
        fn visit(tree: &Tree, bits: &mut BTreeSet<Bit>) {
            if let Tree::Split { test, low, high } = tree {
                bits.insert(*test);
                visit(low, bits);
                visit(high, bits);
            }
        }
        let mut bits = BTreeSet::new();
        for tree in &self.trees {
            visit(tree, &mut bits);
        }
        bits.into_iter().collect()
    }
}

struct Trainer {
    bits: Vec<Bit>,
    // Each input bit owns a contiguous bitmap over all observation indices.
    columns: Vec<u64>,
    splits_left: usize,
    scans_left: usize,
}

fn count(mask: &[u64]) -> u128 {
    mask.iter().map(|x| x.count_ones()).sum::<u32>() as u128
}

impl Trainer {
    fn grow(&mut self, active: &[u64], labels: &[u64], depth: usize) -> Result<Tree, String> {
        let positive: Vec<_> = active.iter().zip(labels).map(|(a, b)| a & b).collect();
        let n = count(active);
        let p = count(&positive);
        if p == 0 || p == n {
            return Ok(Tree::Leaf(p != 0));
        }
        if depth == 32 || self.splits_left == 0 || self.scans_left < self.columns.len() {
            return Err("bit tree exceeded the depth, split or scan budget".into());
        }
        self.splits_left -= 1;
        self.scans_left -= self.columns.len();

        let mut best = None;
        for (i, feature) in self.columns.chunks_exact(active.len()).enumerate() {
            let mut high = 0u32;
            let mut hits = 0u32;
            for ((&bits, &mask), &yes) in feature.iter().zip(active).zip(&positive) {
                high += (bits & mask).count_ones();
                hits += (bits & yes).count_ones();
            }
            let h = u128::from(high);
            if h == 0 || h == n {
                continue;
            }
            // Binary Gini reduction up to a factor constant at this node.
            // Cross-products fit u128 for n <= 2^16. Prefer balance on ties,
            // then the first bit. A zero-gain split can expose interactions.
            let num = (n * u128::from(hits)).abs_diff(p * h).pow(2);
            let den = h * (n - h);
            if best.is_none_or(|(_, a, b)| (num * b, den) > (a * den, b)) {
                best = Some((i, num, den));
            }
        }
        let (i, _, _) = best.ok_or("identical input rows have conflicting outputs")?;
        let start = i * active.len();
        let mut low = Vec::with_capacity(active.len());
        let mut high = Vec::with_capacity(active.len());
        for (&mask, &bits) in active.iter().zip(&self.columns[start..]) {
            low.push(mask & !bits);
            high.push(mask & bits);
        }
        Ok(Tree::Split {
            test: self.bits[i],
            low: Box::new(self.grow(&low, labels, depth + 1)?),
            high: Box::new(self.grow(&high, labels, depth + 1)?),
        })
    }
}

/// Fit every supplied observation exactly or return an error. The additional
/// guarantees for unseen inputs come from the caller's validation and proofs.
pub fn fit(
    rows: &[Vec<u64>],
    widths: &[u32],
    outputs: &[u64],
    output_width: u32,
) -> Result<Forest, String> {
    check(rows, widths, outputs, output_width)?;
    fit_checked(
        rows,
        widths,
        outputs,
        output_width,
        &(0..rows.len()).collect::<Vec<_>>(),
    )
}

// Validate once before any data-dependent screening or candidate fits.
pub(crate) fn check(
    rows: &[Vec<u64>],
    widths: &[u32],
    outputs: &[u64],
    output_width: u32,
) -> Result<(), String> {
    if !(1..=65536).contains(&rows.len())
        || outputs.len() != rows.len()
        || !(1..=131072).contains(&widths.len())
        || !(1..=64).contains(&output_width)
        || widths.iter().any(|w| !(1..=64).contains(w))
    {
        return Err("bit trees require 1..=65536 rows and widths in 1..=64".into());
    }
    let words = rows.len().div_ceil(64);
    let size = widths.iter().sum::<u32>() as usize;
    if size > 131072 || size > (1 << 23) / words {
        return Err("bit trees support 131072 input bits and 64 MiB of packed columns".into());
    }
    let fits = |v: u64, w: u32| v.leading_zeros() >= 64 - w;
    if outputs.iter().any(|&y| !fits(y, output_width)) {
        return Err("output exceeds its declared width".into());
    }
    for row in rows {
        if row.len() != widths.len() {
            return Err("row length disagrees with the declared columns".into());
        }
        if row.iter().zip(widths).any(|(&v, &w)| !fits(v, w)) {
            return Err("input exceeds its declared width".into());
        }
    }
    Ok(())
}

// Pack only selected rows. This keeps the wide training matrix shared
// between initial fits and the refit, even near the memory limit.
pub(crate) fn fit_checked(
    rows: &[Vec<u64>],
    widths: &[u32],
    outputs: &[u64],
    output_width: u32,
    indices: &[usize],
) -> Result<Forest, String> {
    let words = indices.len().div_ceil(64);
    let size = widths.iter().sum::<u32>() as usize;
    let bits = widths
        .iter()
        .enumerate()
        .flat_map(|(column, &width)| (0..width).map(move |bit| Bit { column, bit }))
        .collect();
    let mut columns = vec![0u64; size * words];
    for (i, &index) in indices.iter().enumerate() {
        let mut base = 0;
        for (mut value, &width) in rows[index].iter().copied().zip(widths) {
            while value != 0 {
                let j = base + value.trailing_zeros() as usize;
                columns[j * words + i / 64] |= 1 << (i % 64);
                value &= value - 1;
            }
            base += width as usize;
        }
    }
    let mut trainer = Trainer {
        bits,
        columns,
        splits_left: 4096,
        scans_left: 1 << 30,
    };
    let mut active = vec![u64::MAX; words];
    active[words - 1] >>= words * 64 - indices.len();
    let mut trees = Vec::new();
    for bit in 0..output_width {
        let mut labels = vec![0; words];
        for (i, &index) in indices.iter().enumerate() {
            labels[i / 64] |= ((outputs[index] >> bit) & 1) << (i % 64);
        }
        trees.push(trainer.grow(&active, &labels, 0)?);
    }
    Ok(Forest { trees })
}
