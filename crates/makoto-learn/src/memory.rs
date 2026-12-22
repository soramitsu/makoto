//! Nonparametric response memory on anonymous scalar fields. A block stores
//! observed answers, or two references to smaller blocks. Blocks can recur at
//! different input origins and output levels. No program is searched during fit.
mod fit;
mod pack;
mod render;
#[cfg(test)]
mod tests;

pub use fit::learn;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Axis {
    pub column: usize,
    pub width: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Block {
    Flat,
    // Relative to the first value, last axis varying fastest.
    Table(Vec<i128>),
    Split {
        axis: usize,
        cut: u64,
        low: usize,
        high: usize,
        delta: i128,
    },
}

#[derive(Debug, PartialEq, Eq)]
pub struct Model {
    pub axes: Vec<Axis>,
    pub output: u32,
    pub blocks: Vec<Block>,
    pub root: usize,
    pub base: i128,
    pub queries: usize,
    pub reused: usize,
}

fn limit(width: u32) -> u64 {
    u64::MAX >> (64 - width)
}

impl Model {
    /// The fitted memory answers directly. No teacher or renderer is involved.
    pub fn predict(&self, row: &[u64]) -> Option<u64> {
        let local = self
            .axes
            .iter()
            .map(|a| row.get(a.column).copied())
            .collect::<Option<Vec<_>>>()?;
        self.lookup(&local)
    }

    fn lookup(&self, values: &[u64]) -> Option<u64> {
        if values.len() != self.axes.len() || !(1..=64).contains(&self.output) {
            return None;
        }
        let mut bounds = Vec::with_capacity(values.len());
        for (a, &v) in self.axes.iter().zip(values) {
            if !(1..=64).contains(&a.width) || v > limit(a.width) {
                return None;
            }
            bounds.push((0u64, limit(a.width)));
        }
        let mut result = self.base;
        let mut node = self.root;
        loop {
            match self.blocks.get(node)? {
                Block::Flat => break,
                Block::Table(entries) => {
                    let mut i = 0usize;
                    for ((lo, hi), &v) in bounds.iter().zip(values) {
                        let n = usize::try_from(hi - lo).ok()?.checked_add(1)?;
                        i = i
                            .checked_mul(n)?
                            .checked_add(usize::try_from(v - lo).ok()?)?;
                    }
                    result = result.checked_add(*entries.get(i)?)?;
                    break;
                }
                &Block::Split {
                    axis,
                    cut,
                    low,
                    high,
                    delta,
                } => {
                    let (lo, hi) = bounds.get_mut(axis)?;
                    if cut == 0 || cut > *hi - *lo || low >= node || high >= node {
                        return None;
                    }
                    let pivot = *lo + cut;
                    if values[axis] < pivot {
                        *hi = pivot - 1;
                        node = low;
                    } else {
                        *lo = pivot;
                        result = result.checked_add(delta)?;
                        node = high;
                    }
                }
            }
        }
        let y = u64::try_from(result).ok()?;
        (y <= limit(self.output)).then_some(y)
    }
}
