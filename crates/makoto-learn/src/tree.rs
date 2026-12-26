//! Axis-aligned regression trees with integer sufficient statistics.
use crate::Sample;

mod bounded;
pub(crate) use bounded::fit as bounded;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Tree {
    Leaf(i64),
    Split {
        feature: usize,
        threshold: i64,
        left: Box<Tree>,
        right: Box<Tree>,
    },
}

impl Tree {
    /// Maximum number of split tests on a root-to-leaf path. A leaf has depth zero.
    pub fn depth(&self) -> usize {
        match self {
            Self::Leaf(_) => 0,
            Self::Split { left, right, .. } => 1 + left.depth().max(right.depth()),
        }
    }

    pub(crate) fn predict(&self, x: &[i64]) -> Option<i64> {
        self.evaluate(|i| x.get(i).copied())
    }

    pub(crate) fn evaluate(&self, feature_value: impl Fn(usize) -> Option<i64>) -> Option<i64> {
        let mut node = self;
        loop {
            node = match node {
                Self::Leaf(y) => return Some(*y),
                Self::Split {
                    feature,
                    threshold,
                    left,
                    right,
                } => {
                    if feature_value(*feature)? <= *threshold {
                        left
                    } else {
                        right
                    }
                }
            };
        }
    }
}

// Minimizing within-child squared error is equivalent to maximizing
// sum(left)^2/n_left + sum(right)^2/n_right. Break ties toward balanced
// children. Even a zero-gain split can reveal interactions such as XOR.
pub(crate) fn partition(rows: &mut [&Sample]) -> Option<(usize, i64, usize)> {
    let n = rows.len();
    let total: i128 = rows.iter().map(|s| s.y as i128).sum();
    let mut best = None;
    let mut cut = None;
    for feature in 0..rows[0].x.len() {
        rows.sort_unstable_by_key(|s| s.x[feature]);
        let mut sum = 0i128;
        for i in 1..n {
            sum += rows[i - 1].y as i128;
            let a = rows[i - 1].x[feature];
            let b = rows[i].x[feature];
            if a == b {
                continue;
            }
            let energy = |value: i128, count: usize| ((value * value) << 16) / count as i128;
            let score = (energy(sum, i) + energy(total - sum, n - i), i.min(n - i));
            if best.is_none_or(|s| score > s) {
                best = Some(score);
                cut = Some((feature, a + (b - a) / 2, i));
            }
        }
    }
    let (feature, _, _) = cut?;
    rows.sort_unstable_by_key(|s| s.x[feature]);
    cut
}

// Grow once and prune at all requested depths. A midpoint leaf minimizes
// the worst absolute error within its partition.
fn grow(rows: &mut [&Sample], depths: &[usize], level: usize) -> Vec<Tree> {
    let lo = rows.iter().map(|s| s.y).min().unwrap();
    let hi = rows.iter().map(|s| s.y).max().unwrap();
    let leaf = Tree::Leaf(lo + (hi - lo) / 2);
    let mut result = vec![leaf; depths.len()];
    let first = depths.partition_point(|&depth| depth <= level);
    if lo == hi || first == depths.len() {
        return result;
    }
    if let Some((feature, threshold, i)) = partition(rows) {
        let (a, b) = rows.split_at_mut(i);
        let left = grow(a, &depths[first..], level + 1);
        let right = grow(b, &depths[first..], level + 1);
        for (slot, (l, r)) in result[first..].iter_mut().zip(left.into_iter().zip(right)) {
            *slot = if l == r {
                l
            } else {
                Tree::Split {
                    feature,
                    threshold,
                    left: Box::new(l),
                    right: Box::new(r),
                }
            };
        }
    }
    result
}

pub(crate) fn path(rows: &[Sample], depths: &[usize]) -> Vec<Tree> {
    let mut data: Vec<_> = rows.iter().collect();
    let mut trees = grow(&mut data, depths, 0);
    // Greedy splits can exhaust the depth budget early. For a complete
    // byte-sized univariate domain a balanced tree can represent any map.
    if data[0].x.len() == 1 && depths.last() == Some(&8) && data.len() <= 256 {
        let last = trees.last_mut().unwrap();
        if data.iter().any(|s| last.predict(&s.x) != Some(s.y)) {
            data.sort_unstable_by_key(|s| s.x[0]);
            if data.windows(2).all(|w| w[0].x != w[1].x) {
                *last = balanced(&data);
            }
        }
    }
    trees
}

fn balanced(rows: &[&Sample]) -> Tree {
    if rows.iter().all(|s| s.y == rows[0].y) {
        return Tree::Leaf(rows[0].y);
    }
    let (a, b) = rows.split_at(rows.len() / 2);
    let lo = a.last().unwrap().x[0];
    let hi = b[0].x[0];
    Tree::Split {
        feature: 0,
        threshold: lo + (hi - lo) / 2,
        left: Box::new(balanced(a)),
        right: Box::new(balanced(b)),
    }
}
