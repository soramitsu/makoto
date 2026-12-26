//! Least-squares boosting with shallow CART partitions. During training,
//! retain fractional residuals so that a contrast of -0.5 versus +0.5
//! survives as a unit step. Only the final integer leaves enter a model.
use crate::{tree, Model, Sample, Tree};

const SCALE: i64 = 64;
const SWEEPS: usize = 8;
type Leaves = [i64; 4];

// Each training leaf holds its slot index. Save the assignments so refitting
// a previous tree takes one pass over the residuals and no further sorting.
struct Stage {
    layout: Tree,
    slots: Vec<usize>,
    counts: Leaves,
}

fn grow(rows: &mut [&Sample], depth: usize, next: &mut i64) -> Tree {
    if depth > 0 && rows.iter().any(|s| s.y != rows[0].y) {
        if let Some((feature, threshold, cut)) = tree::partition(rows) {
            let (left, right) = rows.split_at_mut(cut);
            return Tree::Split {
                feature,
                threshold,
                left: Box::new(grow(left, depth - 1, next)),
                right: Box::new(grow(right, depth - 1, next)),
            };
        }
    }
    *next += 1;
    Tree::Leaf(*next - 1)
}

impl Stage {
    fn fit(rows: &[Sample], depth: usize) -> Option<Self> {
        let mut sorted: Vec<_> = rows.iter().collect();
        let layout = grow(&mut sorted, depth, &mut 0);
        if matches!(layout, Tree::Leaf(_)) {
            return None;
        }
        let mut counts = [0; 4];
        let slots = rows
            .iter()
            .map(|s| {
                let j = layout.predict(&s.x).expect("observed coordinate") as usize;
                counts[j] += 1;
                j
            })
            .collect();
        Some(Self {
            layout,
            slots,
            counts,
        })
    }
}

// Prefer no update on half-unit ties. Unused slots have count zero.
fn nearest(sum: i64, count: i64) -> i64 {
    if count == 0 {
        return 0;
    }
    sum.signum() * ((sum.abs() + (count - 1) / 2) / count)
}

// Fit the newest tree to the residual, then revisit the older trees.
// Adding the nearest mean residual per leaf minimizes the squared error
// with the other trees held fixed. Stop when a full sweep changes nothing.
fn refit(stages: &[Stage], values: &mut [Leaves], errors: &mut [i64]) -> bool {
    for sweep in 0..SWEEPS {
        let mut changed = false;
        for (stage, leaves) in stages.iter().zip(&mut *values).rev() {
            let mut delta = [0; 4];
            for (&slot, &e) in stage.slots.iter().zip(errors.iter()) {
                delta[slot] += e;
            }
            for j in 0..4 {
                delta[j] = nearest(delta[j], stage.counts[j]);
                leaves[j] += delta[j];
            }
            if delta != [0; 4] {
                changed = true;
                for (&slot, e) in stage.slots.iter().zip(&mut *errors) {
                    *e -= delta[slot];
                }
            }
        }
        if !changed {
            return sweep != 0;
        }
    }
    true
}

fn materialize(layout: &Tree, values: Leaves) -> Tree {
    match layout {
        Tree::Leaf(index) => Tree::Leaf(values[*index as usize]),
        Tree::Split {
            feature,
            threshold,
            left,
            right,
        } => {
            let left = materialize(left, values);
            let right = materialize(right, values);
            if left == right {
                left
            } else {
                Tree::Split {
                    feature: *feature,
                    threshold: *threshold,
                    left: Box::new(left),
                    right: Box::new(right),
                }
            }
        }
    }
}

fn quantize(rows: &[Sample], stages: &[Stage], values: &[Leaves]) -> Model {
    // A common offset of a tree is interchangeable with the bias. Round
    // differences from its first leaf, then refit on the integer lattice.
    let mut errors: Vec<_> = rows.iter().map(|s| s.y).collect();
    let mut rounded: Vec<_> = values
        .iter()
        .map(|v| v.map(|y| nearest(y - v[0], SCALE)))
        .collect();
    for (stage, leaves) in stages.iter().zip(&rounded) {
        for (&slot, e) in stage.slots.iter().zip(&mut errors) {
            *e -= leaves[slot];
        }
    }
    refit(stages, &mut rounded, &mut errors);
    // For fixed integer steps the midpoint minimizes the worst absolute
    // residual. Fold each tree's constant part into that single intercept.
    let low = *errors.iter().min().unwrap();
    let high = *errors.iter().max().unwrap();
    let mut bias = low + (high - low) / 2;
    let mut trees = Vec::new();
    for (stage, leaves) in stages.iter().zip(rounded) {
        bias += leaves[0];
        let tree = materialize(&stage.layout, leaves.map(|v| v - leaves[0]));
        if tree != Tree::Leaf(0) {
            trees.push(tree);
        }
    }
    Model::Boosted { bias, trees }
}

/// Grow one path for increasing tree budgets. Each budget snapshots its
/// own refit before any subsequent trees can change the leaf values.
pub(crate) fn path(rows: &[Sample], depth: usize, limits: &[usize]) -> Vec<Option<Model>> {
    debug_assert!((1..=2).contains(&depth));
    debug_assert!(limits.is_sorted() && limits.iter().all(|&n| n <= 8));
    // The caller validates 32-bit labels. Each fixed-point update can only
    // decrease the residual norm, hence every subset sum stays bounded by
    // n * 2^32 * SCALE (<= 2^54 even for 65,536 rows). This leaves room
    // for the CART scorer's squared sums shifted by 16 bits in i128.
    let mut data = rows.to_vec();
    let mut errors: Vec<_> = rows.iter().map(|s| s.y * SCALE).collect();
    let mut stages = Vec::new();
    let mut values = Vec::new();
    let mut stopped = false;
    limits
        .iter()
        .map(|&limit| {
            while !stopped && stages.len() < limit {
                for (s, &e) in data.iter_mut().zip(&errors) {
                    s.y = e;
                }
                let Some(stage) = Stage::fit(&data, depth) else {
                    stopped = true;
                    break;
                };
                stages.push(stage);
                values.push([0; 4]);
                stopped = !refit(&stages, &mut values, &mut errors);
            }
            Some(quantize(rows, &stages, &values))
        })
        .collect()
}

#[cfg(test)]
mod tests;
