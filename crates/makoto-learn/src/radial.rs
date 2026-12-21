//! Infer the center, even power and number of cuts of a radial function.
//! For a fixed coordinate the fewest possible thresholds are exactly the
//! label changes in ascending score order. Equal scores must agree.

use crate::{Bounds, Model, Sample};

mod queries;
#[cfg(test)]
mod tests;
pub use queries::subunit::{
    clipped_order, probe_subunit, probe_subunit_with_order, subunit_order, BandStep, BandTrace,
    MAX_BAND_PROBES, MAX_CLIPPED_PROBES,
};
pub use queries::{probe, Check, Trace};

type Point = [i64; 2];
const DEGREES: [u32; 3] = [2, 4, 6];
const MAX_CUTS: usize = 6;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cut {
    pub center: Point,
    pub degree: u32,
    /// Inclusive upper ends. The final interval extends to infinity.
    pub thresholds: Vec<i64>,
    pub values: Vec<i64>,
}

impl Cut {
    pub(crate) fn valid(&self) -> bool {
        DEGREES.contains(&self.degree)
            && self.thresholds.len() <= MAX_CUTS
            && self.values.len() == self.thresholds.len() + 1
            && self.thresholds.windows(2).all(|w| w[0] < w[1])
    }
    pub(crate) fn predict(&self, row: &[i64]) -> Option<i64> {
        let [x, y] = *row else { return None };
        if !self.valid() {
            return None;
        }
        let power = |v: i64, c| v.checked_sub(c)?.checked_pow(self.degree);
        let score = power(x, self.center[0])?.checked_add(power(y, self.center[1])?)?;
        self.values
            .get(self.thresholds.partition_point(|&t| t < score))
            .copied()
    }
}

/// Search arithmetic uses offsets at most 255. Even 2 * 255^6 fits in i64.
pub fn domain(inputs: &[Bounds]) -> Result<(), String> {
    crate::conic::domain(inputs)
        .map_err(|_| "radial requires two integer features with at most 256 values each".into())
}

fn midpoint(inputs: &[Bounds]) -> Point {
    std::array::from_fn(|i| inputs[i].min + (inputs[i].max - inputs[i].min) / 2)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Axis {
    center: Point,
    degree: u32,
}

impl Axis {
    fn score(self, [x, y]: Point) -> i64 {
        let u = (x - self.center[0]).pow(2);
        let v = (y - self.center[1]).pow(2);
        match self.degree {
            2 => u + v,
            4 => u * u + v * v,
            6 => u * u * u + v * v * v,
            _ => unreachable!(),
        }
    }
}

fn axes(inputs: &[Bounds]) -> impl Iterator<Item = Axis> + '_ {
    DEGREES.into_iter().flat_map(move |degree| {
        (inputs[0].min..=inputs[0].max).flat_map(move |x| {
            (inputs[1].min..=inputs[1].max).map(move |y| Axis {
                center: [x, y],
                degree,
            })
        })
    })
}

#[derive(Default)]
struct Data {
    points: Vec<(Point, usize)>,
    values: Vec<i64>,
}

impl Data {
    fn push(&mut self, p: Point, y: i64) -> Option<()> {
        let k = self.values.iter().position(|&v| v == y).unwrap_or_else(|| {
            self.values.push(y);
            self.values.len() - 1
        });
        if k > MAX_CUTS {
            return None;
        }
        self.points.push((p, k));
        Some(())
    }
}

// Find successive changes without sorting the entire row set per center.
// Starting at the minimum, jump to the least score of a different label
// at or above the current score. A zero-length jump is a contradiction.
fn changes(items: &[(i64, usize)], limit: usize) -> Option<usize> {
    let &(mut score, mut class) = items.iter().min_by_key(|item| item.0)?;
    for n in 0..=limit {
        let mut next = i64::MAX;
        let mut label = class;
        for &(z, y) in items {
            if y != class && z >= score && z < next {
                next = z;
                label = y;
            }
        }
        if next == i64::MAX {
            return Some(n);
        }
        if next == score {
            return None;
        }
        score = next;
        class = label;
    }
    None
}

fn cost(axis: Axis, data: &Data, limit: usize, scratch: &mut Vec<(i64, usize)>) -> Option<usize> {
    scratch.clear();
    // Prefix counts are lower bounds. Reject poor coordinates before
    // scoring a large, fully observed grid for each of them.
    let mut end = 16;
    loop {
        end = end.min(data.points.len());
        let points = &data.points[scratch.len()..end];
        scratch.extend(points.iter().map(|&(p, y)| (axis.score(p), y)));
        let n = changes(scratch, limit)?;
        if end == data.points.len() {
            return Some(n);
        }
        end *= 8;
    }
}

struct Gap {
    lo: i64,
    hi: i64,
    left: usize,
    right: usize,
}

struct Profile {
    axis: Axis,
    first: usize,
    gaps: Vec<Gap>,
}

impl Profile {
    fn new(axis: Axis, data: &Data) -> Self {
        let mut rows: Vec<_> = data
            .points
            .iter()
            .map(|&(p, y)| (axis.score(p), y))
            .collect();
        rows.sort_unstable();
        let mut gaps = Vec::new();
        for w in rows.windows(2) {
            let [(lo, left), (hi, right)] = [w[0], w[1]];
            if left != right {
                debug_assert!(lo < hi);
                gaps.push(Gap {
                    lo,
                    hi,
                    left,
                    right,
                });
            }
        }
        Self {
            axis,
            first: rows[0].1,
            gaps,
        }
    }
    fn model(&self, data: &Data) -> Model {
        let mut thresholds = Vec::new();
        let mut values = vec![data.values[self.first]];
        for gap in &self.gaps {
            thresholds.push(gap.lo);
            values.push(data.values[gap.right]);
        }
        Model::Radial(Cut {
            center: self.axis.center,
            degree: self.axis.degree,
            thresholds,
            values,
        })
    }
}

pub(crate) fn fit(rows: &[Sample], inputs: &[Bounds]) -> Option<Model> {
    let mut data = Data::default();
    for r in rows {
        data.push([r.x[0], r.x[1]], r.y)?;
    }
    if data.values.len() == 1 {
        return Some(Model::Constant(data.values[0]));
    }
    let middle = midpoint(inputs);
    let mut best = None;
    let mut limit = MAX_CUTS;
    let mut scratch = Vec::with_capacity(rows.len());
    for axis in axes(inputs) {
        let Some(n) = cost(axis, &data, limit, &mut scratch) else {
            continue;
        };
        let dist = (axis.center[0] - middle[0]).pow(2) + (axis.center[1] - middle[1]).pow(2);
        let key = (n, dist != 0, axis.degree, dist);
        if best.is_none_or(|(k, _)| key < k) {
            best = Some((key, axis));
            limit = n;
            if n == data.values.len() - 1 && dist == 0 && axis.degree == 2 {
                break;
            }
        }
    }
    Some(Profile::new(best?.1, &data).model(&data))
}
