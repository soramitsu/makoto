//! Integer coordinates shared by active cut discovery and source synthesis.
//! Every split operates on a single linear form or a maximum of two forms.
//! The tree can combine different directions at different depths.

use crate::{tree, Linear, Model, Sample, Tree};

mod queries;
#[cfg(test)]
mod tests;
pub use queries::{probe, Trace};

/// The coordinate is `first`, or `max(first, second)` when both are present.
/// Taking opposite forms gives a folded coordinate without signed abs overflow.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Coordinate {
    pub first: Linear,
    pub second: Option<Linear>,
}

impl Coordinate {
    pub(crate) fn value(&self, row: &[i64]) -> Option<i64> {
        let a = self.first.value(row)?;
        Some(match &self.second {
            Some(b) => a.max(b.value(row)?),
            None => a,
        })
    }
}

fn form(width: usize, terms: &[(usize, i64)]) -> Linear {
    let mut weights = vec![0; width];
    for &(i, scale) in terms {
        weights[i] = scale;
    }
    Linear { bias: 0, weights }
}

// Prefer simpler coordinates on tied training losses. Use a smaller range
// in wide problems to bound the number of columns, independent of row count.
fn directions(d: usize) -> Vec<Coordinate> {
    let mut plain = Vec::new();
    let mut bent = Vec::new();
    for i in 0..d {
        let first = form(d, &[(i, 1)]);
        plain.push(Coordinate {
            first: first.clone(),
            second: None,
        });
        bent.push(Coordinate {
            first,
            second: Some(form(d, &[(i, -1)])),
        });
    }
    let limit = if d <= 4 {
        3
    } else if d <= 8 {
        2
    } else {
        1
    };
    for degree in 2..=2 * limit {
        for a in 1..=limit {
            let b = degree - a;
            if !(1..=limit).contains(&b) || (a == b && a != 1) {
                continue;
            }
            for i in 0..d {
                for j in i + 1..d {
                    for sign in [1, -1] {
                        let first = form(d, &[(i, a), (j, sign * b)]);
                        plain.push(Coordinate {
                            first: first.clone(),
                            second: None,
                        });
                        bent.push(Coordinate {
                            first,
                            second: Some(form(d, &[(i, -a), (j, -sign * b)])),
                        });
                    }
                }
            }
        }
    }
    for i in 0..d {
        for j in i + 1..d {
            for sign in [1, -1] {
                bent.push(Coordinate {
                    first: form(d, &[(i, sign)]),
                    second: Some(form(d, &[(j, sign)])),
                });
            }
        }
    }
    plain.extend(bent);
    plain
}

// Learn an additional direction directly from the observed class ordering.
// For every high/low pair the normal must satisfy a*dx + b*dy > 0.
// Given a, intersect the exact integer intervals for b. Try either orientation
// and prefer a short normal. The same constraints also inform acquisition.
fn normals(low: &[&[i64]], high: &[&[i64]]) -> Vec<(i64, i64)> {
    let mut differences = Vec::new();
    for u in high {
        for v in low {
            differences.push((u[0] - v[0], u[1] - v[1]));
        }
    }
    let mut directions = Vec::new();
    for a in -64i64..=64 {
        let (mut lower, mut upper) = (-64, 64);
        for &(dx, dy) in &differences {
            if dy > 0 {
                lower = lower.max((-a * dx).div_euclid(dy) + 1);
            } else if dy < 0 {
                upper = upper.min((a * dx - 1).div_euclid(-dy));
            } else if a * dx <= 0 {
                lower = 65;
            }
            if lower > upper {
                break;
            }
        }
        for b in lower..=upper {
            if primitive(a, b) {
                directions.push((a, b));
            }
        }
    }
    directions
}

fn primitive(a: i64, b: i64) -> bool {
    let (mut x, mut y) = (a.abs(), b.abs());
    while y != 0 {
        (x, y) = (y, x % y);
    }
    x == 1
}

// A band can put the second class on both sides of the first. Keep the
// order of the two classes, including when the first response is outside.
struct Separator {
    a: i64,
    b: i64,
    folded: bool,
    // Inclusive limits of the empty gap, in order of observation.
    first: i64,
    second: i64,
}

impl Separator {
    fn project(&self, x: &[i64]) -> i64 {
        let z = self.a * x[0] + self.b * x[1];
        if self.folded {
            z.abs()
        } else {
            z
        }
    }

    fn fit(a: i64, b: i64, folded: bool, low: &[&[i64]], high: &[&[i64]]) -> Option<Self> {
        let mut s = Self {
            a,
            b,
            folded,
            first: 0,
            second: 0,
        };
        let range = |rows: &[&[i64]]| {
            rows.iter().fold((i64::MAX, i64::MIN), |(min, max), x| {
                let z = s.project(x);
                (min.min(z), max.max(z))
            })
        };
        let (l0, l1) = range(low);
        let (h0, h1) = range(high);
        (s.first, s.second) = if l1 < h0 {
            (l1, h0)
        } else if h1 < l0 {
            (l0, h1)
        } else {
            return None;
        };
        Some(s)
    }
}

fn separators(low: &[&[i64]], high: &[&[i64]]) -> Vec<Separator> {
    let mut fits: Vec<_> = normals(low, high)
        .into_iter()
        .filter_map(|(a, b)| Separator::fit(a, b, false, low, high))
        .collect();
    // For |a*x+b*y| the overall sign is immaterial. Search a smaller box
    // because the two classes need not have linearly separable preimages.
    for a in 0..=16 {
        for b in -16..=16 {
            if (a > 0 || b > 0) && primitive(a, b) {
                if let Some(s) = Separator::fit(a, b, true, low, high) {
                    fits.push(s);
                }
            }
        }
    }
    fits
}

fn separator(rows: &[Sample]) -> Option<Coordinate> {
    if rows[0].x.len() != 2 || rows.len() > crate::geometry::MAX_PROBES {
        return None;
    }
    let low = rows.iter().map(|s| s.y).min()?;
    let high = rows.iter().map(|s| s.y).max()?;
    if low == high || rows.iter().any(|s| s.y != low && s.y != high) {
        return None;
    }
    let points = |y| {
        rows.iter()
            .filter(|s| s.y == y)
            .map(|s| s.x.as_slice())
            .collect::<Vec<_>>()
    };
    let s = separators(&points(low), &points(high))
        .into_iter()
        .min_by_key(|s| (s.folded, s.a.abs() + s.b.abs(), s.a, s.b))?;
    Some(Coordinate {
        first: form(2, &[(0, s.a), (1, s.b)]),
        second: s.folded.then(|| form(2, &[(0, -s.a), (1, -s.b)])),
    })
}

pub(crate) fn path(rows: &[Sample], depths: &[usize]) -> Vec<Model> {
    let mut axes = directions(rows[0].x.len());
    if let Some(extra) = separator(rows) {
        axes.push(extra);
    }
    // Inputs were validated by search. A pair of 32-bit values with weights
    // at most 64, including its range and differences, fits comfortably in i64.
    let projected: Vec<_> = rows
        .iter()
        .map(|s| Sample {
            x: axes
                .iter()
                .map(|axis| axis.value(&s.x).expect("bounded integer projection"))
                .collect(),
            y: s.y,
        })
        .collect();
    tree::path(&projected, depths)
        .into_iter()
        .map(|mut tree| {
            let mut coordinates = Vec::new();
            remap(&mut tree, &axes, &mut coordinates);
            Model::Geometry { coordinates, tree }
        })
        .collect()
}

// Keep only the coordinates read by this particular pruned tree.
fn remap(tree: &mut Tree, axes: &[Coordinate], kept: &mut Vec<Coordinate>) {
    if let Tree::Split {
        feature,
        left,
        right,
        ..
    } = tree
    {
        let axis = &axes[*feature];
        *feature = kept.iter().position(|c| c == axis).unwrap_or_else(|| {
            kept.push(axis.clone());
            kept.len() - 1
        });
        remap(left, axes, kept);
        remap(right, axes, kept);
    }
}
