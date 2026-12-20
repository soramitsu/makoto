//! Learn a centered quadratic coordinate from two observed classes.
//!
//! For a fixed curvature and two points u, v from opposite classes, the
//! condition Q(u - center) < Q(v - center) is linear in the unknown center.
//! Keep exact integer intervals for its second coordinate. Query selection
//! and the final source fit use the same constraints, with no teacher access
//! during fitting.

use crate::{Bounds, Model, Sample};

mod queries;
#[cfg(test)]
mod tests;
pub use queries::{probe, Trace};

type Point = [i64; 2];
type Form = [i64; 3];

/// One threshold on a learned quadratic form. Coefficients multiply the
/// two centered squares and their product, in xx, xy, yy order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cut {
    pub center: Point,
    pub weights: Form,
    pub threshold: i64,
    pub below: i64,
    pub above: i64,
}

impl Cut {
    pub(crate) fn predict(&self, row: &[i64]) -> Option<i64> {
        let [x, y] = *row else { return None };
        let x = x.checked_sub(self.center[0])?;
        let y = y.checked_sub(self.center[1])?;
        let mut value = 0i64;
        for ((u, v), w) in [(x, x), (x, y), (y, y)].into_iter().zip(self.weights) {
            if w != 0 {
                value = value.checked_add(u.checked_mul(v)?.checked_mul(w)?)?;
            }
        }
        Some(if value <= self.threshold {
            self.below
        } else {
            self.above
        })
    }
}

/// Validate the two input coordinate ranges before querying the teacher.
pub fn domain(inputs: &[Bounds]) -> Result<(), String> {
    if inputs.len() != 2
        || inputs.iter().any(|b| {
            b.min < i32::MIN as i64
                || b.max > u32::MAX as i64
                || b.max < b.min
                || b.max - b.min > 255
        })
    {
        return Err("conic requires two integer features with at most 256 values each".into());
    }
    Ok(())
}

fn difference(p: Point, c: Point) -> Point {
    [p[0] - c[0], p[1] - c[1]]
}

fn midpoint(inputs: &[Bounds]) -> Point {
    std::array::from_fn(|i| inputs[i].min + (inputs[i].max - inputs[i].min) / 2)
}

// All search arithmetic uses offsets <= 255 and |a|+|b|+|c| <= 6.
// Prediction and source emission separately check arbitrary public models.
fn value([a, b, c]: Form, [x, y]: Point) -> i64 {
    a * x * x + b * x * y + c * y * y
}

fn forms() -> Vec<Form> {
    let mut forms = Vec::new();
    for a in -6i64..=6 {
        for b in -6i64..=6 {
            for c in -6i64..=6 {
                let norm = a.abs() + b.abs() + c.abs();
                if norm > 6 || 4 * a * c == b * b {
                    continue;
                }
                if (2..=6).any(|k| a % k == 0 && b % k == 0 && c % k == 0) {
                    continue;
                }
                forms.push([a, b, c]);
            }
        }
    }
    // Prefer isotropic coordinates first, followed by low integer complexity.
    // Both signs are needed because the first label can be on either side.
    forms.sort_by_key(|&[a, b, c]| (a != c || b != 0, a.abs() + b.abs() + c.abs(), b.abs()));
    forms
}

/// Every y in [lo,hi] gives a feasible center with this x and curvature.
#[derive(Clone, Copy)]
struct Strip {
    form: Form,
    x: i64,
    lo: i64,
    hi: i64,
}

impl Strip {
    fn len(&self) -> usize {
        (self.hi - self.lo + 1) as usize
    }

    // Move the origin to (self.x, self.lo). For h = center_y - self.lo,
    // z(v) - z(u) = difference_at_origin - h * slope. Strict integer
    // separation is equivalent to h * slope <= difference_at_origin - 1.
    fn restrict(&mut self, lower: Point, upper: Point) -> bool {
        let origin = [self.x, self.lo];
        let u = difference(lower, origin);
        let v = difference(upper, origin);
        let [_, b, c] = self.form;
        let bound = value(self.form, v) - value(self.form, u) - 1;
        let slope = b * (v[0] - u[0]) + 2 * c * (v[1] - u[1]);
        if slope > 0 {
            self.hi = self.hi.min(self.lo + bound.div_euclid(slope));
        } else if slope < 0 {
            self.lo += (-bound.div_euclid(-slope)).max(0);
        } else if bound < 0 {
            return false;
        }
        self.lo <= self.hi
    }
}

struct Space {
    strips: Vec<Strip>,
    // The signed form places the first response strictly below the second.
    classes: [Vec<Point>; 2],
}

impl Space {
    fn new(inputs: &[Bounds]) -> Self {
        let mut strips = Vec::new();
        for form in forms() {
            for x in inputs[0].min..=inputs[0].max {
                strips.push(Strip {
                    form,
                    x,
                    lo: inputs[1].min,
                    hi: inputs[1].max,
                });
            }
        }
        Self {
            strips,
            classes: [Vec::new(), Vec::new()],
        }
    }

    fn observe(&mut self, p: Point, class: usize) {
        for &other in &self.classes[1 - class] {
            let (low, high) = if class == 0 { (p, other) } else { (other, p) };
            self.strips.retain_mut(|strip| strip.restrict(low, high));
            if self.strips.is_empty() {
                break;
            }
        }
        self.classes[class].push(p);
    }

    fn count(&self) -> usize {
        self.strips.iter().map(Strip::len).sum()
    }
}

#[derive(Clone, Copy)]
struct Gap {
    form: Form,
    center: Point,
    lo: i64,
    hi: i64,
}

impl Gap {
    fn new(form: Form, center: Point, classes: &[Vec<Point>; 2]) -> Self {
        let z = |&p| value(form, difference(p, center));
        Self {
            form,
            center,
            lo: classes[0].iter().map(z).max().expect("first class"),
            hi: classes[1].iter().map(z).min().expect("second class"),
        }
    }

    fn model(self, labels: [i64; 2]) -> Model {
        // Canonicalize the overall sign, retaining the largest measured
        // coordinate of the lower class as the inclusive threshold.
        let flip = self.form.iter().find(|&&w| w != 0).is_some_and(|&w| w < 0);
        Model::Conic(Cut {
            weights: if flip {
                self.form.map(|w| -w)
            } else {
                self.form
            },
            center: self.center,
            threshold: if flip { -self.hi } else { self.lo },
            below: labels[usize::from(flip)],
            above: labels[usize::from(!flip)],
        })
    }
}

pub(crate) fn fit(rows: &[Sample], inputs: &[Bounds]) -> Option<Model> {
    let first = rows[0].y;
    let Some(second) = rows.iter().find(|r| r.y != first).map(|r| r.y) else {
        return Some(Model::Constant(first));
    };
    let mut classes = [Vec::new(), Vec::new()];
    for r in rows {
        if r.y != first && r.y != second {
            return None;
        }
        classes[usize::from(r.y != first)].push([r.x[0], r.x[1]]);
    }
    let mut space = Space::new(inputs);
    // Alternate classes to prune early on imbalanced data. On large refits
    // check the remaining points directly instead of forming all pairs.
    for i in 0..classes[0].len().max(classes[1].len()).min(64) {
        for (class, points) in classes.iter().enumerate() {
            if let Some(&p) = points.get(i) {
                space.observe(p, class);
            }
        }
        if space.count() <= 64 {
            break;
        }
    }
    // Within a curvature try the center of the declared box first.
    // Otherwise prefer the widest observed gap between the classes.
    let center = midpoint(inputs);
    let preference = |g: Gap| (g.center == center, g.hi - g.lo);
    let mut best: Option<Gap> = None;
    for strip in space.strips {
        if best.is_some_and(|g| g.form != strip.form) {
            break;
        }
        for y in strip.lo..=strip.hi {
            let g = Gap::new(strip.form, [strip.x, y], &classes);
            if g.hi > g.lo && best.is_none_or(|b| preference(g) > preference(b)) {
                best = Some(g);
            }
        }
    }
    best.map(|gap| gap.model([first, second]))
}
