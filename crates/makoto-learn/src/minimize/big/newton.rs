//! Quadratic models with cross terms, fitted from a survey, from adjacent
//! integers or from differences over a wide region.

use super::joint::Path;
use super::*;

type Point = (BigInt, BigInt);
// Second derivatives and the slope to cancel.
type System = (Vec<Vec<BigInt>>, Vec<BigInt>);

/// A rise of `(slope * t + bend * t * t) / den`.
struct Parabola {
    slope: BigInt,
    bend: BigInt,
    den: BigInt,
    // The other point besides the origin and the most distant one.
    other: BigInt,
}

// How a descent with unit differences ended.
enum Newton {
    Done,
    // Mixed curvature kept it from converging.
    Mixed,
    // Its derivatives did not describe the cost.
    Blurred,
}

impl Run<'_> {
    // Fit the full quadratic: curvature along each axis from its line and one
    // measurement per pair. The corner supplies the last pair.
    pub(super) fn quadratic(
        &mut self,
        from: usize,
        paths: &[Path],
        offsets: &[BigInt],
        gap: &BigInt,
    ) -> Step<()> {
        let d = paths.len();
        if offsets.iter().any(BigInt::is_zero) {
            return Ok(());
        }
        let base = self.value(from).clone();
        let zero = BigInt::zero();
        let mut rows = vec![vec![BigInt::zero(); d]; d];
        let mut right = Vec::with_capacity(d);
        let single: Vec<BigInt> = (0..d)
            .map(|i| {
                let k = paths[i].line.knots.iter().find(|k| k.t == offsets[i]);
                &k.expect("measured offset").y - &base
            })
            .collect();
        let mut left = gap.clone();
        for i in 0..d {
            for j in i + 1..d {
                let mixed = if (i, j) == (d - 2, d - 1) {
                    left.clone()
                } else {
                    let mut x = self.input(from).to_vec();
                    x[paths[i].dir[0].0] += &offsets[i];
                    x[paths[j].dir[0].0] += &offsets[j];
                    let k = self.probe(x)?;
                    self.value(k) - &base - &single[i] - &single[j]
                };
                left -= &mixed;
                rows[i][j].clone_from(&mixed);
                rows[j][i] = mixed;
            }
        }
        for i in 0..d {
            let Some((slope, bend, den)) = paths[i].line.local(&zero) else {
                return Ok(());
            };
            let a = &offsets[i];
            for x in &mut rows[i] {
                *x *= &den;
            }
            rows[i][i] = bend * a * a;
            right.push(-slope * a);
        }
        let Some((x, det)) = solve::positive(&rows, &right) else {
            return Ok(());
        };
        let mut point = self.input(from).to_vec();
        for ((path, a), u) in paths.iter().zip(offsets).zip(x) {
            point[path.dir[0].0] += curve::round(&(u * a), &det);
        }
        let point = self.admit(point);
        self.probe(point)?;
        Ok(())
    }

    // No polynomial fits a cost exactly once it has been rounded or carries a
    // fine texture, and unit steps may show nothing else. Fit the quadratic
    // to distant points instead. First compare the parabolas of two axes with
    // one more measurement each, which tells such a curve from a kink. Wait
    // longer after each failure. True if this improved the result.
    pub(super) fn bowl(&mut self, from: usize, paths: &[Path]) -> Step<bool> {
        if self.observations.len() < self.doubtful {
            return Ok(false);
        }
        let first = self.best;
        if !self.fit(from, paths)? {
            self.doubtful = 2 * self.observations.len();
            return Ok(false);
        }
        if self.best != first {
            let axes: Vec<usize> = paths.iter().map(|p| p.dir[0].0).collect();
            self.broad(from, &axes)?;
        }
        Ok(self.best != first)
    }

    // The most distant measurement on a line and a convex parabola through
    // it, the origin and another point.
    fn parabola(
        &mut self,
        path: &Path,
        base: &BigInt,
        reach: &BigInt,
    ) -> Step<Option<(Point, Parabola)>> {
        let (min, max) = self.limits(path);
        // Each point needs a clear change of its own.
        let knots = path.line.knots.iter().map(|k| (k.t.clone(), &k.y - base));
        let mut knots: Vec<Point> = knots.filter(|(_, y)| y.bits() > 16).collect();
        knots.sort_by(|a, b| b.0.magnitude().cmp(a.0.magnitude()));
        let mut knots = knots.into_iter();
        let mut measure = |t: BigInt| -> Step<Option<Point>> {
            if t.is_zero() {
                return Ok(None);
            }
            let i = self.probe(path.at(&t))?;
            let y = self.value(i) - base;
            Ok(Some((t, y)))
        };
        // A coordinate that happens to be level here may have no such point.
        // Then go as far as the other coordinates did.
        let far = match knots.next() {
            Some(k) => Some(k),
            None if -&min > max => measure(min.clone().max(-reach))?,
            None => measure(max.clone().min(reach.clone()))?,
        };
        let Some((t, y)) = far else {
            return Ok(None);
        };
        let other = match knots.next() {
            Some(k) => Some(k),
            None if (&min..=&max).contains(&&-&t) => measure(-&t)?,
            None => measure(&t >> 1u8)?,
        };
        let Some((s, z)) = other.filter(|(s, _)| *s != t) else {
            return Ok(None);
        };
        // A rise of g t + h t^2 at two points gives g and h.
        let mut den = &s * &t * (&s - &t);
        let mut slope = &y * &s * &s - &z * &t * &t;
        let mut bend = &z * &t - &y * &s;
        if den.is_negative() {
            (den, slope, bend) = (-den, -slope, -bend);
        }
        let convex = bend.is_positive();
        Ok(convex.then_some((
            (t, y),
            Parabola {
                slope,
                bend,
                den,
                other: s,
            },
        )))
    }

    fn fit(&mut self, from: usize, paths: &[Path]) -> Step<bool> {
        let base = self.value(from).clone();
        let mut sides = Vec::with_capacity(paths.len());
        let mut bends = Vec::with_capacity(paths.len());
        let knots = paths.iter().flat_map(|p| &p.line.knots);
        let reach = knots.map(|k| k.t.abs()).max().unwrap_or_default();
        for path in paths {
            let Some((side, parabola)) = self.parabola(path, &base, &reach)? else {
                return Ok(false);
            };
            // One axis can agree by accident.
            if sides.len() < 2 {
                let Parabola {
                    slope,
                    bend,
                    den,
                    other,
                } = &parabola;
                let (min, max) = self.limits(path);
                let vertex = curve::round(&-slope, &(bend * 2u8));
                // A point next to one that the parabola passes through would
                // agree with any function.
                let far = &side.0;
                let apart = |t: &BigInt| {
                    let nodes = [&BigInt::ZERO, far, other];
                    let gaps = nodes.map(|n| (t - n).abs() * 8u8);
                    gaps.iter().all(|gap| *gap >= far.abs())
                };
                let places = [vertex, far >> 1u8, -(far >> 1u8), far >> 2u8];
                let legal = |t: &BigInt| min <= *t && *t <= max && apart(t);
                let Some(t) = places.into_iter().find(legal) else {
                    return Ok(false);
                };
                let rise = curve::round(&((slope + bend * &t) * &t), den);
                let i = self.probe(path.at(&t))?;
                let error = (self.value(i) - &base - &rise).abs();
                if rise.bits() < 5 || error << 8u8 > rise.abs() {
                    return Ok(false);
                }
            }
            sides.push(side);
            bends.push(parabola);
        }
        // Work in units of the distant offsets, where the curvature is the
        // mixed rise itself.
        let d = paths.len();
        let mut rows = vec![vec![BigInt::zero(); d]; d];
        let mut right = Vec::with_capacity(d);
        for i in 0..d {
            for j in i + 1..d {
                let mut x = self.input(from).to_vec();
                x[paths[i].dir[0].0] += &sides[i].0;
                x[paths[j].dir[0].0] += &sides[j].0;
                let k = self.probe(x)?;
                let mixed = self.value(k) - &base - &sides[i].1 - &sides[j].1;
                rows[i][j].clone_from(&mixed);
                rows[j][i] = mixed;
            }
        }
        for (
            i,
            Parabola {
                slope, bend, den, ..
            },
        ) in bends.iter().enumerate()
        {
            let t = &sides[i].0;
            for x in &mut rows[i] {
                *x *= den;
            }
            rows[i][i] = bend * t * t * 2u8;
            right.push(-slope * t);
        }
        let Some((x, det)) = solve::positive(&rows, &right) else {
            return Ok(false);
        };
        let mut point = self.input(from).to_vec();
        for ((path, side), u) in paths.iter().zip(&sides).zip(x) {
            point[path.dir[0].0] += curve::round(&(u * &side.0), &det);
        }
        let point = self.admit(point);
        self.probe(point)?;
        Ok(true)
    }

    // Newton's method with derivatives from adjacent integers. First keep
    // every step downhill in the local model. If that gets nowhere because
    // the curvature is mixed, look for any stationary point instead. If
    // rounding hides the curvature between adjacent integers, compare points
    // across the last move from `start`.
    pub(super) fn newton(&mut self, start: usize, axes: &[usize]) -> Step<()> {
        match self.descend(axes, true)? {
            Newton::Done => {}
            Newton::Mixed => {
                self.descend(axes, false)?;
            }
            Newton::Blurred => {
                self.broad(start, axes)?;
            }
        }
        Ok(())
    }

    // Newton's method with differences over the region still in question.
    // An error of fixed size in every cost, such as rounding after a division,
    // moves the solution less the wider the differences are. Other smooth
    // costs need the region to shrink with the steps. True if this improves
    // the result.
    pub(super) fn broad(&mut self, start: usize, axes: &[usize]) -> Step<bool> {
        let first = self.best;
        let mut spans: Vec<BigInt> = axes
            .iter()
            .map(|&j| &self.input(first)[j] - &self.input(start)[j])
            .collect();
        let mut pairs = None;
        for _ in 0..12 {
            let from = self.best;
            for (span, &j) in spans.iter_mut().zip(axes) {
                let (lo, hi) = self.range(j);
                let x = &self.input(from)[j];
                // Leave room for two points on one side.
                let room = (x - lo).max(hi - x) >> 1u8;
                *span = ((span.abs() >> 2u8) + 1u8).min(room.max(BigInt::one()));
            }
            let Some((rows, right)) =
                self.derivatives(from, axes, &mut pairs, false, Some(&spans))?
            else {
                break;
            };
            // Solve in fractions of the spans.
            let bits = spans.iter().map(BigInt::bits).max().unwrap_or(0);
            let right: Vec<BigInt> = right.into_iter().map(|r| r << bits).collect();
            let step = solve::nearest(&rows, &right, true).or_else(|| solve::damped(&rows, &right));
            let Some(step) = step else {
                break;
            };
            let mut point = self.input(from).to_vec();
            for ((&j, t), span) in axes.iter().zip(step).zip(&mut spans) {
                *span = curve::round(&(t * &*span), &(BigInt::one() << bits));
                point[j] += &*span;
            }
            let point = self.admit(point);
            self.probe(point)?;
            if self.best == from {
                break;
            }
        }
        Ok(self.best != first)
    }

    // Steps may go uphill twice in a row, which curved valleys require.
    fn descend(&mut self, axes: &[usize], damped: bool) -> Step<Newton> {
        let start = self.best;
        let mut from = start;
        let mut pairs: Option<Vec<(usize, usize)>> = None;
        let mut uphill = 0;
        let mut mixed = false;
        for _ in 0..24 {
            let Some((rows, right)) = self.derivatives(from, axes, &mut pairs, !damped, None)?
            else {
                break;
            };
            // A cost rounded to an integer can bend by one or two between
            // neighbors for no other reason.
            if damped && (0..axes.len()).all(|i| rows[i][i].magnitude() <= &36u8.into()) {
                return Ok(Newton::Blurred);
            }
            let step = solve::nearest(&rows, &right, true);
            let definite = step.is_some();
            mixed |= !definite;
            let step = step.or_else(|| {
                if damped {
                    solve::damped(&rows, &right)
                } else {
                    solve::nearest(&rows, &right, false)
                }
            });
            let Some(step) = step else {
                break;
            };
            let mut point = self.input(from).to_vec();
            for (&j, t) in axes.iter().zip(step) {
                point[j] += t;
            }
            let point = self.admit(point);
            let before = self.best;
            let next = self.probe(point)?;
            if next == from {
                return Ok(if definite && from == self.best {
                    Newton::Done
                } else {
                    Newton::Mixed
                });
            }
            if self.best == before {
                uphill += 1;
                if uphill > 2 {
                    if damped && self.best == start {
                        return Ok(Newton::Blurred);
                    }
                    break;
                }
            } else {
                uphill = 0;
            }
            from = next;
        }
        Ok(if mixed { Newton::Mixed } else { Newton::Done })
    }

    // A matrix of second derivatives and the slope to cancel, both times 12
    // and in units of `spans`, or of one.
    // Unit differences cost least. The fine version adds points so that
    // third and fourth derivatives along an axis cause no error, which
    // matters where a steep valley bends.
    fn derivatives(
        &mut self,
        from: usize,
        axes: &[usize],
        pairs: &mut Option<Vec<(usize, usize)>>,
        fine: bool,
        spans: Option<&[BigInt]>,
    ) -> Step<Option<System>> {
        let d = axes.len();
        let base = self.value(from).clone();
        let origin = self.input(from).to_vec();
        let mut rows = vec![vec![BigInt::zero(); d]; d];
        let mut right = Vec::with_capacity(d);
        // Rises after one step in the direction `s` and in the opposite one.
        let mut sides: Vec<(i8, BigInt, Option<BigInt>)> = Vec::with_capacity(d);
        let one = BigInt::one();
        let span = |i: usize| spans.map_or(&one, |s| &s[i]);
        for (i, &j) in axes.iter().enumerate() {
            let (min, max) = self.range(j);
            let legal = |k: i8| {
                let x = &origin[j] + span(i) * k;
                min <= x && x <= max
            };
            let mut at = |k: i8| -> Step<BigInt> {
                let mut x = origin.clone();
                x[j] += span(i) * k;
                let i = self.probe(x)?;
                Ok(self.value(i) - &base)
            };
            // One-sided next to a bound.
            let s: i8 = if legal(1) { 1 } else { -1 };
            let near = at(s)?;
            if legal(-s) {
                let other = at(-s)?;
                let (mut slope, mut bend) = ((&near - &other) * 6u8, (&near + &other) * 12u8);
                if fine && legal(2) && legal(-2) {
                    let (far, back) = (at(2 * s)?, at(-2 * s)?);
                    slope = (&near - &other) * 8u8 - (&far - &back);
                    bend = (&near + &other) * 16u8 - (far + back);
                }
                right.push(-slope * s);
                rows[i][i] = bend;
                sides.push((s, near, Some(other)));
            } else if legal(2 * s) {
                let bend = at(2 * s)? - &near * 2u8;
                right.push((&bend * 6u8 - &near * 12u8) * s);
                rows[i][i] = bend * 12u8;
                sides.push((s, near, None));
            } else {
                return Ok(None);
            }
        }
        let all = || {
            (0..d)
                .flat_map(|i| (i + 1..d).map(move |j| (i, j)))
                .collect()
        };
        let chosen = pairs.take().unwrap_or_else(all);
        let mut coupled = Vec::with_capacity(chosen.len());
        for (i, j) in chosen {
            let (a, b) = (&sides[i], &sides[j]);
            let mut mixed = |s: i8, p: &BigInt, q: &BigInt| -> Step<BigInt> {
                let mut x = origin.clone();
                x[axes[i]] += span(i) * (a.0 * s);
                x[axes[j]] += span(j) * (b.0 * s);
                let k = self.probe(x)?;
                Ok(self.value(k) - &base - p - q)
            };
            let mut twist = mixed(1, &a.1, &b.1)? * 12u8;
            if let (true, Some(p), Some(q)) = (fine, &a.2, &b.2) {
                twist = (twist + mixed(-1, p, q)? * 12u8) / 2u8;
            }
            // Over a wide region even independent coordinates leave a trace
            // of rounding.
            let bends = (&rows[i][i] * &rows[j][j]).abs();
            if twist.is_zero() || (spans.is_some() && (&twist * &twist) << 40u8 < bends) {
                continue;
            }
            if a.0 != b.0 {
                twist = -twist;
            }
            coupled.push((i, j));
            rows[i][j].clone_from(&twist);
            rows[j][i] = twist;
        }
        // Coordinates that do not interact here are assumed independent.
        *pairs = Some(coupled);
        Ok(Some((rows, right)))
    }
}
