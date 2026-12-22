//! Search along one integer line. Two models compete to predict the next
//! measurement: a polynomial through nearby knots, and straight pieces that
//! meet at a kink. The recent accuracy of each decides which one to follow.

use super::curve::{miss, round, Curve};
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};
use std::cell::OnceCell;

#[derive(Clone, Debug)]
pub(super) struct Knot {
    pub t: BigInt,
    pub y: BigInt,
}

/// Where a model expects the lowest value, and the value it expects.
#[derive(Clone, Debug)]
pub(super) struct Aim {
    pub t: BigInt,
    pub y: BigInt,
    /// The model determines the point. Otherwise it relies on a guess, such
    /// as equal slopes on both sides of a kink.
    pub settled: bool,
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Model {
    Curve,
    Kink,
}

// Straight pieces from both ends of a gap, each with a rise and a run
// measured outward. A missing piece has no neighbor to define it.
struct Gap {
    left: Option<(BigInt, BigInt)>,
    right: Option<(BigInt, BigInt)>,
    width: BigInt,
}

pub(super) struct Line {
    /// Ascending positions with their values.
    pub knots: Vec<Knot>,
    /// Low points reached from separate starts.
    pub wells: Vec<Knot>,
    // Relative errors in bits for the curve and the kink models.
    curve: OnceCell<Option<Curve>>,
    score: [Option<i64>; 2],
    forecast: [Option<BigInt>; 2],
    mirrored: bool,
    probing: bool,
    coarse: bool,
    // Consecutive poor predictions of the kink model.
    misses: u32,
    runs: u32,
    flat: u32,
    grain: BigInt,
    level: BigInt,
    stale: u32,
    width: BigInt,
}

// How far to go into a wide gap next to the lowest knots. If it dwarfs the gap
// on the other side, the scale of the minimum is still open. Then halve the
// exponent instead of the distance.
fn split(wide: &BigInt, narrow: &BigInt) -> BigInt {
    if narrow.is_positive() && wide.bits() > narrow.bits() + 16 {
        BigInt::one() << ((wide.bits() + narrow.bits()) / 2)
    } else {
        wide >> 1
    }
}

impl Line {
    pub fn new(mut knots: Vec<Knot>) -> Self {
        knots.sort_unstable_by(|a, b| a.t.cmp(&b.t));
        Self {
            knots,
            wells: Vec::new(),
            curve: OnceCell::new(),
            score: [None; 2],
            forecast: [None, None],
            mirrored: false,
            probing: false,
            coarse: false,
            misses: 0,
            runs: 0,
            flat: 0,
            grain: BigInt::one(),
            level: BigInt::zero(),
            stale: 0,
            width: BigInt::zero(),
        }
    }

    /// Take first steps of this size instead of one.
    pub fn start(&mut self, grain: &BigInt) {
        self.grain.clone_from(grain);
    }

    /// Extrapolate slopes toward this value instead of zero.
    pub fn toward(mut self, level: BigInt) -> Self {
        self.level = level;
        self
    }

    /// Measure positions from `t` and add `rise` to every value.
    pub fn shift(&mut self, t: &BigInt, rise: &BigInt, level: BigInt) {
        for k in self.knots.iter_mut().chain(&mut self.wells) {
            k.t -= t;
            k.y += rise;
        }
        self.curve = OnceCell::new();
        self.level = level;
    }

    /// Use a prediction confirmed by a joint move as if it were measured.
    pub fn assume(&mut self, t: BigInt, y: BigInt) {
        if self.find(&t).is_err() {
            self.forecast = [Some(y.clone()), Some(y.clone())];
            self.record(t, y);
        }
    }

    /// The best knot is at an end that the models expect to keep falling.
    pub fn falling(&self) -> bool {
        let b = self.best();
        !self.is_flat() && (b == 0 || b + 1 == self.knots.len()) && self.aim().is_none()
    }

    fn find(&self, t: &BigInt) -> Result<usize, usize> {
        self.knots.binary_search_by(|k| k.t.cmp(t))
    }

    /// The value measured or confirmed at `t`.
    pub fn at(&self, t: &BigInt) -> Option<&BigInt> {
        self.find(t).ok().map(|i| &self.knots[i].y)
    }

    /// The lowest knot. Among adjacent ties choose the middle one.
    pub fn best(&self) -> usize {
        let low = self.knots.iter().map(|k| &k.y).min().expect("a knot");
        let first = self.knots.iter().position(|k| k.y == *low).unwrap();
        let run = self.knots[first..].iter().take_while(|k| k.y == *low);
        first + (run.count() - 1) / 2
    }

    pub fn lowest(&self) -> &Knot {
        &self.knots[self.best()]
    }

    pub fn is_flat(&self) -> bool {
        self.knots.iter().all(|k| k.y == self.knots[0].y)
    }

    pub fn record(&mut self, t: BigInt, y: BigInt) {
        let Err(i) = self.find(&t) else { return };
        // Score both forecasts against the variation around this point.
        let near = i.saturating_sub(1)..(i + 1).min(self.knots.len());
        let spread = self.knots[near].iter().map(|k| (&k.y - &y).abs()).max();
        let spread = spread.unwrap_or_default();
        let tie = |k: Option<&Knot>| k.is_some_and(|k| k.y == y);
        let tied = tie(self.knots.get(i)) || i > 0 && tie(self.knots.get(i - 1));
        let exact = self.forecast[0].as_ref() == Some(&y);
        for (score, forecast) in self.score.iter_mut().zip(&mut self.forecast) {
            // Any model can predict that a level continues.
            if let Some(p) = forecast.take().filter(|p| !tied || *p != y) {
                *score = Some(miss(&p, &y, &spread));
            }
        }
        // Local slopes mislead on a staircase, distant ones across a jump.
        if std::mem::take(&mut self.probing) && tied {
            self.coarse = true;
        }
        if self.score[1].is_some_and(|s| s > -4) {
            self.misses += 1;
            if self.misses == 3 {
                self.misses = 0;
                self.coarse = !self.coarse;
            }
        } else {
            self.misses = 0;
        }
        self.knots.insert(i, Knot { t, y });
        let b = self.best();
        self.renew(b, exact);
        // Track whether successive points still narrow the bracket.
        let width =
            &self.knots[(b + 1).min(self.knots.len() - 1)].t - &self.knots[b.saturating_sub(1)].t;
        if &width * 2u8 <= self.width || self.width.is_zero() || i == 0 || i + 1 == self.knots.len()
        {
            self.width = width;
            self.stale = 0;
        } else if self.score.iter().flatten().any(|&s| s <= -8) {
            self.stale = 0;
        } else {
            self.stale += 1;
        }
    }

    // Extend the line through knots `i` and `j` to `t`.
    fn extend(&self, i: usize, j: usize, t: &BigInt) -> BigInt {
        let (a, b) = (&self.knots[i], &self.knots[j]);
        &a.y + round(&((&b.y - &a.y) * (t - &a.t)), &(&b.t - &a.t))
    }

    // The straight pieces entering the gap between `i` and `e`. Skip
    // equal values, which carry no slope on a staircase. A coarse view also
    // skips knots closer than the width of the gap.
    fn entering(&self, (i, e): (usize, usize)) -> (Option<usize>, Option<usize>) {
        let k = &self.knots;
        let width = &k[e].t - &k[i].t;
        let far = |a: &Knot, b: &Knot| a.y != b.y && (!self.coarse || (&a.t - &b.t).abs() >= width);
        let left = (0..i).rev().find(|&j| far(&k[j], &k[i]));
        let right = (e + 1..k.len()).find(|&j| far(&k[j], &k[e]));
        (left, right)
    }

    // The ends of the run of lowest knots around `b`.
    fn plateau(&self, b: usize) -> (usize, usize) {
        let low = &self.knots[b].y;
        let left = self.knots[..b].iter().rev().take_while(|k| k.y == *low);
        let right = self.knots[b + 1..].iter().take_while(|k| k.y == *low);
        (b - left.count(), b + right.count())
    }

    fn straight(&self, t: &BigInt) -> Option<BigInt> {
        let n = self.knots.len();
        let i = self.find(t).err()?;
        if i == 0 || i == n {
            if n < 2 {
                return None;
            }
            let (a, b) = if i == 0 { (0, 1) } else { (n - 1, n - 2) };
            return Some(self.extend(a, b, t));
        }
        let (left, right) = self.entering((i - 1, i));
        let left = left.map(|j| self.extend(i - 1, j, t));
        let right = right.map(|j| self.extend(i, j, t));
        left.max(right)
    }

    fn gap(&self, ends: (usize, usize)) -> Option<Gap> {
        let (a, b) = (&self.knots[ends.0], &self.knots[ends.1]);
        let width = &b.t - &a.t;
        if width.is_one() {
            return None;
        }
        let (left, right) = self.entering(ends);
        let outward = |from: &Knot, j: Option<usize>| {
            j.map(|j| {
                let k = &self.knots[j];
                (&k.y - &from.y, (&k.t - &from.t).abs())
            })
        };
        let (left, right) = (outward(a, left), outward(b, right));
        // Both ends must fall toward the gap for it to hide a lower kink.
        let falls = |s: &Option<(BigInt, BigInt)>| s.as_ref().is_none_or(|s| s.0.is_positive());
        (falls(&left) && falls(&right) && (left.is_some() || right.is_some())).then_some(Gap {
            left,
            right,
            width,
        })
    }

    // Where the pieces entering a gap meet. Suppose equal slopes
    // if only one is known. For a convex objective with both known, no value
    // in the gap is lower than this one. The gap may hide a lower kink but
    // reveal nothing about its position.
    fn meet(&self, ends: (usize, usize)) -> Option<Option<Aim>> {
        let gap = self.gap(ends)?;
        let (a, b) = (&self.knots[ends.0], &self.knots[ends.1]);
        let settled = gap.left.is_some() && gap.right.is_some();
        let (dl, wl) = gap.left.as_ref().or(gap.right.as_ref())?;
        let (dr, wr) = gap.right.as_ref().or(gap.left.as_ref())?;
        // y_a - (dl/wl) u = y_b - (dr/wr) (w - u)
        let num = (&a.y - &b.y) * wl * wr + dr * wl * &gap.width;
        let den = dl * wr + dr * wl;
        let u = round(&num, &den);
        if !settled && (!u.is_positive() || u >= gap.width) {
            return Some(None);
        }
        let u = u.clamp(BigInt::zero(), gap.width);
        Some(Some(Aim {
            y: &a.y - round(&(dl * &u), wl),
            t: &a.t + u,
            settled,
        }))
    }

    // The gap next to the lowest knots where straight pieces leave the most
    // room. An undetermined gap comes first. The lowest plateau itself can
    // hide a lower step, so treat it as a gap until its center is known.
    fn kink(&self, b: usize) -> Option<((usize, usize), Option<Aim>)> {
        let (first, last) = self.plateau(b);
        let sides = [
            first.checked_sub(1).map(|i| (i, first)),
            (last + 1 < self.knots.len()).then_some((last, last + 1)),
            (first > 0 && first < last && last + 1 < self.knots.len()).then_some((first, last)),
        ];
        let meets = sides.into_iter().flatten();
        meets
            .filter_map(|ends| self.meet(ends).map(|aim| (ends, aim)))
            .filter(|(ends, aim)| {
                // The center of the plateau was already measured.
                ends.1 - ends.0 < 2 || aim.as_ref().is_some_and(|aim| self.find(&aim.t).is_err())
            })
            .min_by(|(e, x), (f, y)| {
                let width = |(i, k): &(usize, usize)| &self.knots[*k].t - &self.knots[*i].t;
                let (x, y) = (x.as_ref().map(|a| &a.y), y.as_ref().map(|a| &a.y));
                x.cmp(&y).then_with(|| width(f).cmp(&width(e)))
            })
    }

    // A secant over a short distance, or one with an integral slope over a
    // long distance, very likely follows a single straight piece.
    fn tight((rise, run): &(BigInt, BigInt), width: &BigInt) -> bool {
        *run <= (width >> 8) + 1u8 || (run.bits() > 10 && (rise % run).is_zero())
    }

    // Before relying on the pieces around a gap, measure the slope at any end
    // where it is only a secant. Start with the lower end.
    fn slope(&self, (i, e): (usize, usize), b: usize) -> Option<BigInt> {
        if self.coarse || e - i > 1 {
            return None;
        }
        let gap = self.gap((i, e))?;
        let loose =
            |s: &Option<(BigInt, BigInt)>| s.as_ref().is_none_or(|s| !Self::tight(s, &gap.width));
        let step: BigInt = (&gap.width >> 16) + 1u8;
        let left = loose(&gap.left).then(|| &self.knots[i].t + &step);
        let right = loose(&gap.right).then(|| &self.knots[e].t - step);
        if b <= i {
            left.or(right)
        } else {
            right.or(left)
        }
    }

    // Keep a polynomial that predicted the newest knot. Fitting it again
    // takes several divisions of the full width.
    fn renew(&mut self, b: usize, exact: bool) {
        let old = self.curve.take().flatten();
        let near = b.saturating_sub(1)..(b + 2).min(self.knots.len());
        let fits = |c: &Curve| self.knots[near].iter().all(|k| c.at(&k.t) == k.y);
        if let Some(mut curve) = old.filter(|c| exact && c.recognized && c.verified && fits(c)) {
            curve.rebase(&self.knots[b].t);
            self.curve = OnceCell::from(Some(curve));
        }
    }

    fn curve(&self, b: usize) -> Option<&Curve> {
        self.curve.get_or_init(|| self.fit(b)).as_ref()
    }

    fn fit(&self, b: usize) -> Option<Curve> {
        let n = self.knots.len();
        if n < 3 {
            return None;
        }
        if let Some(c) = Curve::recognize(&self.knots, b).filter(|c| c.recognized) {
            // A piece that ends before the adjacent knots says nothing about
            // the minimum between them.
            let near = &self.knots[b.saturating_sub(1)..(b + 2).min(n)];
            // Neither does a level part of a line that varies elsewhere.
            if (c.verified || c.degree() <= 4)
                && c.degree() > 0
                && near.iter().all(|k| c.at(&k.t) == k.y)
            {
                return Some(c);
            }
        }
        let m = b.clamp(1, n - 2);
        let [l, m, r] = [m - 1, m, m + 1].map(|i| &self.knots[i]);
        Some(Curve::parabola(l, m, r))
    }

    fn bend(&self, b: usize) -> Option<(&Curve, Option<Aim>)> {
        let curve = self.curve(b)?;
        let aim = curve.minimizer().map(|t| Aim {
            y: curve.at(&t),
            t,
            settled: curve.recognized,
        });
        Some((curve, aim))
    }

    // Prefer an accurate model, then an untested one, then a poor one.
    fn prefer(&self, b: usize) -> Model {
        if self.coarse {
            return Model::Kink;
        }
        let [curve, kink] = self.score;
        match (curve, kink) {
            (None, None) => {
                // A mirrored slope cannot explain a rise steeper than the
                // descent that preceded it.
                let n = self.knots.len();
                let m = b.clamp(1, n - 2);
                let [l, m, r] = [m - 1, m, m + 1].map(|i| &self.knots[i]);
                let (dl, wl) = ((&m.y - &l.y).abs(), &m.t - &l.t);
                let (dr, wr) = ((&r.y - &m.y).abs(), &r.t - &m.t);
                let (tight, wide) = if wl < wr {
                    (dl * wr, dr * wl)
                } else {
                    (dr * wl, dl * wr)
                };
                if wide > tight {
                    Model::Curve
                } else {
                    Model::Kink
                }
            }
            (Some(c), None) if c > -8 => Model::Kink,
            (None, Some(k)) if k <= -8 => Model::Kink,
            (Some(c), Some(k)) if k < c => Model::Kink,
            _ => Model::Curve,
        }
    }

    /// Where the preferred model puts the minimum, without spending a call.
    pub fn aim(&self) -> Option<Aim> {
        if self.knots.len() < 3 || self.is_flat() {
            return None;
        }
        let b = self.best();
        let (curve, bend) = self.bend(b)?;
        if curve.recognized || self.prefer(b) == Model::Curve {
            return bend;
        }
        self.kink(b).and_then(|k| k.1).or(bend)
    }

    /// The minimum of the other model, if it has one.
    pub fn alternative(&self) -> Option<Aim> {
        if self.knots.len() < 3 || self.is_flat() {
            return None;
        }
        let b = self.best();
        let (curve, bend) = self.bend(b)?;
        if curve.recognized {
            return None;
        }
        if self.prefer(b) == Model::Curve {
            self.kink(b).and_then(|k| k.1)
        } else {
            bend
        }
    }

    /// The preferred model predicted the last measurement exactly.
    pub fn trusted(&self) -> bool {
        self.score.iter().flatten().any(|&s| s < -(1 << 30))
    }

    /// The model placed its minimum at a point whose value it predicted.
    pub fn confirmed(&self) -> bool {
        self.trusted()
            && self
                .aim()
                .is_some_and(|aim| aim.settled && self.find(&aim.t).is_ok())
    }

    /// A polynomial explains the line so far.
    pub fn smooth(&self) -> bool {
        self.is_flat() || {
            let b = self.best();
            self.curve(b).is_some_and(|c| c.recognized) || self.score[0].is_some_and(|s| s <= -16)
        }
    }

    /// Slope and curvature of the polynomial at `t` with their denominator.
    pub fn local(&self, t: &BigInt) -> Option<(BigInt, BigInt, BigInt)> {
        let curve = self.curve(self.best())?;
        let (slope, bend, den) = curve.local(t);
        Some((slope, bend, den.clone()))
    }

    // Double the exponent of successive offsets and alternate directions.
    // A change of any size then shows which way the objective falls.
    fn ladder(&mut self, min: &BigInt, max: &BigInt) -> Option<BigInt> {
        let n = self.knots.len();
        let (l, h) = (&self.knots[0].t, &self.knots[n - 1].t);
        while self.flat < 18 {
            let step = &self.grain << (1u64 << self.flat >> 1);
            let up = self.flat.is_multiple_of(2);
            self.flat += 1;
            let t = if up {
                (l + &step).min(max.clone())
            } else {
                (h - &step).max(min.clone())
            };
            if self.find(&t).is_err() {
                return Some(t);
            }
            // At the end of one side continue on the other.
            let t = if up {
                (h - step).max(min.clone())
            } else {
                (l + step).min(max.clone())
            };
            if self.find(&t).is_err() {
                return Some(t);
            }
        }
        None
    }

    // The next point on the downhill side of an end that is still improving.
    fn expand(&mut self, b: usize, up: bool, limit: &BigInt) -> BigInt {
        let n = self.knots.len();
        let (end, inner) = (&self.knots[b], &self.knots[if up { b - 1 } else { b + 1 }]);
        let span = &self.knots[n - 1].t - &self.knots[0].t;
        let grow = 1u64 << self.runs.min(12);
        self.runs += 1;
        let mut step = span << grow;
        if step >= (limit - &end.t).abs() {
            return limit.clone();
        }
        // The distance at which this slope would cancel the current value
        // has the scale of the objective, whatever its sign.
        let (rise, run) = (&end.y - &self.level, &end.t - &inner.t);
        let fall = &inner.y - &end.y;
        if fall.is_positive() && rise.bits() + run.bits() > fall.bits() + step.bits() {
            step = step.max((rise * run).abs() / fall);
        }
        if up {
            &end.t + step
        } else {
            &end.t - step
        }
    }

    fn propose(&mut self, min: &BigInt, max: &BigInt) -> Option<BigInt> {
        let n = self.knots.len();
        if n == 1 {
            let t = &self.knots[0].t;
            let up = max - t >= t - min;
            return Some(if up { t + &self.grain } else { t - &self.grain });
        }
        if self.is_flat() {
            return self.ladder(min, max);
        }
        let b = self.best();
        let low = &self.knots[b].y.clone();
        // A tie that reaches the end still counts as descending.
        let up = self.knots[b..].iter().all(|k| k.y == *low) && &self.knots[n - 1].t < max;
        let down = self.knots[..b].iter().all(|k| k.y == *low) && &self.knots[0].t > min;
        let open = up || down;
        let end = if up { n - 1 } else { 0 };
        let far = if up { max } else { min };
        if n == 2 {
            return open.then(|| self.expand(end, up, far));
        }
        let (recognized, verified) = {
            let curve = self.curve(b)?;
            (curve.recognized, curve.verified)
        };
        let bend = self.bend(b)?.1;
        let limit = |t: BigInt| t.clamp(min.clone(), max.clone());
        if recognized {
            let fresh = bend.as_ref().map(|aim| limit(aim.t.clone()));
            match fresh {
                Some(t) if self.find(&t).is_err() => return Some(t),
                Some(_) if verified => return None,
                None if verified && open => return Some(self.expand(end, up, far)),
                None if verified => return None,
                _ => {}
            }
        }
        if open {
            // Expand while the descent keeps its pace.
            let (a, m) = if up { (n - 3, n - 2) } else { (2, 1) };
            let (a, m, e) = (&self.knots[a], &self.knots[m], &self.knots[end]);
            let before = (&a.y - &m.y) * (&e.t - &m.t).abs();
            let after = (&m.y - &e.y) * (&m.t - &a.t).abs();
            if after >= before {
                return Some(self.expand(end, up, far));
            }
        }
        // Halve the bracket if following the models has stopped narrowing it.
        if self.stale >= 3 {
            self.stale = 0;
            if let Some(t) = self.halve(b) {
                return Some(t);
            }
        }
        let kink = self.kink(b);
        // For a convex objective this rules out both gaps.
        let certain = kink
            .as_ref()
            .is_none_or(|(_, aim)| aim.as_ref().is_some_and(|a| a.settled && a.y >= *low));
        let first = self.prefer(b);
        let last = if first == Model::Curve {
            Model::Kink
        } else {
            Model::Curve
        };
        if first == Model::Kink && certain && !open {
            return if self.trusted() { None } else { self.halve(b) };
        }
        for model in [first, last] {
            let t = match (model, &kink, &bend) {
                (Model::Curve, _, Some(aim)) => {
                    // Extrapolate a parabola by a bounded factor.
                    let span = (&self.knots[n - 1].t - &self.knots[0].t) << 16u8;
                    let (l, h) = (&self.knots[0].t - &span, &self.knots[n - 1].t + span);
                    Some(aim.t.clone().clamp(l, h))
                }
                (Model::Kink, Some((_, Some(aim))), _) if !aim.settled && !self.mirrored => {
                    self.mirrored = true;
                    Some(aim.t.clone())
                }
                (Model::Kink, Some((ends, aim)), _) => {
                    let slope = self.slope(*ends, b);
                    self.probing = slope.is_some();
                    let known = |t: &BigInt| self.find(t).is_ok();
                    let aim = aim.as_ref().map(|a| a.t.clone()).filter(|t| !known(t));
                    slope.or(aim).or_else(|| Some(self.middle(*ends, b)))
                }
                _ => None,
            };
            if let Some(t) = t.map(limit).filter(|t| self.find(t).is_err()) {
                return Some(t);
            }
        }
        // Finish by checking both neighbors.
        let t = &self.knots[b].t;
        [t + 1u8, t - 1u8]
            .into_iter()
            .find(|t| t >= min && t <= max && self.find(t).is_err())
    }

    // A point inside the gap between two knots, one of which may be the best.
    fn middle(&self, (i, e): (usize, usize), b: usize) -> BigInt {
        let [l, h] = [i, e].map(|k| &self.knots[k].t);
        let width = h - l;
        let (first, last) = self.plateau(b);
        if i == last && first > 0 {
            l + split(&width, &(&self.knots[first].t - &self.knots[first - 1].t))
        } else if e == first && last + 1 < self.knots.len() {
            h - split(&width, &(&self.knots[last + 1].t - &self.knots[last].t))
        } else {
            (l + h) >> 1
        }
    }

    // Split the wider gap next to the lowest knots.
    fn halve(&self, b: usize) -> Option<BigInt> {
        let (first, last) = self.plateau(b);
        let left = &self.knots[first].t - &self.knots[first.saturating_sub(1)].t;
        let next = (last + 1).min(self.knots.len() - 1);
        let right = &self.knots[next].t - &self.knots[last].t;
        let t = if left > right {
            &self.knots[first].t - split(&left, &right)
        } else {
            &self.knots[last].t + split(&right, &left)
        };
        self.find(&t).is_err().then_some(t)
    }

    /// The next point in `[min, max]`, or nothing once a model or the
    /// neighboring measurements indicate a minimum on this line.
    pub fn next(&mut self, min: &BigInt, max: &BigInt) -> Option<BigInt> {
        if min >= max {
            return None;
        }
        let t = self.propose(min, max)?.clamp(min.clone(), max.clone());
        if self.find(&t).is_ok() {
            return None;
        }
        self.expect(&t);
        Some(t)
    }

    /// Let the models predict the value at `t` before it is measured.
    pub fn expect(&mut self, t: &BigInt) {
        self.forecast = if self.knots.len() < 3 {
            [None, None]
        } else {
            match self.curve(self.best()) {
                // A recognized polynomial needs no competitor.
                Some(c) if c.recognized && c.verified => [Some(c.at(t)), None],
                c => [c.map(|c| c.at(t)), self.straight(t)],
            }
        };
    }
}
