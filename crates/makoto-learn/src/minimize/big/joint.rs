//! Combine line models across coordinates and choose where to explore next.

use super::line::Aim;
use super::*;

// Axes handled by one joint model. Its cross terms cost one call per pair.
pub(super) const BLOCK: usize = 8;

/// A line `base + t * dir` with the measurements known to lie on it.
pub(super) struct Path {
    pub base: Vec<BigInt>,
    pub dir: Vec<(usize, BigInt)>,
    pub line: Line,
}

impl Path {
    pub fn at(&self, t: &BigInt) -> Vec<BigInt> {
        let mut x = self.base.clone();
        for (j, d) in &self.dir {
            x[*j] += t * d;
        }
        x
    }
}

/// Coordinates that models treat together.
pub(super) struct Block {
    axes: Vec<usize>,
    // One line per axis through the best input, once joint moves have shown
    // that the axes contribute separate terms. Some knots are predictions.
    pub lines: Option<Vec<Path>>,
    // A convex model confirmed this observation as its minimum.
    settled: Option<usize>,
    // Whether opposed moves from this observation showed an interaction.
    opposed: Option<(usize, bool)>,
}

fn floor(n: &BigInt, d: &BigInt) -> BigInt {
    let q = n / d;
    let rest = n - &q * d;
    if rest.is_negative() != d.is_negative() && !rest.is_zero() {
        q - 1u8
    } else {
        q
    }
}

impl Run<'_> {
    /// Search until something stops it. Alternate between models that descend
    /// from the best input and points that no model asked for.
    pub(super) fn explore(&mut self) -> Halt {
        match self.rounds() {
            Err(halt) => halt,
            Ok(never) => match never {},
        }
    }

    fn rounds(&mut self) -> Step<std::convert::Infallible> {
        self.probe(self.origin.clone())?;
        self.guided_start()?;
        let axes = self.axes.clone();
        let mut blocks: Vec<Block> = axes
            .chunks(BLOCK)
            .map(|axes| Block {
                axes: axes.to_vec(),
                lines: None,
                settled: None,
                opposed: None,
            })
            .collect();
        let mut round = 0;
        let mut stuck = None;
        loop {
            let calls = self.observations.len();
            // Descend while it pays.
            loop {
                let before = self.best;
                for block in &mut blocks {
                    let start = self.best;
                    if block.settled == Some(start) {
                        continue;
                    }
                    self.settle(block)?;
                    if stuck == Some(start)
                        && self.best == start
                        && block.lines.is_some()
                        && self.opposed(block)?
                    {
                        block.lines = None;
                    }
                    if self.best == start && block.lines.is_none() && block.settled.is_none() {
                        self.ridge(&block.axes)?;
                    }
                    if self.best != start {
                        self.gain = Some(self.value(start) - self.value(self.best));
                    }
                }
                if self.best == before {
                    break;
                }
            }
            let before = self.best;
            stuck = Some(before);
            for _ in 0..4 {
                self.wander(&mut blocks, round)?;
                round += 1;
                if self.best != before {
                    break;
                }
            }
            if self.observations.len() == calls {
                match self.next_unseen() {
                    Some(x) => {
                        self.probe(x)?;
                    }
                    // Growing scales always reach new points on an open side.
                    None if self.finite() => return Err(Halt::Stop(Stop::Exhausted)),
                    None => {}
                }
            }
        }
    }

    fn finite(&self) -> bool {
        self.search
            .bounds
            .iter()
            .all(|b| b.0.is_some() && b.1.is_some())
    }

    pub(super) fn word(&mut self) -> u64 {
        super::super::word(&mut self.rng) as u64
    }

    pub(super) fn axis(&self, from: usize, j: usize) -> Path {
        let base = self.input(from).to_vec();
        let knots = self
            .observations
            .iter()
            .filter(|o| o.input[..j] == base[..j] && o.input[j + 1..] == base[j + 1..])
            .map(|o| Knot {
                t: &o.input[j] - &base[j],
                y: o.value.clone(),
            })
            .collect();
        Path {
            base,
            dir: vec![(j, BigInt::one())],
            line: Line::new(knots).toward(self.level()),
        }
    }

    fn along(&self, from: usize, dir: Vec<(usize, BigInt)>) -> Path {
        Path {
            base: self.input(from).to_vec(),
            dir,
            line: Line::new(vec![Knot {
                t: BigInt::zero(),
                y: self.value(from).clone(),
            }])
            .toward(self.level()),
        }
    }

    pub(super) fn limits(&self, path: &Path) -> (BigInt, BigInt) {
        let mut range: Option<(BigInt, BigInt)> = None;
        for (j, d) in &path.dir {
            let (lo, hi) = self.range(*j);
            let x = &path.base[*j];
            let (a, b) = if d.is_positive() {
                (-floor(&(x - lo), d), floor(&(hi - x), d))
            } else {
                (-floor(&(hi - x), &-d), floor(&(x - lo), &-d))
            };
            range = Some(match range {
                None => (a, b),
                Some((l, h)) => (l.max(a), h.min(b)),
            });
        }
        range.expect("a direction moves some coordinate")
    }

    // One measurement along the line, or false once its models are finished.
    fn step(&mut self, path: &mut Path) -> Step<bool> {
        let (min, max) = self.limits(path);
        let Some(t) = path.line.next(&min, &max) else {
            return Ok(false);
        };
        let i = self.probe(path.at(&t))?;
        path.line.record(t, self.value(i).clone());
        Ok(true)
    }

    fn follow(&mut self, path: &mut Path, effort: usize) -> Step<()> {
        for _ in 0..effort {
            if !self.step(path)? {
                break;
            }
        }
        Ok(())
    }

    // Descend within a block from the best input.
    fn settle(&mut self, block: &mut Block) -> Step<()> {
        let from = self.best;
        let axes = &block.axes;
        if let Some(mut paths) = block.lines.take() {
            if self.recenter(&mut paths, from) {
                block.lines = self.separate(from, paths)?;
                return Ok(());
            }
        }
        let mut paths = self.survey(from, axes)?;
        if axes.len() == 1 {
            block.lines = self.separate(from, paths)?;
            return Ok(());
        }
        // The separate models may already explain a joint move.
        let mut explained = self.jump(from, &mut paths, Line::aim)?;
        if explained == Some(false) && paths.iter().any(|p| p.line.alternative().is_some()) {
            let other = |line: &Line| line.alternative().or_else(|| line.aim());
            explained = self.jump(from, &mut paths, other)?;
        }
        if explained == Some(true) {
            if paths.iter().any(|p| p.line.falling()) {
                return self.stride(from, 32);
            }
            block.lines = self.separate(from, paths)?;
            return Ok(());
        }
        if !paths.iter().all(|p| p.line.smooth()) && self.bowl(from, &paths)? {
            return Ok(());
        }
        let Some((offsets, gap)) = self.corner(from, &paths)? else {
            // At most one axis has any effect here.
            return self.cycle(axes, 12);
        };
        if gap.is_zero() {
            block.lines = self.separate(from, paths)?;
            return Ok(());
        }
        let before = self.best;
        if paths.iter().all(|p| p.line.smooth()) {
            self.quadratic(from, &paths, &offsets, &gap)?;
            self.newton(from, axes)?;
            if self.best != before {
                return Ok(());
            }
        } else if self.planes(from, axes, &offsets)? {
            block.settled = Some(self.best);
            return Ok(());
        } else if self.best != before {
            return Ok(());
        }
        self.cycle(axes, 12)
    }

    // Move the origin of separate lines to another observation. False if it
    // lies off the lines or their terms do not add up to its value.
    fn recenter(&self, paths: &mut [Path], to: usize) -> bool {
        let Some(first) = paths.first() else {
            return true;
        };
        let x = self.input(to);
        let moved = paths.iter().filter(|p| p.base[p.dir[0].0] != x[p.dir[0].0]);
        if first.base.iter().zip(x).filter(|(a, b)| a != b).count() != moved.count() {
            return false;
        }
        let Some(base) = first.line.at(&BigInt::zero()) else {
            return false;
        };
        let mut expected = base.clone();
        let mut places = Vec::with_capacity(paths.len());
        for path in paths.iter() {
            let j = path.dir[0].0;
            let t = &x[j] - &path.base[j];
            let Some(y) = path.line.at(&t) else {
                return false;
            };
            expected += y - base;
            places.push(Knot { t, y: y.clone() });
        }
        if expected != *self.value(to) {
            return false;
        }
        let level = self.level();
        for (path, at) in paths.iter_mut().zip(places) {
            path.base = x.to_vec();
            path.line
                .shift(&at.t, &(self.value(to) - at.y), level.clone());
        }
        true
    }

    // Take the first measurements along each axis from a common point.
    fn survey(&mut self, from: usize, axes: &[usize]) -> Step<Vec<Path>> {
        let mut paths = Vec::with_capacity(axes.len());
        for &j in axes {
            let mut path = self.axis(from, j);
            if path.line.knots.len() < 2 {
                self.step(&mut path)?;
            }
            paths.push(path);
        }
        // If nothing changes, look for the scale of the objective by moving
        // every axis at once.
        if paths.iter().all(|p| p.line.is_flat()) {
            self.scale(from, axes)?;
        }
        for path in &mut paths {
            let grain = &self.grain;
            if path.line.is_flat() && !grain.is_one() {
                path.line.start(grain);
            }
            while (path.line.knots.len() < 3 || path.line.is_flat()) && self.step(path)? {}
        }
        Ok(paths)
    }

    // Double the exponent of a joint step until the value changes.
    fn scale(&mut self, from: usize, axes: &[usize]) -> Step<()> {
        let base = self.value(from).clone();
        for k in 0..17u32 {
            let step = BigInt::one() << (1u64 << k >> 1);
            let mut x = self.input(from).to_vec();
            for (i, &j) in axes.iter().enumerate() {
                // Try both diagonals, then alternate signs between axes.
                let up = match k % 4 {
                    0 => true,
                    1 => false,
                    2 => i % 2 == 0,
                    _ => i % 2 == 1,
                };
                if up {
                    x[j] += &step;
                } else {
                    x[j] -= &step;
                }
            }
            let x = self.admit(x);
            let i = self.probe(x)?;
            if *self.value(i) != base {
                self.grain = step;
                break;
            }
        }
        Ok(())
    }

    // The axes contribute separate terms. Finish each line from the same
    // point and move all of them at once. A joint move that misses shows
    // that some line model is wrong, so measure where each one points.
    // Return the lines unless a measured combination contradicts them.
    fn separate(&mut self, from: usize, mut paths: Vec<Path>) -> Step<Option<Vec<Path>>> {
        for _ in 0..12 {
            let mut busy = false;
            for path in paths.iter_mut() {
                for _ in 0..12 {
                    if path.line.confirmed() || !self.step(path)? {
                        break;
                    }
                    busy = true;
                    if path.line.aim().is_some_and(|aim| aim.settled) {
                        break;
                    }
                }
            }
            let explained = self.jump(from, &mut paths, Line::aim)? == Some(true);
            if !busy || (explained && paths.iter().all(|p| p.line.confirmed())) {
                break;
            }
        }
        if let Some((_, gap)) = self.corner(from, &paths)? {
            if !gap.is_zero() {
                return Ok(None);
            }
        }
        let best = self.best;
        Ok(self.recenter(&mut paths, best).then_some(paths))
    }

    // Continue along the displacement from an earlier point to the best one.
    fn stride(&mut self, from: usize, effort: usize) -> Step<()> {
        let moved: Vec<(usize, BigInt)> = self
            .axes
            .iter()
            .map(|&j| (j, &self.input(self.best)[j] - &self.input(from)[j]))
            .filter(|(_, d)| !d.is_zero())
            .collect();
        if moved.is_empty() {
            return Ok(());
        }
        // Keep 32 significant bits of the direction.
        let bits = moved.iter().map(|(_, d)| d.bits()).max().unwrap();
        let dir: Vec<_> = moved
            .into_iter()
            .map(|(j, d)| (j, d >> bits.saturating_sub(32)))
            .filter(|(_, d)| !d.is_zero())
            .collect();
        let mut path = self.along(self.best, dir);
        self.follow(&mut path, effort)
    }

    // The value to extrapolate toward. Without history, the target or zero
    // supplies the scale. Later passes hope for a fraction of the last
    // improvement.
    pub(super) fn level(&self) -> BigInt {
        match &self.gain {
            None => self.search.target.cloned().unwrap_or_default(),
            Some(gain) => self.value(self.best) - (gain >> 2) - 1u8,
        }
    }

    // Move every axis to the minimum its own model predicts. True if the
    // separate predictions also explain the combined measurement, and nothing
    // if no model suggests a move. After an exact match, each line can use
    // its prediction like a measurement.
    fn jump(
        &mut self,
        from: usize,
        paths: &mut [Path],
        aim: impl Fn(&Line) -> Option<Aim>,
    ) -> Step<Option<bool>> {
        let base = self.value(from).clone();
        let mut x = self.input(from).to_vec();
        let mut expected = base.clone();
        let mut moved = false;
        let mut aims = Vec::with_capacity(paths.len());
        for path in paths.iter() {
            let low = path.line.lowest();
            let aim = aim(&path.line).filter(|aim| aim.y < low.y);
            let (t, y) = aim.map_or((low.t.clone(), low.y.clone()), |a: Aim| (a.t, a.y));
            let (min, max) = self.limits(path);
            let inside = min <= t && t <= max;
            let t = t.clamp(min, max);
            moved |= !t.is_zero();
            x[path.dir[0].0] += &t;
            expected += &y - &base;
            aims.push((inside, t, y));
        }
        if !moved {
            return Ok(None);
        }
        let i = self.probe(x)?;
        let explained = *self.value(i) == expected;
        if explained {
            for (path, (inside, t, y)) in paths.iter_mut().zip(aims) {
                if inside {
                    path.line.assume(t, y);
                }
            }
        }
        Ok(Some(explained))
    }

    // Combine the best measured offset of every axis. Return the offsets and
    // what the separate contributions fail to explain.
    fn corner(&mut self, from: usize, paths: &[Path]) -> Step<Option<(Vec<BigInt>, BigInt)>> {
        let base = self.value(from).clone();
        let mut x = self.input(from).to_vec();
        let mut expected = base.clone();
        let mut offsets = Vec::with_capacity(paths.len());
        for path in paths {
            let knots = path.line.knots.iter().filter(|k| !k.t.is_zero());
            let Some(k) = knots.min_by(|a, b| a.y.cmp(&b.y)) else {
                offsets.push(BigInt::zero());
                continue;
            };
            x[path.dir[0].0] += &k.t;
            expected += &k.y - &base;
            offsets.push(k.t.clone());
        }
        if offsets.iter().filter(|t| !t.is_zero()).count() < 2 {
            return Ok(None);
        }
        let i = self.probe(x)?;
        let gap = self.value(i) - expected;
        Ok(Some((offsets, gap)))
    }

    // A corner test sees only one side of a kink such as |x + y|, where the
    // axes look separate. Before giving up on a point, repeat the test with
    // some of the moves reversed. Every pair of axes meets in both relative
    // directions after one test per bit of an axis number.
    fn opposed(&mut self, block: &mut Block) -> Step<bool> {
        let from = self.best;
        if let Some((at, found)) = block.opposed {
            if at == from {
                return Ok(found);
            }
        }
        let base = self.value(from).clone();
        let nearest = |line: &Line, up: bool| {
            let side = line.knots.iter().filter(|k| k.t.is_positive() == up);
            side.filter(|k| !k.t.is_zero())
                .min_by(|a, b| a.t.magnitude().cmp(b.t.magnitude()))
                .map(|k| (k.t.clone(), &k.y - &base))
        };
        // Polynomial terms show their interactions in any corner.
        let sides: Vec<_> = block
            .lines
            .iter()
            .flatten()
            .filter(|p| !p.line.smooth())
            .map(|p| {
                let sides = [nearest(&p.line, false), nearest(&p.line, true)];
                let knots = p.line.knots.iter().filter(|k| !k.t.is_zero());
                let up = knots.min_by(|a, b| a.y.cmp(&b.y));
                (p.dir[0].0, sides, up.is_some_and(|k| k.t.is_positive()))
            })
            .collect();
        let mut found = false;
        for bit in 0..sides.len().next_power_of_two().trailing_zeros() {
            let mut x = self.input(from).to_vec();
            let mut expected = base.clone();
            for (i, (j, sides, up)) in sides.iter().enumerate() {
                let up = *up != (i >> bit & 1 == 1);
                if let Some((t, rise)) = &sides[usize::from(up)] {
                    x[*j] += t;
                    expected += rise;
                }
            }
            let i = self.probe(x)?;
            if self.best != from {
                self.stride(from, 16)?;
                return Ok(true);
            }
            // Only moves that make up for each other can open a way down.
            if *self.value(i) < expected {
                found = true;
                break;
            }
        }
        block.opposed = Some((from, found));
        Ok(found)
    }

    // One line search per axis, then one along the combined displacement.
    fn cycle(&mut self, axes: &[usize], effort: usize) -> Step<()> {
        let start = self.best;
        for &j in axes {
            let mut path = self.axis(self.best, j);
            self.follow(&mut path, effort)?;
        }
        self.stride(start, effort)
    }

    // At a sharp ridge every single coordinate makes things worse. Displace
    // one of them anyway and let the others make up for it. If that lowers
    // the cost, continue in the same direction. The displacement grows each
    // time this fails at the same point, because rounding can hide a slight
    // slope from short moves.
    fn ridge(&mut self, axes: &[usize]) -> Step<()> {
        let from = self.best;
        if self.ridge.0 != from {
            self.ridge = (from, 0);
        }
        let step = BigInt::one() << (3 * self.ridge.1);
        self.ridge.1 += 1;
        let mut singles = Vec::with_capacity(2 * axes.len());
        for &j in axes {
            for up in [true, false] {
                let mut x = self.input(from).to_vec();
                if up {
                    x[j] += &step;
                } else {
                    x[j] -= &step;
                }
                if !inside(self.search.bounds, &x) {
                    continue;
                }
                let i = self.probe(x)?;
                if self.best != from {
                    return self.stride(from, 16);
                }
                singles.push((i, j));
            }
        }
        singles.sort_by(|a, b| self.value(a.0).cmp(self.value(b.0)));
        for (mut low, moved) in singles.into_iter().take(3) {
            loop {
                let start = low;
                for &j in axes {
                    if j == moved {
                        continue;
                    }
                    let mut path = self.axis(low, j);
                    self.follow(&mut path, 6)?;
                    if self.best != from {
                        return self.stride(from, 16);
                    }
                    let x = path.at(&path.line.lowest().t);
                    low = self.known(&x).unwrap_or(low);
                }
                if low == start {
                    break;
                }
            }
        }
        Ok(())
    }
}
