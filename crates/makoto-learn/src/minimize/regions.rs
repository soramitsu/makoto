//! Leave local minima in boxes too small for the projection search. The
//! block fit descends. When it slows, search along the path it travelled and
//! along single axes, then descend from other starting points. Every choice
//! follows from measured inputs and costs, never from the remaining budget.
use super::block::{delta, magnitude, shifted, Blocks};
use super::{perturb, Surrogate, Visited};

// A measured or carried cost on one axis, relative to the incumbent.
#[derive(Clone, Copy)]
struct Knot {
    at: u128,
    cost: f64,
    // The line this was measured on. Another line's costs carry over up to
    // a constant if the axes contribute separately.
    line: usize,
}

// The cost along one axis through the incumbent. Coordinates stay exact.
struct Profile {
    axis: usize,
    max: u128,
    // The incumbent's coordinate, always one of the knots.
    home: u128,
    knots: Vec<Knot>,
    // Most recent response of the block fit's own probes, per unit.
    slope: f64,
    // The largest improvement that the slopes allow, and where to look.
    gain: f64,
    next: u128,
}

impl Profile {
    const LIMIT: usize = 64;

    // Descend from both ends of each interval at a rate taken from nearby
    // slopes. The steepest slope anywhere counts in proportion to the width,
    // so one jump does not make every narrow interval look promising.
    fn plan(&mut self) {
        let k = &self.knots;
        let last = k.len() - 1;
        let mut slopes = [0.; Self::LIMIT];
        for (slope, w) in slopes.iter_mut().zip(k.windows(2)) {
            *slope = (w[1].cost - w[0].cost).abs() / magnitude(w[1].at - w[0].at);
        }
        let slopes = &slopes[..last];
        let steepest = slopes.iter().copied().fold(self.slope, f64::max);
        let (below, above) = (k[0].at, self.max - k[last].at);
        let widest = k
            .windows(2)
            .map(|w| w[1].at - w[0].at)
            .fold(below.max(above), u128::max);
        let rate = |i: usize, width: u128| {
            slopes[i.saturating_sub(1)..(i + 2).min(last)]
                .iter()
                .copied()
                .fold(steepest * (magnitude(width) / magnitude(widest)), f64::max)
        };
        let low = k.iter().map(|p| p.cost).fold(0., f64::min);
        (self.gain, self.next) = (0., 0);
        let mut offer = |gain: f64, at: u128| {
            if gain > self.gain {
                (self.gain, self.next) = (gain, at);
            }
        };
        // Look two thirds of the way to an unmeasured end.
        if below > 0 {
            let reach = magnitude(below - below / 3);
            offer(reach * rate(0, below) - (k[0].cost - low), below / 3);
        }
        if above > 0 {
            let reach = magnitude(above - above / 3);
            let rate = rate(last.saturating_sub(1), above);
            offer(reach * rate - (k[last].cost - low), self.max - above / 3);
        }
        for (i, w) in k.windows(2).enumerate() {
            let [a, b] = [w[0], w[1]];
            let width = b.at - a.at;
            let rate = rate(i, width);
            if width < 2 || rate <= 0. {
                continue;
            }
            // The two descents meet here, measured from the cheaper end.
            let step = (magnitude(width) - (a.cost - b.cost).abs() / rate).max(0.) / 2.;
            let near = (step as u128).min(width - 1);
            let at = if near == 0 {
                a.at + width / 2
            } else if a.cost < b.cost {
                a.at + near
            } else {
                b.at - near
            };
            offer(step * rate - (a.cost.min(b.cost) - low), at);
        }
    }

    fn estimate(&self, at: u128) -> f64 {
        let k = &self.knots;
        match k.partition_point(|p| p.at < at) {
            0 => k.first().map_or(0., |p| p.cost),
            i if i == k.len() => k[i - 1].cost,
            i => {
                let (a, b) = (k[i - 1], k[i]);
                let part = magnitude(at - a.at) / magnitude(b.at - a.at);
                a.cost + (b.cost - a.cost) * part
            }
        }
    }

    fn insert(&mut self, knot: Knot) {
        if self.knots.len() == Self::LIMIT {
            // Halve the resolution instead of rescanning an unbounded list.
            let mut keep = false;
            self.knots.retain(|k| {
                keep = !keep;
                keep || k.at == self.home
            });
        }
        let i = self.knots.partition_point(|k| k.at < knot.at);
        if self.knots.get(i).is_some_and(|k| k.at == knot.at) {
            self.knots[i] = knot;
        } else {
            self.knots.insert(i, knot);
        }
    }

    // Express every cost relative to a new incumbent at this coordinate.
    fn rebase(&mut self, at: u128, line: usize) {
        let base = self.estimate(at);
        for k in &mut self.knots {
            k.cost -= base;
        }
        self.home = at;
        self.insert(Knot { at, cost: 0., line });
    }

    // Forget carried costs if they fail to predict a new measurement. The
    // axes interact, so another line says little about this one. The
    // incumbent lies on every line through it.
    fn learn(&mut self, knot: Knot) {
        if self.knots.iter().any(|k| k.line != knot.line) {
            let (low, high) = self
                .knots
                .iter()
                .fold((0f64, 0f64), |(l, h), k| (l.min(k.cost), h.max(k.cost)));
            if (knot.cost - self.estimate(knot.at)).abs() > 0.3 * (high - low) {
                self.knots
                    .retain(|k| k.line == knot.line || k.at == self.home);
            }
        }
        self.insert(knot);
    }
}

// Extend the move from an earlier incumbent to the current one. In a narrow
// valley the two lie along its floor, while each block step crosses it.
struct Path {
    origin: usize,
    step: Vec<f64>,
    // Multiples of the move and their costs, in order.
    knots: Vec<(f64, f64)>,
    pending: Option<f64>,
}

impl Path {
    const TRIALS: usize = 3;

    fn new(model: &Surrogate, old: usize, origin: usize) -> Self {
        let (a, b) = (&model.observations[old], &model.observations[origin]);
        Self {
            origin,
            step: b
                .input
                .iter()
                .zip(&a.input)
                .map(|(&x, &y)| delta(x, y))
                .collect(),
            knots: vec![(-1., delta(a.value, b.value)), (0., 0.)],
            pending: None,
        }
    }

    // Keep extending while the cost falls, then fit the bracketed minimum.
    fn next(&mut self, model: &Surrogate) -> Option<Vec<u128>> {
        let origin = &model.observations[self.origin];
        if let Some(t) = self.pending.take() {
            let cost = delta(model.observations.last()?.value, origin.value);
            let i = self.knots.partition_point(|k| k.0 < t);
            self.knots.insert(i, (t, cost));
        }
        let k = &self.knots;
        if k.len() == 2 + Self::TRIALS {
            return None;
        }
        let i = (0..k.len()).min_by(|&i, &j| k[i].1.total_cmp(&k[j].1))?;
        let t = if i + 1 == k.len() {
            2. * k[i].0 + 1.
        } else if i == 0 || k.len() > 2 + i {
            // The bracket already contains a fitted point.
            return None;
        } else {
            let (a, b) = (k[i].0 - k[i - 1].0, k[i + 1].0 - k[i].0);
            let l = (k[i - 1].1 - k[i].1) / a;
            let r = (k[i + 1].1 - k[i].1) / b;
            if l + r <= 0. {
                return None;
            }
            k[i].0 + (l * b - r * a) / (2. * (l + r))
        };
        self.pending = Some(t);
        let mut x = origin.input.clone();
        for ((x, &max), &step) in x.iter_mut().zip(&model.spans).zip(&self.step) {
            *x = shifted(*x, max, t * step);
        }
        Some(x)
    }
}

enum Turn {
    Descend,
    Follow(Option<Path>),
    // The axis whose profile awaits a measurement.
    Axes(Option<usize>),
}

pub(super) struct Regions {
    turn: Turn,
    // The incumbent of the region being searched, not always the best point.
    home: usize,
    // The region's first observation, and when to compare its progress next.
    opened: usize,
    begin: usize,
    review: usize,
    reference: Option<u128>,
    alternate: bool,
    arriving: bool,
    pass: usize,
    // Start of the current turn and the gain per call on earlier turns.
    first: usize,
    from: u128,
    descent: f64,
    lines: Option<f64>,
    running: bool,
    trail: Vec<usize>,
    slopes: Vec<f64>,
    profiles: Vec<Profile>,
    origin: Option<usize>,
    line: usize,
}

impl Regions {
    // Up to this many axes, search each one before the first descent. That
    // finds the better wells early. In larger boxes it delays the descent
    // too long if the cost is smooth.
    const OPENING: usize = 16;

    pub(super) fn new() -> Self {
        Self {
            turn: Turn::Descend,
            home: 0,
            opened: 0,
            begin: 0,
            review: 0,
            reference: None,
            alternate: false,
            arriving: false,
            pass: 0,
            first: 0,
            from: 0,
            descent: 0.,
            lines: None,
            running: false,
            trail: Vec::new(),
            slopes: Vec::new(),
            profiles: Vec::new(),
            origin: None,
            line: 0,
        }
    }

    // Start counting progress from this incumbent.
    fn enter(&mut self, model: &Surrogate, opened: usize, home: usize, axes: usize) {
        (self.opened, self.home) = (opened, home);
        self.begin = model.observations.len();
        self.review = 2 * axes;
        self.reference = None;
        self.first = self.begin;
        self.from = model.observations[home].value;
        self.lines = None;
        self.running = false;
        self.trail.clear();
        self.trail.push(home);
        self.turn = if axes > Self::OPENING {
            Turn::Descend
        } else {
            // Nothing to beat yet, so stop at the end of the trial.
            self.descent = f64::INFINITY;
            self.prepare(model);
            Turn::Axes(None)
        };
    }

    // Compare the region's cost when its call count doubles. Close it if the
    // latest half contributed less than 1% of its improvement.
    fn exhausted(&mut self, model: &Surrogate) -> bool {
        let count = model.observations.len();
        if count - self.begin < self.review {
            return false;
        }
        self.review = 2 * (count - self.begin);
        let now = model.observations[self.home].value;
        let total = model.observations[self.opened].value.saturating_sub(now);
        self.reference
            .replace(now)
            .is_some_and(|before| magnitude(before - now) <= 0.01 * magnitude(total))
    }

    // Gain per call since the turn began, then restart the count.
    fn settle(&mut self, model: &Surrogate) -> (f64, f64) {
        let count = model.observations.len();
        let now = model.observations[self.home].value;
        let gain = magnitude(self.from.saturating_sub(now));
        let calls = (count - self.first).max(1);
        (self.first, self.from) = (count, now);
        (gain, gain / calls as f64)
    }

    // None asks the caller for a sample from the whole box.
    pub(super) fn next(
        &mut self,
        blocks: &mut Blocks,
        model: &Surrogate,
        best: usize,
        rng: &mut u64,
        seen: &Visited,
    ) -> Option<(Vec<u128>, u128)> {
        let log = &model.observations;
        let last = log.len() - 1;
        let axes = blocks.count();
        let fresh = |x: Vec<u128>| {
            let (x, key) = Visited::point(x);
            (!seen.contains(model, &x, key)).then_some((x, key))
        };
        if self.trail.is_empty() {
            self.enter(model, 0, best, axes);
        } else if self.arriving {
            self.arriving = false;
            self.enter(model, last, last, axes);
        } else {
            if let Turn::Descend = self.turn {
                self.note(blocks, model);
            }
            if log[last].value < log[self.home].value {
                self.home = last;
            }
        }
        loop {
            match &mut self.turn {
                Turn::Descend => {
                    if !(self.running && blocks.pass_over()) {
                        self.running = true;
                        if let Some((x, key)) = blocks.next(model, self.home, rng, seen) {
                            if !seen.contains(model, &x, key) {
                                return Some((x, key));
                            }
                        }
                        // A flat or repeated group has nothing new to measure.
                        blocks.restart();
                        continue;
                    }
                    self.running = false;
                    // Judge the last group before another search measures.
                    blocks.review(model, self.home);
                    if self.exhausted(model) {
                        self.alternate = !self.alternate;
                        if self.alternate {
                            // Leave the best region for a point elsewhere.
                            self.pass = blocks.reopen(0);
                            self.arriving = true;
                            return fresh(perturb(model, best, rng, false));
                        }
                        blocks.reopen(self.pass);
                        self.enter(model, best, best, axes);
                        continue;
                    }
                    let old = self.trail[self.trail.len() / 2];
                    self.trail.push(self.home);
                    let path = (old != self.home).then(|| Path::new(model, old, self.home));
                    self.turn = Turn::Follow(path);
                }
                Turn::Follow(path) => {
                    if let Some(point) = path.as_mut().and_then(|p| p.next(model)).and_then(fresh) {
                        return Some(point);
                    }
                    let (gain, rate) = self.settle(model);
                    self.descent = rate;
                    // Keep descending while it beats the axis search. Before
                    // trying one, wait for a pass to add little.
                    let total = log[self.opened].value.saturating_sub(log[self.home].value);
                    if self
                        .lines
                        .map_or(gain > 0.125 * magnitude(total), |r| rate > r)
                    {
                        self.turn = Turn::Descend;
                        continue;
                    }
                    self.prepare(model);
                    self.turn = Turn::Axes(None);
                }
                Turn::Axes(chosen) => {
                    if let Some(i) = chosen.take() {
                        self.absorb(model, i);
                    }
                    if let Some((i, point)) = self.probe(model, axes, fresh) {
                        self.turn = Turn::Axes(Some(i));
                        return Some(point);
                    }
                    let idle = log.len() == self.first;
                    let rate = self.settle(model).1;
                    self.lines = Some(rate);
                    if rate <= self.descent {
                        self.turn = Turn::Descend;
                    }
                    if idle {
                        // Neither search has anything to try from here.
                        return None;
                    }
                }
            }
        }
    }

    // The block fit measures one axis at a time from a common anchor. Keep
    // the slopes so that axes without a response never cost a line search.
    fn note(&mut self, blocks: &Blocks, model: &Surrogate) {
        let log = &model.observations;
        if let Some((anchor, j)) = blocks.probed(log.len(), self.home) {
            let (a, b) = (&log[anchor], &log[log.len() - 1]);
            if a.input[j] != b.input[j] {
                self.slopes.resize(model.spans.len(), f64::NAN);
                let slope = (delta(b.value, a.value) / delta(b.input[j], a.input[j])).abs();
                self.slopes[j] = slope.max(0.5 * self.slopes[j]);
            }
        }
    }

    fn prepare(&mut self, model: &Surrogate) {
        if self.profiles.is_empty() {
            self.profiles = (0..)
                .zip(&model.spans)
                .filter(|(_, &max)| max != 0)
                .map(|(axis, &max)| Profile {
                    axis,
                    max,
                    home: 0,
                    knots: Vec::new(),
                    slope: 0.,
                    gain: 0.,
                    next: 0,
                })
                .collect();
        }
        let moved = self.origin.replace(self.home) != Some(self.home);
        self.line += usize::from(moved);
        // Before any probe of an axis, let it explain the first differences.
        let first = model.observations.iter().take(3).map(|o| o.value);
        let range = magnitude(first.clone().fold(0, u128::max) - first.fold(u128::MAX, u128::min));
        for p in &mut self.profiles {
            if moved {
                p.rebase(model.observations[self.home].input[p.axis], self.line);
            }
            p.slope = match self.slopes.get(p.axis) {
                Some(&slope) if !slope.is_nan() => slope,
                _ if p.knots.len() > 1 => 0.,
                _ => range / magnitude(p.max),
            };
            p.plan();
        }
    }

    fn absorb(&mut self, model: &Surrogate, i: usize) {
        let log = &model.observations;
        let origin = self.origin.expect("prepared profiles");
        let trial = &log[log.len() - 1];
        let p = &mut self.profiles[i];
        if self.slopes.get(p.axis).is_none_or(|s| s.is_nan()) {
            // The profile now has a measured slope of its own.
            p.slope = 0.;
        }
        let cost = delta(trial.value, log[origin].value);
        p.learn(Knot {
            at: trial.input[p.axis],
            cost,
            line: self.line,
        });
        if self.home != origin {
            // Only this axis moved, so its own knots stay on the same line.
            let old = self.line;
            self.line += 1;
            for k in &mut p.knots {
                k.cost -= cost;
                if k.line == old {
                    k.line = self.line;
                }
            }
            p.home = trial.input[p.axis];
            self.origin = Some(self.home);
        }
        p.plan();
    }

    // Spend each call on the axis that promises the largest improvement.
    fn probe(
        &mut self,
        model: &Surrogate,
        axes: usize,
        fresh: impl Fn(Vec<u128>) -> Option<(Vec<u128>, u128)>,
    ) -> Option<(usize, (Vec<u128>, u128))> {
        let log = &model.observations;
        let used = log.len() - self.first;
        let gain = magnitude(self.from - log[self.home].value);
        // After about two probes per axis, continue only while this beats the
        // last descent.
        let trial = 2 * (axes + 1);
        if used >= 2 * trial || (used >= trial && gain <= self.descent * used as f64) {
            return None;
        }
        let total = log[self.opened].value.saturating_sub(log[self.home].value);
        let least = 0.0005 * magnitude(total.max(1));
        loop {
            let (i, p) = self
                .profiles
                .iter_mut()
                .enumerate()
                .filter(|(_, p)| p.gain > least)
                .max_by(|(i, a), (j, b)| a.gain.total_cmp(&b.gain).then(j.cmp(i)))?;
            let mut x = log[self.home].input.clone();
            x[p.axis] = p.next;
            if let Some(point) = fresh(x) {
                return Some((i, point));
            }
            // Already measured. Wait for this profile to change.
            p.gain = 0.;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn profile(max: u128, knots: &[(u128, f64)]) -> Profile {
        Profile {
            axis: 0,
            max,
            home: knots[0].0,
            knots: knots
                .iter()
                .map(|&(at, cost)| Knot { at, cost, line: 1 })
                .collect(),
            slope: 0.,
            gain: 0.,
            next: 0,
        }
    }

    #[test]
    fn a_plan_descends_between_measured_points_at_full_width() {
        // Equal costs and a steep neighbor leave the most room halfway.
        let quarter = u128::MAX / 4;
        let mut p = profile(
            u128::MAX,
            &[(0, 4.), (quarter, 0.), (3 * quarter, 0.), (u128::MAX, 4.)],
        );
        p.plan();
        assert!(p.gain > 0.);
        assert!(p.next.abs_diff(2 * quarter) < quarter / 1000);
        // No measured response promises nothing.
        let mut p = profile(u128::MAX, &[(quarter, 0.), (3 * quarter, 0.)]);
        p.plan();
        assert_eq!(p.gain, 0.);
        // The block fit's response opens the unmeasured side.
        let mut p = profile(100, &[(90, 0.)]);
        p.slope = 1.;
        p.plan();
        assert_eq!((p.next, p.gain), (30, 60.));
    }

    #[test]
    fn carried_costs_survive_only_while_they_predict() {
        let knots = [(0, 10.), (50, 0.), (100, 10.)];
        for (cost, kept) in [(5., 4), (9., 2)] {
            let mut p = profile(100, &knots);
            p.rebase(50, 2);
            p.learn(Knot {
                at: 75,
                cost,
                line: 2,
            });
            assert_eq!(p.knots.len(), kept);
            assert!(p.knots.windows(2).all(|w| w[0].at < w[1].at));
        }
    }

    #[test]
    fn a_surprise_never_drops_the_incumbent() {
        // Another axis improved the incumbent, so its knot has an old line.
        let mut p = profile(100, &[(50, 0.), (0, 10.)]);
        p.knots.reverse();
        p.learn(Knot {
            at: 75,
            cost: 90.,
            line: 2,
        });
        let at: Vec<_> = p.knots.iter().map(|k| k.at).collect();
        assert_eq!((p.home, at), (50, vec![50, 75]));
    }

    #[test]
    fn a_profile_stays_small_and_keeps_its_incumbent() {
        // On a plateau every cost equals the incumbent's.
        for slope in [0., 1.] {
            let mut p = profile(u128::MAX, &[(1000, 0.)]);
            for i in 1..1000u128 {
                p.insert(Knot {
                    at: i * 7919 % 100_000,
                    cost: slope * i as f64,
                    line: 1,
                });
                p.plan();
                assert!(p.knots.len() <= Profile::LIMIT);
                assert!(p.knots.iter().any(|k| k.at == 1000));
            }
        }
    }
}
