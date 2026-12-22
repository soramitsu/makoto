//! Fit one group of coordinates at a time. Only measurements from that
//! group enter the fit. Early responses guide the choice of probes.
use super::{word, Observation, Surrogate, Visited};
use std::ops::Range;

pub(super) const BLOCK: usize = 8;
const RAY_TRIALS: usize = 256;
const ROWS: usize = 64;
const SWEEP_ROWS: usize = ROWS * 2;
const MAX_PERIOD: usize = 96;
const DECAY_WINDOW: usize = MAX_PERIOD / 2;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Strategy {
    Local,
    Orthogonal,
    CornerSweep,
    Coordinate,
    Ray,
}

// A coordinate sweep can strand the incumbent on a narrow local minimum.
// Resume the interrupted block fit with its own ordering and random stream.
struct Resume {
    axes: Vec<usize>,
    pass: usize,
    end: usize,
    stream: u64,
    best: usize,
}

pub(super) struct Blocks {
    // The caller has already checked all spans when forming the corners.
    uniform_word: bool,
    resume: Option<Resume>,
    local_best: Option<usize>,
    slow_decay: Option<bool>,
    axes: Vec<usize>,
    group: Range<usize>,
    pass: usize,
    strategy: Strategy,
    alternative: Strategy,
    failed_descent: bool,
    plateau: bool,
    allow_wide: bool,
    probe_peak: f64,
    // The best point is allowed to change during a block. Keep the original
    // anchor for the one-sided differences and both trials on the fitted line.
    anchor: usize,
    start: Option<usize>,
    slope: f64,
    ray: Vec<f64>,
    projection: Option<Box<Projection>>,
}

fn shuffle(axes: &mut [usize], rng: &mut u64) {
    for i in (1..axes.len()).rev() {
        axes.swap(i, word(rng) as usize % (i + 1));
    }
}

// Reuse initial permutations when searches alternate between dimensions.
// Twelve slots for up to 1024 axes and one for up to 2048 use at most 28 KiB
// of packed indices per thread. No spans, costs or observations are cached.
fn first_order(axes: &mut Vec<usize>, dimension: usize, rng: &mut u64) -> bool {
    const SMALL: usize = 12;
    thread_local! {
        static ORDERS: std::cell::RefCell<[Vec<u16>; SMALL + 1]> = const {
            std::cell::RefCell::new([const { Vec::new() }; SMALL + 1])
        };
    }
    const LIMIT: usize = 2048;
    static DRAWS: [u64; LIMIT] = {
        let mut draws = [0; LIMIT];
        let mut state = super::SEED;
        let mut i = 0;
        while i < LIMIT {
            draws[i] = word(&mut state) as u64;
            i += 1;
        }
        draws
    };
    dimension <= LIMIT
        && ORDERS
            .try_with(|slot| {
                let mut orders = slot.borrow_mut();
                // Keep the twelve most recently used small permutations.
                // Check lengths directly so any set of twelve sizes can share
                // the cache, regardless of their spacing.
                let saved = if dimension <= LIMIT / 2 {
                    let small = &mut orders[..SMALL];
                    let index = small
                        .iter()
                        .position(|v| v.len() == dimension)
                        .unwrap_or(small.len() - 1);
                    small[..=index].rotate_right(1);
                    &mut small[0]
                } else {
                    &mut orders[SMALL]
                };
                if saved.len() == dimension {
                    axes.clear();
                    axes.extend(saved.iter().map(|&j| usize::from(j)));
                } else {
                    if axes.is_empty() {
                        axes.extend(0..dimension);
                    }
                    // The draws repeat on a cache miss, even as the moduli vary.
                    for (i, &draw) in (1..dimension).rev().zip(&DRAWS) {
                        axes.swap(i, draw as usize % (i + 1));
                    }
                    saved.clear();
                    saved.reserve_exact(dimension);
                    saved.extend(axes.iter().map(|&j| j as u16));
                }
                *rng = rng.wrapping_add(super::STRIDE.wrapping_mul(dimension as u64 - 1));
            })
            .is_ok()
}

impl Blocks {
    // An empty vector with a positive count denotes all axes. Leave
    // the buffer empty until the initial order is known in begin().
    pub(super) fn new(axes: &mut Vec<usize>, count: usize, uniform_word: bool) -> Option<Self> {
        (count >= BLOCK).then(|| Self {
            axes: std::mem::take(axes),
            uniform_word,
            resume: None,
            local_best: None,
            slow_decay: None,
            group: 0..count,
            pass: 0,
            strategy: Strategy::Local,
            alternative: Strategy::Local,
            failed_descent: false,
            plateau: false,
            allow_wide: false,
            probe_peak: 0.,
            anchor: 0,
            start: None,
            slope: 0.,
            ray: Vec::new(),
            projection: None,
        })
    }

    pub(super) fn restart(&mut self) {
        // Never use a fallback measurement as a row of a balanced batch.
        if self
            .projection
            .as_ref()
            .is_some_and(|p| !p.columns.is_empty())
        {
            self.projection = None;
            self.switch(Strategy::Local);
        }
        // A missing finite difference invalidates the entire direction.
        if self.strategy == Strategy::Ray {
            self.switch(Strategy::Local);
        }
        self.start = None;
        self.failed_descent = false;
    }

    fn switch(&mut self, strategy: Strategy) {
        self.strategy = strategy;
        self.alternative = Strategy::Local;
        self.group.end = self.axes.len();
        self.pass = 0;
    }

    // Keep the less frequent paths outside the per-probe frame.
    #[inline(never)]
    fn review(&mut self, model: &Surrogate, best: usize, rng: u64) {
        // Try one mixed group. If it failed to improve the anchor, resume
        // the local search without spending another sweep on this model.
        if self.strategy == Strategy::Orthogonal {
            if self.pass == 1 && self.group.start == 0 && best == self.anchor {
                self.switch(Strategy::Local);
            }
            return;
        }
        if self.strategy != Strategy::Local {
            return;
        }
        let gain = delta(
            model.observations[self.anchor].value,
            model.observations[best].value,
        );
        // Keep a productive local fit. Only the first group may initiate
        // the offset sweep.
        if self.alternative == Strategy::CornerSweep {
            self.alternative = Strategy::Local;
            if gain <= 4. * self.probe_peak {
                self.switch(Strategy::CornerSweep);
            }
        }
        if gain > 3. * self.probe_peak {
            self.allow_wide = false;
        }
        // Reconsider even after an early strong step. A successful line
        // refinement keeps the local fit unless responses were extreme.
        if self.failed_descent && !self.plateau && model.observations.len() <= 3 + 6 * (BLOCK + 2) {
            let refined = model.observations.last().unwrap().value;
            match self.alternative {
                Strategy::Ray if best == 0 => self.switch(Strategy::Ray),
                Strategy::Orthogonal if refined >= model.observations[self.anchor].value => {
                    self.switch(Strategy::Orthogonal);
                }
                Strategy::Coordinate if gain <= self.probe_peak => {
                    self.strategy = Strategy::Coordinate;
                    // When the cap binds, even one scale can cover only a small
                    // fraction of the axes. Keep sweeping the wide box.
                    if self.axes.len() / 3 < MAX_PERIOD {
                        self.resume = Some(Resume {
                            axes: self.axes.clone(),
                            pass: self.pass,
                            end: self.group.end,
                            stream: rng,
                            best,
                        });
                    }
                }
                _ => {}
            }
        }
        self.failed_descent = false;
    }

    #[inline(never)]
    fn begin(&mut self, best: usize, count: usize, rng: &mut u64, dimension: usize) {
        let mut first = self.group.end;
        if first == self.axes.len() || self.axes.is_empty() {
            // Only the initial permutation of a fully movable box depends
            // solely on dimension. A duplicate corner can already have
            // consumed draws, so check the stream as well as the count.
            if count != 3
                || first != dimension
                || *rng != super::SEED
                || !first_order(&mut self.axes, dimension, rng)
            {
                if self.axes.is_empty() {
                    self.axes.extend(0..dimension);
                }
                shuffle(&mut self.axes, rng);
            }
            first = 0;
            self.pass += 1;
        }
        // Cover the box quickly, then use smaller groups for refinement.
        let width = match self.strategy {
            Strategy::Orthogonal => ROWS - 1,
            Strategy::Ray => self.axes.len(),
            Strategy::CornerSweep if self.pass == 1 => SWEEP_ROWS - 1,
            Strategy::CornerSweep => BLOCK,
            _ if self.pass == 1 => BLOCK,
            _ => BLOCK / 2,
        };
        self.group = first..(first + width).min(self.axes.len());
        self.anchor = best;
        self.start = Some(count);
    }

    // Only the point used to generate proposals is local. The caller keeps
    // the best measurement over both searches and the shared visited index.
    fn incumbent(&mut self, log: &[Observation], best: usize, rng: &mut u64) -> usize {
        if let Some(local) = &mut self.local_best {
            let last = log.len() - 1;
            if log[last].value < log[*local].value {
                *local = last;
            }
            return *local;
        }
        if let Some(saved) = self
            .resume
            .take_if(|_| log.len() >= 16 * (self.axes.len() / 3).max(16))
        {
            self.switch(Strategy::Local);
            self.pass = saved.pass;
            self.axes = saved.axes;
            self.group.end = saved.end;
            *rng = saved.stream;
            self.local_best = Some(saved.best);
            self.start = None;
            return saved.best;
        }
        best
    }

    #[inline(never)]
    fn ray_trial(
        &mut self,
        model: &Surrogate,
        probes: &[Observation],
        seen: &Visited,
    ) -> Option<(Vec<u128>, u128)> {
        let axes = &self.axes;
        let anchor = self.anchor;
        let origin = &model.observations[anchor];
        let mut x = origin.input.clone();
        // Use small one-sided readings to estimate a full direction,
        // then cover progressively finer intervals on its downhill ray.
        if let Some(&j) = axes.get(probes.len()) {
            // The anchor is the upper midpoint. Move toward the lower
            // corner by roughly sqrt(f64::EPSILON) of the half span.
            x[j] -= (model.spans[j] >> 27).max(1);
            return Some(changed_axis(seen, anchor, origin, x, j));
        }
        let trial = probes.len() - axes.len();
        if trial == 0 {
            self.ray = direction(axes, &model.spans, probes, origin)?;
        }
        // Binary radical inverse gives 1/2, 1/4, 3/4, 1/8, ...
        let step = ((trial + 1) as u64).reverse_bits() as f64 / u64::MAX as f64 * 0.25;
        for (&j, &g) in axes.iter().zip(&self.ray) {
            let max = model.spans[j];
            x[j] = shifted(x[j], max, -step * g * magnitude(max));
        }
        if trial + 1 == RAY_TRIALS {
            self.switch(Strategy::Local);
            self.start = None;
        }
        Some(Visited::point(x))
    }

    pub(super) fn next(
        &mut self,
        model: &Surrogate,
        best: usize,
        rng: &mut u64,
        seen: &Visited,
    ) -> Option<(Vec<u128>, u128)> {
        let count = model.observations.len();
        if matches!(
            count,
            Projection::WINDOW
                | Projection::RECHECK
                | Projection::THIRD_WINDOW
                | Projection::EARLY_CHECK
                | Projection::RECOVERY
        ) && self.projection.is_none()
            && self.axes.len() / 3 >= MAX_PERIOD
            && matches!(self.strategy, Strategy::Local | Strategy::Coordinate)
        {
            self.projection =
                Projection::consider(&model.observations, self.axes.len(), self.uniform_word)
                    .map(Box::new);
        }
        if let Some(projection) = self.projection.as_mut() {
            if count == Projection::RECOVERY
                && projection.start == Projection::DELAYED
                && self.axes.len() > 2 * Projection::RECOVERY
            {
                projection.review_wait(&model.observations, best);
            }
            if projection.start <= count {
                return projection.next(model, best, &self.axes, rng, seen);
            }
        }
        let best = self.incumbent(&model.observations, best, rng);
        if self.start.is_none() {
            self.review(model, best, *rng);
            self.begin(best, count, rng, model.spans.len());
        }
        let axes = &self.axes[self.group.clone()];
        let start = self.start?;
        let probes = &model.observations[start..];
        if self.strategy == Strategy::Ray {
            return self.ray_trial(model, probes, seen);
        }
        let offset = self.strategy == Strategy::CornerSweep;
        let sweep = offset && self.pass == 1;
        let rows = (axes.len() + 1).next_power_of_two();
        // Reuse the first probe's inactive coordinates and key for the
        // remaining rows. Apply the final direction at the incumbent.
        let anchor = if sweep && !probes.is_empty() && probes.len() < rows {
            start
        } else if self.strategy == Strategy::Coordinate {
            best
        } else {
            self.anchor
        };
        let origin = &model.observations[anchor];
        let mut x = origin.input.clone();
        // Exact ties suggest steps too small to cross a plateau. Give each
        // scale two sweeps in that case. Reopen after eight scales.
        let cadence = if self.plateau { 2 } else { 1 };
        let level = if offset {
            self.pass.saturating_sub(2) % 8
        } else {
            ((self.pass - 1) / cadence) % 8
        };
        if sweep || self.strategy == Strategy::Orthogonal {
            if sweep && probes.len() < rows {
                for &j in axes {
                    x[j] = model.spans[j].div_ceil(2);
                }
                if probes.is_empty() {
                    // Holding unvisited coordinates at the better measured
                    // corner can distinguish directions near a symmetric center.
                    let corner = if model.observations[1].value < model.observations[2].value {
                        1
                    } else {
                        2
                    };
                    for &j in &self.axes[self.group.end..] {
                        x[j] = model.observations[corner].input[j];
                    }
                }
            }
            if probes.len() == rows {
                self.start = None;
            }
            orthogonal(&mut x, axes, &model.spans, probes, rows, level, sweep)?;
            if sweep && probes.is_empty() {
                return Some(Visited::point(x));
            }
        } else if let Some(&j) = axes.get(probes.len()) {
            let max = model.spans[j];
            // Try a wider slice early if neither of the last two trials
            // became the incumbent. This replaces a probe and costs no calls.
            let step = if offset {
                (max / 10_000).max(1)
            } else if self.strategy == Strategy::Coordinate {
                // Keep each improvement immediately. Try several scales per
                // sweep, bounding the time spent at the largest distances.
                if probes.len() + 1 == axes.len() {
                    self.start = None;
                }
                coordinate_step(
                    max,
                    self.axes.len(),
                    &model.observations,
                    &mut self.slow_decay,
                )
            } else {
                let step = if self.uniform_word {
                    let max = max as u64;
                    (if self.plateau {
                        max / 8
                    } else if self.allow_wide && self.pass <= 2 && start - self.anchor > 2 {
                        max / 3
                    } else {
                        max / 20
                    }) as u128
                } else if self.plateau {
                    max / 8
                } else if self.allow_wide && self.pass <= 2 && start - self.anchor > 2 {
                    max / 3
                } else {
                    max / 20
                };
                (step >> level).max(1)
            };
            // Evaluate both bounds before selecting a sign. The step
            // fits in the chosen direction. Its signed residue updates
            // the weighted key with one product, even for full spans.
            let positive = ((word(rng) & 1 == 0) & (max - x[j] >= step)) | (x[j] < step);
            let delta = if positive { step } else { step.wrapping_neg() };
            x[j] = x[j].wrapping_add(delta);
            let key = seen.keys[anchor].wrapping_add(Visited::term(j, delta));
            return Some((x, key));
        } else if probes.len() == axes.len() {
            // Normalize both gradient and displacement by the axis spans.
            // Keep deltas exact until after subtraction, even near u128::MAX.
            let mut gradient = [0.; BLOCK];
            let mut norm = 0f64;
            self.probe_peak = 0.;
            for ((g, &j), p) in gradient.iter_mut().zip(axes).zip(probes) {
                self.plateau |= p.value == origin.value;
                let change = delta(p.value, origin.value);
                self.probe_peak = self.probe_peak.max(change.abs());
                *g = change * magnitude(model.spans[j]) / delta(p.input[j], x[j]);
                norm = norm.max(g.abs());
            }
            if start == 3 {
                // Compare the first block's response per coordinate with
                // the scale already measured at the two opposite corners.
                let corner = model.observations[1..3]
                    .iter()
                    .map(|p| p.value.abs_diff(origin.value))
                    .max()?;
                let response = self.probe_peak * self.axes.len() as f64;
                self.allow_wide = response <= 0.5 * magnitude(corner);
                self.alternative = alternative(
                    self.axes.len(),
                    &model.observations,
                    self.anchor,
                    &gradient,
                    norm,
                    self.probe_peak,
                    corner,
                );
            }
            if norm == 0. {
                return None;
            }
            let radius = if offset {
                norm = (gradient.iter().map(|v| v * v).sum::<f64>() / axes.len() as f64).sqrt();
                0.006 / (1u32 << level) as f64
            } else {
                0.30 / (1u32 << level) as f64
            };
            self.slope = 0.;
            for (&j, g) in axes.iter().zip(gradient) {
                let max = model.spans[j];
                x[j] = shifted(x[j], max, -radius * (g / norm) * magnitude(max));
                self.slope += g * delta(x[j], origin.input[j]) / magnitude(max);
            }
        } else {
            self.start = None;
            let trial = probes.last()?;
            self.failed_descent = trial.value >= origin.value;
            // Fit f(t) - f(0) = slope*t + curvature*t² using the measured
            // step at t=1. A nearly linear slice suggests trying its bounds.
            let curvature = delta(trial.value, origin.value) - self.slope;
            for &j in axes {
                let max = model.spans[j];
                let step = delta(trial.input[j], x[j]);
                if curvature.abs() <= -0.01 * self.slope {
                    x[j] = match trial.input[j].cmp(&x[j]) {
                        std::cmp::Ordering::Less => 0,
                        std::cmp::Ordering::Greater => max,
                        std::cmp::Ordering::Equal => x[j],
                    };
                } else {
                    let scale = if curvature < 0. {
                        1.5
                    } else {
                        (-0.5 * self.slope / curvature).min(2.)
                    };
                    x[j] = shifted(x[j], max, scale * step);
                }
            }
        }

        // Weight the change once. Distributivity holds modulo 2^128.
        let key = axes.iter().fold(seen.keys[anchor], |sum, &j| {
            sum.wrapping_add(Visited::term(j, x[j].wrapping_sub(origin.input[j])))
        });
        Some((x, key))
    }
}

// Use the initial eight probes and the two corners to choose a fallback.
// On a sparse response, mixing axes can hide the few slopes that matter.
fn alternative(
    d: usize,
    log: &[Observation],
    anchor: usize,
    gradient: &[f64],
    norm: f64,
    peak: f64,
    corner: u128,
) -> Strategy {
    if d < ROWS / 2 {
        return Strategy::Local;
    }
    let probes = &log[3..3 + BLOCK];
    let origin = log[anchor].value;
    let least = probes
        .iter()
        .map(|p| delta(p.value, origin))
        .fold(f64::INFINITY, f64::min);
    // Comparable, strictly uphill changes suggest the probe radius is too large.
    if anchor == 0 && least >= peak / 2. && least < peak {
        return Strategy::Ray;
    }
    let ratio = peak * d as f64 / magnitude(corner).max(1.);
    if ratio > 16. {
        return Strategy::Coordinate;
    }
    // Nearly equal corners can mask large changes nearer the midpoint.
    if d >= SWEEP_ROWS && anchor == 0 && least < 0. {
        let spread = log[1].value.abs_diff(log[2].value);
        let average = probes
            .iter()
            .map(|p| magnitude(p.value.abs_diff(origin)))
            .sum::<f64>()
            / BLOCK as f64;
        if magnitude(spread) * 16. <= magnitude(corner)
            && average * d as f64 >= 0.375 * magnitude(corner)
        {
            return Strategy::CornerSweep;
        }
    }
    if (0.0625..=1.5).contains(&ratio)
        && gradient.iter().filter(|g| g.abs() >= norm / 32.).count() >= 3 * BLOCK / 4
    {
        Strategy::Orthogonal
    } else {
        Strategy::Local
    }
}

fn coordinate_step(
    max: u128,
    d: usize,
    log: &[Observation],
    slow_decay: &mut Option<bool>,
) -> u128 {
    let count = log.len();
    let period = (d / 3).clamp(16, MAX_PERIOD);
    if period < MAX_PERIOD {
        return (max >> (1 + (count / period).min(12))).max(1);
    }
    // Compare the early post-fit window with the first block. On wide
    // boxes, slow the decay if variation is large and some trials still
    // cost more than the midpoint. Leave a productive run alone.
    if count >= DECAY_WINDOW
        && *slow_decay.get_or_insert_with(|| {
            let initial = log[..3].iter().map(|p| p.value).min().unwrap();
            let peak = log[3..3 + BLOCK]
                .iter()
                .map(|p| p.value.abs_diff(initial))
                .max()
                .unwrap();
            let window = &log[3 + BLOCK + 2..DECAY_WINDOW];
            let min = window.iter().map(|p| p.value).min().unwrap();
            let max = window.iter().map(|p| p.value).max().unwrap();
            max > log[0].value && max - min > peak.saturating_mul(4)
        })
    {
        let period = (d * 2 / 3).min(512);
        let level = (count / period).min(10);
        let t = (count - level * period).min(period) as f64 / period as f64;
        let scale = (1. - 0.5 * t) / (2u32 << level) as f64;
        step_size(scale * magnitude(max)).min(max / 2).max(1)
    } else {
        (max >> (1 + (count / period).min(10))).max(1)
    }
}

#[inline(always)]
fn changed_axis(
    seen: &Visited,
    anchor: usize,
    origin: &Observation,
    x: Vec<u128>,
    j: usize,
) -> (Vec<u128>, u128) {
    let key = seen.keys[anchor]
        .wrapping_sub(Visited::term(j, origin.input[j]))
        .wrapping_add(Visited::term(j, x[j]));
    (x, key)
}

// The nonconstant columns of a Walsh-Hadamard matrix are balanced and
// mutually orthogonal. Each column represents one axis, each row one
// evaluation. Exclude the all-ones column so a constant cost cancels.
#[inline(never)]
fn orthogonal(
    x: &mut [u128],
    axes: &[usize],
    spans: &[u128],
    probes: &[Observation],
    rows: usize,
    level: usize,
    sweep: bool,
) -> Option<()> {
    let scale = if sweep {
        0.45
    } else {
        0.25 / (1u32 << (2 * level)) as f64
    };
    if probes.len() < rows {
        for (column, &j) in (1..).zip(axes) {
            let positive = (probes.len() & column).count_ones().is_multiple_of(2);
            let step = scale * magnitude(spans[j]);
            x[j] = shifted(x[j], spans[j], if positive { step } else { -step });
        }
        return Some(());
    }
    let mut values = [0.; SWEEP_ROWS];
    walsh(&mut values[..rows], probes);
    let contrasts = &values[1..=axes.len()];
    let rms = (contrasts.iter().map(|v| v * v).sum::<f64>() / axes.len() as f64).sqrt();
    if rms == 0. {
        return None;
    }
    for (&v, &j) in contrasts.iter().zip(axes) {
        // Shrink noisy contrast magnitudes toward an equal-size step.
        let step = if sweep && v != 0. {
            -0.125 * (0.2 * v / rms + 0.8 * v.signum())
        } else {
            -(v / rms) * (scale * 0.5)
        };
        x[j] = shifted(x[j], spans[j], step * magnitude(spans[j]));
    }
    Some(())
}

// Measured centers already live in the observation log. Only keep a
// separate point when starting or sampling from an unmeasured center.
enum Center {
    Measured(usize),
    Proposed(Vec<u128>),
}

impl Center {
    fn input<'a>(&'a self, model: &'a Surrogate) -> &'a [u128] {
        match self {
            Self::Measured(i) => &model.observations[*i].input,
            Self::Proposed(x) => x,
        }
    }
}

#[derive(Clone, Copy)]
enum Directions {
    Random,
    AfterPreview,
    AfterReview,
    Balanced {
        radius: f64,
        stride: f64,
        period: usize,
    },
}

// Randomly project the box onto balanced directions. The early search
// and the recovery search use the same cost contrasts and distinct rows.
struct Projection {
    start: usize,
    keys: [u128; Self::PROBES],
    columns: Vec<u8>,
    signs: Vec<u16>,
    // Allocate only one table. Uniform word-sized boxes can read each
    // pair in half the space, then widen just the selected coordinate.
    narrow: Vec<[u64; 2]>,
    choices: Vec<[u128; 2]>,
    cycle_seed: u64,
    batch: usize,
    rows: usize,
    probes: [usize; Self::PROBES],
    center: Center,
    uniform_word: bool,
    preview: bool,
    extend_review: bool,
    blend_after: Option<usize>,
    directions: Directions,
}

impl Projection {
    // A signed column encodes one bit per probe. The low bit of the
    // column flips the entire pattern. Precompute the parity once.
    const SIGNS: [u16; 2 * Self::PROBES] = {
        let mut signs = [0u16; 2 * Self::PROBES];
        let mut column = 0;
        while column < signs.len() {
            let mut row = 0;
            while row < Self::PROBES {
                let parity = ((2 * row + 1) & column).count_ones() & 1;
                signs[column] |= (parity as u16) << row;
                row += 1;
            }
            column += 1;
        }
        signs
    };
    const WINDOW: usize = 64;
    const RECOVERY_DIRECTIONS: Directions = Directions::Balanced {
        radius: 0.045,
        stride: 0.14,
        period: Self::PROBES,
    };
    const REGROUP: Directions = Directions::Balanced {
        radius: 0.035,
        stride: 0.12,
        period: Self::PROBES,
    };
    const HALF_CYCLE: Directions = Directions::Balanced {
        radius: 0.035,
        stride: 0.125,
        period: Self::WINDOW / 2,
    };
    const WIDE_HALF_CYCLE: Directions = Directions::Balanced {
        radius: 0.04,
        stride: 0.14,
        period: Self::WINDOW / 2,
    };
    const LONG_CYCLE: Directions = Directions::Balanced {
        radius: 0.035,
        stride: 0.14,
        period: Self::WINDOW,
    };
    const EXTENDED: usize = Self::WINDOW + BLOCK;
    const RECHECK: usize = Self::WINDOW * 2;
    const EARLY_CHECK: usize = Self::WINDOW + Self::WINDOW / 2;
    const THIRD_WINDOW: usize = 3 * Self::WINDOW;
    const RECOVERY: usize = 4 * Self::WINDOW;
    const DELAYED: usize = 4 * MAX_PERIOD;
    const PROBES: usize = 16;
    // Finish the batch that spans the 256-call review before regrouping.
    const REVIEW_BATCH: usize = (Self::RECOVERY - Self::WINDOW).div_ceil(Self::PROBES + 1);
    // Reserve the end of the first window for a provisional move.
    // Three batches cost 3 * 17 calls, with one center left unmeasured.
    const PREVIEW_BATCH: usize = 3;
    const PREVIEW_ROWS: usize = Self::WINDOW - Self::PREVIEW_BATCH * (Self::PROBES + 1);

    fn records(mut best: u128, window: &[Observation]) -> usize {
        let mut wins = 0;
        for p in window {
            if p.value < best {
                best = p.value;
                wins += 1;
            }
        }
        wins
    }

    // A few strong records mixed with large setbacks can justify a joint
    // search even before the wider 256-call review. Require progress and
    // setbacks in both windows so that an isolated jump cannot suffice.
    fn sparse_progress(log: &[Observation], initial: u128, peak: u128) -> bool {
        let mut best = log[..3 + BLOCK + 2].iter().map(|p| p.value).min().unwrap();
        let mut wins = 0;
        for window in [&log[3 + BLOCK + 2..Self::WINDOW], &log[Self::WINDOW..]] {
            // Consecutive wins can come from a single productive group.
            // Require records at least one block apart in each window.
            let mut first = window.len();
            let mut last = 0;
            let mut setback = false;
            for (i, p) in window.iter().enumerate() {
                setback |= p.value.saturating_sub(initial) > peak;
                if p.value < best {
                    wins += 1;
                    best = p.value;
                    first = first.min(i);
                    last = i;
                }
            }
            if !setback || last < first + BLOCK || wins * 25 > Self::RECHECK {
                return false;
            }
        }
        initial - best > peak
    }

    #[inline(never)]
    fn consider(log: &[Observation], dimension: usize, uniform_word: bool) -> Option<Self> {
        let initial = log[..3].iter().map(|p| p.value).min()?;
        let spread = log[..3].iter().map(|p| p.value).max()? - initial;
        let peak = log[3..3 + BLOCK]
            .iter()
            .map(|p| p.value.abs_diff(initial))
            .max()?;
        let joint = log[3 + BLOCK].value.min(log[4 + BLOCK].value);
        if magnitude(peak) * dimension as f64 <= 8. * magnitude(spread) {
            return None;
        }
        let window = &log[3 + BLOCK + 2..];
        let gain = initial.saturating_sub(joint);
        let strong_fit = gain > peak.saturating_mul(BLOCK as u128);
        let wide = dimension > 2 * Self::RECOVERY;
        let sparse = log.len() == Self::RECHECK
            && dimension <= Self::DELAYED
            && !strong_fit
            && Self::sparse_progress(log, initial, peak);
        // A corner can be the better anchor. Require a downhill probe
        // as large as any setback on the other axes. If it beat both
        // joint trials and held through the first window, wait for a
        // new low before spending any balanced probes.
        let resumed = wide && log.len() == Self::RECHECK && initial < log[0].value && {
            let probe = log[3..3 + BLOCK].iter().map(|p| p.value).min()?;
            let (early, recent) = window.split_at(Self::WINDOW - (3 + BLOCK + 2));
            if gain > peak && !strong_fit {
                // A productive corner can hide a rough surface. Require two
                // setbacks larger than the entire first window's range
                // bound, so one outlier cannot interrupt a good sweep.
                let limit = peak.saturating_mul(4);
                let low = early.iter().map(|p| p.value).min()?;
                early.iter().all(|p| p.value - low <= limit)
                    && recent.iter().any(|p| p.value < low)
                    && recent
                        .iter()
                        .filter(|p| p.value.saturating_sub(initial) > limit)
                        .nth(1)
                        .is_some()
            } else {
                probe < initial.min(joint)
                    && initial - probe == peak
                    && early.iter().all(|p| p.value >= probe)
                    && early.iter().any(|p| p.value > log[0].value)
                    && recent.iter().any(|p| p.value < probe)
            }
        };
        // A weak joint fit followed by a useful but incomplete sweep
        // can stall before the 256-call review. Look for a slowdown
        // across the third window, while the full range still exceeds 4P.
        let slowing = log.len() == Self::THIRD_WINDOW;
        if slowing {
            if dimension > Self::DELAYED || gain == 0 || gain > peak {
                return None;
            }
            let best = log[..Self::RECHECK].iter().map(|p| p.value).min()?;
            let early = initial - best;
            // Keep a sweep that already gained the whole corner spread.
            if early <= peak.saturating_mul(2)
                || early >= spread
                || Self::records(best, &log[Self::RECHECK..]) * 25 >= Self::WINDOW
            {
                return None;
            }
        }
        let mut extend_fit = false;
        // A narrow first window can hide a rough surface. Recheck a
        // productive joint move after a full probe setback. Distinguish
        // one isolated win from several measurements confirming one low.
        let (reversal, confirmed) = if log.len() == Self::RECHECK
            && dimension <= Self::DELAYED
            && gain > peak.saturating_mul(2)
            && !strong_fit
        {
            let early = &window[..Self::WINDOW - (3 + BLOCK + 2)];
            let low = early.iter().map(|p| p.value).min()?;
            let high = early.iter().map(|p| p.value).max()?;
            let recent = &log[Self::WINDOW..];
            if high - low <= peak.saturating_mul(4)
                && recent
                    .iter()
                    .any(|p| p.value.saturating_sub(initial) > peak)
            {
                let best = log[..Self::WINDOW].iter().map(|p| p.value).min()?;
                let isolated = recent.iter().filter(|p| p.value < best).nth(1).is_none();
                // Ending the first window at its low can make
                // several later samples look productive even when only
                // one sets a record. Keep half the winning displacement.
                let confirmed =
                    !isolated && early.last()?.value == best && Self::records(best, recent) == 1;
                (isolated || confirmed, confirmed)
            } else {
                (false, false)
            }
        } else {
            (false, false)
        };
        let mut follow_winner = if sparse || reversal {
            true
        } else if resumed {
            false
        } else if matches!(log.len(), Self::RECHECK | Self::EARLY_CHECK) {
            // An inconclusive first window may hide a rough surface. Require
            // setbacks in both windows despite a useful first joint step.
            // Give a joint gain above the best probe response a full extra
            // window to pay off, and a weaker fit half a window.
            let setback = |rows: &[Observation]| {
                rows.iter()
                    .any(|p| p.value.saturating_sub(initial) > peak / 2)
            };
            if !wide
                || strong_fit
                || initial != log[0].value
                || gain <= peak / 2
                || !setback(&log[3 + BLOCK + 2..Self::WINDOW])
                || !setback(&log[Self::WINDOW..])
                || (log.len() == Self::RECHECK) != (gain > peak)
            {
                return None;
            }
            true
        } else if strong_fit {
            if log.len() != Self::WINDOW {
                return None;
            }
            let (early, recent) = log.split_at(Self::WINDOW / 2);
            let winner = early.iter().map(|p| p.value).min()?;
            // A strong fit followed by a complete reversal restarts at
            // the midpoint. Otherwise trust a better measured center
            // when the joint gain dominates the initial corner spread.
            if wide
                && recent.iter().all(|p| p.value >= winner)
                && recent.iter().any(|p| p.value >= initial)
            {
                false
            } else if wide
                && gain <= spread / 2
                && window
                    .iter()
                    .any(|p| p.value.saturating_sub(initial) > peak)
                && window
                    .iter()
                    .any(|p| initial.saturating_sub(p.value) > spread / 2)
            {
                // Only later trials gained half the corner spread,
                // with a setback beyond the original probes. Keep
                // smooth downhill runs on the existing path. Wait a block
                // before moving halfway toward the measured winner.
                extend_fit = true;
                false
            } else if gain > spread / 2 && window.iter().any(|p| p.value < joint) {
                true
            } else {
                return None;
            }
        } else {
            false
        };
        let low = window.iter().map(|p| p.value).min()?;
        let high = window.iter().map(|p| p.value).max()?;
        let range = high - low;
        let isolated = !sparse && range <= peak.saturating_mul(4);
        // A corner can appear locally optimal when every axis and joint
        // trial is uphill. If later trials both gain and lose more than
        // the largest axis response, test joint directions away from it.
        let trapped_corner = isolated
            && wide
            && log.len() == Self::WINDOW
            && initial < log[0].value
            && initial.saturating_sub(low) > peak
            && high.saturating_sub(initial) > peak
            && log[3..3 + BLOCK + 2].iter().all(|p| p.value > initial);
        if isolated && !trapped_corner {
            // One unusually good axis can mask a rough window. Only
            // discount it if it still beats both joint trials and every
            // later measurement, despite setbacks above the midpoint.
            if log.len() != Self::WINDOW || initial != log[0].value || high <= initial {
                return None;
            }
            let probes = &log[3..3 + BLOCK];
            let (axis, winner) = probes.iter().enumerate().min_by_key(|(_, p)| p.value)?;
            if winner.value >= joint.min(low) || initial.saturating_sub(winner.value) != peak {
                return None;
            }
            // The usual fourfold range test must hold against all
            // remaining responses. Reject ties and sparse signals.
            let second = probes
                .iter()
                .enumerate()
                .filter(|&(i, _)| i != axis)
                .map(|(_, p)| p.value.abs_diff(initial))
                .max()?;
            if second == 0 || peak <= second.saturating_mul(2) || range <= second.saturating_mul(4)
            {
                return None;
            }
            follow_winner = true;
        }
        let mut stalled = false;
        let start = if extend_fit {
            Self::EXTENDED
        } else if trapped_corner || follow_winner || resumed || slowing {
            log.len()
        } else if log.len() == Self::RECOVERY {
            // The first window may have been too short to reveal the
            // variation. Require sustained progress as well, so isolated
            // outliers in a longer window cannot trigger a switch.
            let best = log[..3 + BLOCK + 2].iter().map(|p| p.value).min()?;
            if Self::records(best, window) * 25 < window.len() {
                // A wide search can run out of records after a weak joint
                // fit. Require a deep improvement and a larger setback
                // from the midpoint, then a full window without a win.
                if !wide
                    || initial != log[0].value
                    || gain > peak / 2
                    || initial.saturating_sub(low) <= peak.saturating_mul(2)
                    || high.saturating_sub(initial) <= peak.saturating_mul(4)
                    || log[..Self::THIRD_WINDOW].iter().all(|p| p.value > low)
                {
                    return None;
                }
                stalled = true;
            }
            Self::RECOVERY
        } else if log[0].value.saturating_sub(high) > range / 3 {
            // Allow a productive coordinate search four intervals. If that
            // cannot cover all axes, shorten the wait unless the initial
            // fit gained more than twice the largest probe response.
            if dimension > Self::DELAYED && initial.saturating_sub(joint) <= peak.saturating_mul(2)
            {
                Self::RECOVERY
            } else {
                Self::DELAYED
            }
        } else {
            Self::WINDOW
        };
        Some(Self {
            start,
            keys: [0; Self::PROBES],
            columns: Vec::new(),
            signs: Vec::new(),
            narrow: Vec::new(),
            choices: Vec::new(),
            cycle_seed: 0,
            batch: 0,
            rows: 0,
            probes: [0; Self::PROBES],
            // After most of a sweep, retain half the displacement from
            // the midpoint. Earlier switches have sampled fewer axes.
            center: if follow_winner && !confirmed {
                Center::Measured(log.iter().enumerate().min_by_key(|(_, p)| p.value)?.0)
            } else if confirmed
                || resumed
                || stalled
                || slowing
                || (log.len() == Self::RECOVERY && dimension <= Self::DELAYED)
            {
                let incumbent = log.iter().min_by_key(|p| p.value)?;
                Self::between(incumbent, &log[0])
            } else {
                Center::Measured(0)
            },
            uniform_word,
            preview: false,
            extend_review: false,
            blend_after: None,
            directions: if trapped_corner || confirmed {
                Self::RECOVERY_DIRECTIONS
            } else if resumed {
                Self::LONG_CYCLE
            } else if sparse {
                Directions::Balanced {
                    radius: 0.05,
                    stride: 0.12,
                    period: Self::PROBES,
                }
            } else if isolated || extend_fit || slowing || reversal {
                Self::REGROUP
            } else if follow_winner {
                let (radius, stride) = if wide { (0.05, 0.14) } else { (0.015, 0.09) };
                Directions::Balanced {
                    radius,
                    stride,
                    period: Self::PROBES,
                }
            } else if stalled {
                Self::WIDE_HALF_CYCLE
            } else if start == Self::RECOVERY || strong_fit {
                Self::RECOVERY_DIRECTIONS
            } else {
                Directions::Random
            },
        })
    }

    // Keep the batch scratch arrays out of the per-probe frame.
    #[inline(never)]
    fn prepare(&mut self, axes: &[usize], model: &Surrogate, rng: &mut u64, radius: f64) {
        let spans = &model.spans;
        let origin = self.center.input(model);
        let recovery = matches!(self.directions, Directions::Balanced { .. });
        // For a recovery start, spread the shuffled axes evenly over the
        // nonconstant columns. Across a cycle, a second Walsh pattern
        // flips signs within a column so the same axes need not move together.
        let phase = match self.directions {
            Directions::Balanced { period, .. } => self.batch % period,
            _ => 0,
        };
        if recovery && phase == 0 {
            self.cycle_seed = word(rng) as u64;
        }
        let mut seed = self.cycle_seed;
        self.columns.resize(spans.len(), 0);

        let mut base = 0u128;
        let mut contributions = [[0u128; 2]; Self::PROBES];
        let first = spans[axes[0]];
        let common_step = step_size((magnitude(first) * radius).round());
        let columns = self.columns.as_mut_slice();
        let width = Self::PROBES - 1;
        if recovery {
            for (rank, &j) in axes.iter().enumerate() {
                let column = {
                    let sign =
                        (phase & (rank / width)).count_ones() as usize ^ word(&mut seed) as usize;
                    2 * (1 + rank % width) + (sign & 1)
                };
                columns[j] = column as u8;
            }
        } else {
            // Cache a prefix of the same random column stream at compile time.
            // The odd stride is invertible modulo 2^64, so the current state
            // identifies its position even after a saved stream is resumed.
            const N: usize = 16 * 1024;
            static RANDOM: [u8; N] = {
                let mut state = super::SEED;
                let mut columns = [0; N];
                let mut i = 0;
                while i < N {
                    columns[i] =
                        (2 + word(&mut state) as usize % (2 * (Projection::PROBES - 1))) as u8;
                    i += 1;
                }
                columns
            };
            const INVERSE: u64 = 0xf1de83e19937733d;
            const {
                assert!(super::STRIDE.wrapping_mul(INVERSE) == 1);
            }
            let start = rng.wrapping_sub(super::SEED).wrapping_mul(INVERSE);
            if start < N as u64 && axes.len() <= N - start as usize {
                for (&j, &column) in axes.iter().zip(&RANDOM[start as usize..]) {
                    columns[j] = column;
                }
                *rng = rng.wrapping_add(super::STRIDE.wrapping_mul(axes.len() as u64));
            } else {
                for &j in axes {
                    columns[j] = (2 + word(rng) as usize % (2 * width)) as u8;
                }
            }
        }

        // The random stream must follow the shuffled axes. Once columns
        // are assigned, build the probe tables in coordinate order.
        // Fixed axes have zero span, so both choices and key terms are zero.
        if self.uniform_word {
            // Saturating at the word limit before clipping to the span
            // gives the same two offsets as full-width arithmetic.
            let inputs = origin.iter().zip(&self.columns);
            self.narrow.resize(spans.len(), [0; 2]);
            let span = first as u64;
            let step = common_step.min(first) as u64;
            // Use the all-high key as a baseline and accumulate only the
            // loss for each signed column when it selects the low endpoint.
            // With at most 2^15 axes a single weighted 48-bit value fits
            // in a word. All losses together are at most 2 * step * d^2.
            // An empty signs table means the row bits fit in the high word.
            if span <= u64::MAX >> Self::PROBES
                && spans.len() <= (1 << (Self::PROBES - 1))
                && 2 * step as u128 * (spans.len() as u128).pow(2) <= u64::MAX as u128
            {
                self.signs.clear();
                let mut drops = [0u64; 2 * Self::PROBES];
                // At the box midpoint, every axis has the same two endpoints.
                // Sum odd weights per column, then apply the common difference.
                if matches!(self.center, Center::Measured(0)) {
                    let mid = span.div_ceil(2);
                    let high = (mid + step).min(span);
                    let low = mid.saturating_sub(step);
                    base = u128::from(high) * (spans.len() as u128).pow(2);
                    for (j, (&column, choices)) in
                        self.columns.iter().zip(&mut self.narrow).enumerate()
                    {
                        let column = column as usize;
                        *choices = [(high << Self::PROBES) | u64::from(Self::SIGNS[column]), low];
                        drops[column] += (2 * j + 1) as u64;
                    }
                    for w in &mut drops {
                        *w *= high - low;
                    }
                } else {
                    for (j, ((&v, &column), choices)) in inputs.zip(&mut self.narrow).enumerate() {
                        let column = column as usize;
                        let x = v as u64;
                        let hi = (x + step).min(span);
                        let lo = x.saturating_sub(step);
                        *choices = [(hi << Self::PROBES) | u64::from(Self::SIGNS[column]), lo];
                        let weight = (2 * j + 1) as u64;
                        base += u128::from(hi * weight);
                        drops[column] += (hi - lo) * weight;
                    }
                }
                for (pair, drop) in contributions.iter_mut().zip(drops.chunks_exact(2)) {
                    pair[0] = u128::from(drop[1]).wrapping_neg();
                    pair[1] = u128::from(drop[0]).wrapping_neg();
                }
            } else {
                self.signs.resize(spans.len(), 0);
                let outputs = self.signs.iter_mut().zip(&mut self.narrow);
                for (j, ((&v, &column), (signs, choices))) in inputs.zip(outputs).enumerate() {
                    let column = column as usize;
                    *signs = Self::SIGNS[column];
                    let x = v as u64;
                    let hi = x.saturating_add(step).min(span);
                    let lo = x.saturating_sub(step);
                    *choices = [hi, hi ^ lo];
                    let pair = &mut contributions[column >> 1];
                    let sign = column & 1;
                    pair[sign] = pair[sign].wrapping_add(Visited::term(j, hi as u128));
                    pair[sign ^ 1] = pair[sign ^ 1].wrapping_add(Visited::term(j, lo as u128));
                }
            }
        } else {
            self.signs.resize(spans.len(), 0);
            let inputs = spans.iter().zip(origin).zip(&self.columns);
            self.choices.resize(spans.len(), [0; 2]);
            let outputs = self.signs.iter_mut().zip(&mut self.choices);
            for (j, (input, output)) in inputs.zip(outputs).enumerate() {
                let ((&span, &x), &column) = input;
                let (signs, choices) = output;
                let column = column as usize;
                *signs = Self::SIGNS[column];
                let step = if span == first {
                    common_step
                } else {
                    step_size((magnitude(span) * radius).round())
                };
                *choices = [x.saturating_add(step).min(span), x.saturating_sub(step)];
                // All axes sharing a column choose together. Fold the random
                // sign into the two possible contributions to the visited key.
                let pair = &mut contributions[column >> 1];
                let sign = column & 1;
                pair[0] = pair[0].wrapping_add(Visited::term(j, choices[sign]));
                pair[1] = pair[1].wrapping_add(Visited::term(j, choices[sign ^ 1]));
            }
        }
        // Form every row key from its all-positive baseline plus the
        // differences selected by odd parity. Splitting columns in half,
        // the low rows use the sum of the two halves. The high rows
        // complement the second half, adding all its differences to the
        // baseline and subtracting them from the remaining coefficients.
        // This needs only wrapping arithmetic, even for full-width keys.
        for (key, pair) in self.keys.iter_mut().zip(contributions) {
            base = base.wrapping_add(pair[0]);
            *key = pair[1].wrapping_sub(pair[0]);
        }
        self.keys[0] = base;
        let mut size = Self::PROBES;
        while size >= 2 {
            for group in self.keys.chunks_exact_mut(size) {
                let (a, b) = group.split_at_mut(size / 2);
                b[0] = b.iter().fold(a[0], |acc, &v| acc.wrapping_add(v));
                for (x, y) in a[1..].iter_mut().zip(&mut b[1..]) {
                    (*x, *y) = (x.wrapping_add(*y), x.wrapping_sub(*y));
                }
            }
            size /= 2;
        }
    }

    fn scales(&self, dimension: usize) -> (f64, f64) {
        Self::scales_at(self.directions, self.batch, dimension)
    }

    fn scales_at(directions: Directions, batch: usize, dimension: usize) -> (f64, f64) {
        let t = (batch * (Self::PROBES + 1)) as f64 / dimension as f64;
        if let Directions::Balanced { radius, stride, .. } = directions {
            // Take longer steps at first, then shrink twice as fast
            // after roughly one measurement per axis.
            let decay = 1. + 4. * t + 4. * (t - 1.).max(0.);
            (radius / decay, stride / decay)
        } else {
            let decay = 1. + 2. * t;
            (0.035 / decay, 0.09 / decay)
        }
    }

    // A second fit can be weak even when the first batch looked promising.
    // Only save its measurement if neither batch improved the incumbent
    // and fewer of the new probes beat the midpoint. Recovery batches use
    // a different origin and sign schedule, so leave them alone.
    fn defer_second(&self, log: &[Observation]) -> bool {
        let first = &log[self.start..self.start + Self::PROBES];
        let second = &log[self.probes[0]..];
        let winner = log[..self.start].iter().map(|p| p.value).min().unwrap();
        let below_midpoint =
            |probes: &[Observation]| probes.iter().filter(|p| p.value < log[0].value).count();
        first.iter().chain(second).all(|p| p.value > winner)
            && below_midpoint(second) < below_midpoint(first)
    }

    // Sample between centers separated by roughly one 64-call window.
    // Both centers follow the early skipped measurements, with exactly
    // 16 probes and one measured center per intervening batch.
    fn blend(&self, log: &[Observation]) -> (Vec<u128>, u128) {
        let current = log.len() - 1;
        let prior = current - 4 * (Self::PROBES + 1);
        Visited::point(
            log[current]
                .input
                .iter()
                .zip(&log[prior].input)
                .map(|(&a, &b)| a.midpoint(b))
                .collect(),
        )
    }

    fn between(a: &Observation, b: &Observation) -> Center {
        Center::Proposed(
            a.input
                .iter()
                .zip(&b.input)
                .map(|(&x, &y)| x.midpoint(y))
                .collect(),
        )
    }

    // Review only complete random batches. The first center is
    // provisional exactly when the local winner beats a useful probe.
    fn review_early(&mut self, log: &[Observation], best: usize) -> Option<Directions> {
        let n = Self::PROBES;
        let width = n + 1;
        let midpoint = log[0].value;
        let low = |rows: &[Observation]| rows.iter().map(|p| p.value).min().unwrap();
        let wins = |rows: &[Observation]| rows.iter().filter(|p| p.value < midpoint).count();
        let rows = &log[self.start..];
        let first = rows.get(..n)?;
        let first_low = low(first);
        let fit = rows.last()?;
        if self.batch == 1 {
            // Both initial joint trials lost to every anchor, and even
            // the fit beating all its probes lost to the midpoint.
            // Restart around the recent local winner.
            if first_low > fit.value
                && fit.value > midpoint
                && best >= self.start - n
                && best < self.start
                && midpoint == low(&log[..3])
                && low(&log[3 + BLOCK..5 + BLOCK]) > log[1].value.max(log[2].value)
            {
                self.center = Center::Measured(best);
                return Some(Self::REGROUP);
            }
            // Despite an uphill batch the fit gained less than half
            // as much as a recent local winner. Return to that point
            // only after the fit confirmed the initial joint gain.
            if first_low > midpoint
                && fit.value < midpoint
                && best >= self.start - n
                && fit.value > midpoint.midpoint(log[best].value)
            {
                // If the last local trial set a record, the uphill
                // probes give little support for leaving it altogether.
                if best + 1 == self.start {
                    self.center = Self::between(fit, &log[best]);
                    return Some(Self::REGROUP);
                }
                let initial = low(&log[..3]);
                let joint = low(&log[3 + BLOCK..5 + BLOCK]);
                let gain = initial.saturating_sub(joint);
                if fit.value < joint
                    && log[3..3 + BLOCK]
                        .iter()
                        .all(|p| p.value.abs_diff(initial) < gain)
                {
                    self.center = Center::Measured(best);
                    return Some(Directions::Balanced {
                        radius: 0.05,
                        stride: 0.125,
                        period: Self::WINDOW,
                    });
                }
            }
            // All probes lost to the midpoint despite a better corner
            // and a subsequent local record. A fit near the top of this
            // weak batch supports keeping half the local displacement.
            if first_low > midpoint
                && log[1].value.min(log[2].value) < midpoint
                && best >= 3 + BLOCK + 2
                && (1..n / 4).contains(&first.iter().filter(|p| p.value < fit.value).count())
            {
                self.center = Self::between(&log[0], &log[best]);
                return Some(Self::REGROUP);
            }
            return None;
        }
        let prior = if best < self.start {
            log[best].value
        } else {
            low(&log[..self.start])
        };
        let recovery = Directions::Balanced {
            radius: 0.045,
            stride: 0.14,
            period: Self::WINDOW,
        };
        if self.batch == 2 {
            // Very few local wins and a completely losing first batch.
            // Retain the new record or move halfway back towards it.
            if rows.len() != 2 * width
                || first_low <= midpoint
                || rows[n].value <= midpoint
                || fit.value >= midpoint
                || wins(&log[3 + BLOCK + 2..self.start]) >= n
            {
                return None;
            }
            let second = &rows[width..2 * width - 1];
            let second_low = low(second);
            let count = wins(second);
            if second_low >= prior || count > n / 4 {
                return None;
            }
            if best + 1 == log.len() {
                return Some(Self::REGROUP);
            }
            if fit.value <= second_low || count < 3 {
                return None;
            }
            self.center = Self::between(fit, &log[best]);
            return Some(recovery);
        }
        // If three entire batches lost to the midpoint while the
        // second and third fits set records, the probes alone give
        // poor guidance. On a later reversal, keep the measured winner.
        if self.batch == 6
            && rows.len() == self.batch * width
            && first_low > midpoint
            && rows[n].value > midpoint
            && low(&rows[width..2 * width - 1]) > midpoint
            && low(&rows[2 * width..3 * width - 1]) > midpoint
            && rows[2 * width - 1].value < prior
            && rows[3 * width - 1].value < rows[2 * width - 1].value
            && fit.value > rows[5 * width - 1].value
        {
            self.center = Center::Measured(best);
            return Some(Self::DELAYED_REGROUP);
        }
        let deferred = usize::from(self.blend_after.is_some());
        if first_low <= prior
            || first_low >= midpoint
            || rows.len() + deferred + usize::from(self.preview) != self.batch * width
        {
            return None;
        }
        // The skipped first center shifts the second batch by one.
        // The preview during the fourth batch uses that saved call.
        let second = &rows[n..2 * n];
        let second_low = low(second);
        if self.batch == 6 {
            // Two sparse batches, weaker second probes, and a fourth fit
            // worse than both its preview and the third fit. Wait for a
            // center that recovers to within the first gain of the incumbent.
            let fourth = rows.len() - 2 * width - 1;
            let preview = fourth - (n - Self::PREVIEW_ROWS) - 1;
            // A lone useful probe led to a second-batch record and
            // a winning preview. Recover if the sixth fit lost ground.
            if deferred == 0
                && wins(first) == 1
                && second_low < prior
                && rows[fourth].value < fit.value
                && rows[preview].value < low(&rows[..preview])
                && rows[preview].value < low(&rows[preview + 1..=fourth])
            {
                self.center = Self::between(fit, &log[best]);
                return Some(Self::DELAYED_REGROUP);
            }
            return (first_low < second_low
                && wins(first) + wins(second) <= n / 2
                && rows[fourth].value > rows[fourth - width - 1].value.max(rows[preview].value)
                && fit.value < first_low
                && fit.value > prior
                && fit.value - prior < midpoint - first_low)
                .then_some(recovery);
        }
        if deferred != 0 {
            return None;
        }
        // The best probe weakened across two equally sparse
        // batches. Trust the fits if the third beat all its probes
        // and the preview and fourth fit continued the improvement.
        if self.batch == Self::PREVIEW_BATCH + 1
            && second_low > first_low
            && wins(first) <= 2
            && wins(second) == wins(first)
            && rows[2 * n].value < prior
            && rows[3 * n + 1].value < rows[2 * n].value
            && rows[3 * n + 1].value < low(&rows[2 * n + 1..3 * n + 1])
            && log[Self::RECHECK - 1].value < rows[3 * n + 1].value
            && fit.value < log[Self::RECHECK - 1].value
            && best + 1 == log.len()
        {
            return Some(Self::DELAYED_REGROUP);
        }
        if second_low >= first_low {
            return None;
        }
        let second_fit = rows[2 * n].value;
        let third = &rows[2 * n + 1..3 * n + 1];
        let third_low = low(third);
        let third_fit = rows[3 * n + 1].value;
        let support = wins(first);
        // After two equally sparse batches the best probe improved
        // but still trailed the local winner. Regroup immediately on
        // reversal, or keep a strong fit once it sets a new record.
        if prior < second_low && support <= 2 && wins(second) == support {
            if self.batch == Self::PREVIEW_BATCH
                && third_low > second_low
                && second_fit < midpoint
                && third_fit > midpoint
            {
                return Some(Self::WIDE_HALF_CYCLE);
            }
            if self.batch == Self::REVIEW_BATCH
                && second_fit < second_low
                && third_fit > second_fit
                && best + 1 == log.len()
            {
                return Some(Self::DELAYED_REGROUP);
            }
        }
        if self.batch == Self::PREVIEW_BATCH {
            // Support grew after a sparse start. The second probes
            // caught the local winner one batch before the fits did.
            // Use a longer cycle if support is still sparse and the
            // probes lead. Refresh sooner if the probes fall back.
            if support < n / 4
                && second_low < prior
                && second_fit > prior
                && third_fit < prior
                && wins(second) > support
                && wins(third) > wins(second)
            {
                if wins(third) <= n / 4 && third_low < second_low && third_low < third_fit {
                    return Some(Self::LONG_CYCLE);
                }
                if second_low < third_fit && third_fit < third_low {
                    return Some(Self::RECOVERY_DIRECTIONS);
                }
            }
            return None;
        }
        // Look for improving fits against worsening probe winners
        // through the preview. Restart if the last record fit stalled.
        if self.batch == Self::PROBES
            && best + 1 + width == log.len()
            && support >= n / 2
            && second_low > prior
            && third_low > second_low
            && third_fit < second_fit
            && rows[4 * width - 1].value < third_fit
            && low(&rows[3 * width - 1..4 * width - 1]) > third_low
        {
            return Some(Self::WIDE_HALF_CYCLE);
        }
        if third_low >= second_low || second_fit >= first_low {
            return None;
        }
        // Progressively better probe winners. For an early switch
        // require the preview and full fit to confirm a third-fit record.
        let switch = if self.batch == 4 {
            prior < third_low
                && prior < second_fit
                && second_fit < second_low
                && third_fit < prior
                && support < n / 2
                && support.max(wins(third)) < wins(second)
                && log[Self::RECHECK - 1].value < third_fit
                && best + 1 == log.len()
        } else {
            // Revisit sparse starts after three stalled batches, or
            // keep a winning fit when even a lone probe led to records.
            third_low < prior
                && support < n / 4
                && wins(second) < n / 2
                && if self.batch == Self::REVIEW_BATCH {
                    second_fit > prior && third_fit > first_low && best + 1 + 3 * width <= log.len()
                } else {
                    support == 1
                        && second_low < prior
                        && third_fit < third_low
                        && best + 1 == log.len()
                }
        };
        switch.then_some(Self::DELAYED_REGROUP)
    }

    // Review a poor fit with very few useful probes. The second
    // center must be measured, but the first can be provisional.
    fn regroup_pair(&mut self, log: &[Observation], best: usize) -> Option<Directions> {
        let n = Self::PROBES;
        let midpoint = log[0].value;
        let last = log.len() - 1;
        let first = &log[self.start..self.start + n];
        let second = &log[last - n..last];
        let fit = &log[last];
        let second_low = second.iter().map(|p| p.value).min()?;
        // Despite more than twice the support, the second probes all
        // lost to the first probe winner. If their fit recovered only
        // partway, return to the much stronger local winner.
        if self.preview && best < self.start && fit.value < second_low {
            let first_low = first.iter().map(|p| p.value).min()?;
            let support = first.iter().filter(|p| p.value < midpoint).count();
            let next = second.iter().filter(|p| p.value < midpoint).count();
            if support >= 2
                && next > 2 * support
                && next < n / 2
                && first_low > midpoint.midpoint(log[best].value)
                && fit.value > first_low
            {
                self.center = Center::Measured(best);
                return Some(Self::DELAYED_REGROUP);
            }
        }
        if fit.value <= second_low {
            return None;
        }
        let wins = first
            .iter()
            .chain(second)
            .filter(|p| p.value < midpoint)
            .count();
        // If every trial lost to the midpoint, discard the drift and
        // restart near the measured winner with a longer sign cycle.
        if wins == 0 && log[self.start..].iter().all(|p| p.value > midpoint) {
            self.center = Center::Measured(best);
            return Some(Self::LONG_CYCLE);
        }
        // Require a second probe to corroborate a lone record, and
        // leave denser batches to the ordinary fit review.
        if wins != 2 || best < last - n || fit.value >= midpoint {
            return None;
        }
        // Keep the first measured center. After two measured fits,
        // move halfway back toward the incumbent.
        if !self.preview {
            self.center = Self::between(fit, &log[best]);
        }
        Some(Directions::Balanced {
            radius: 0.035,
            stride: 0.125,
            period: 2 * Self::PROBES,
        })
    }

    // A recent local winner may still be useful when probes are poor
    // but their fitted centers keep improving. Wait for three measured
    // centers. A provisional first fit needs the full fourth batch.
    #[inline(never)]
    fn regroup_rising_fits(&mut self, log: &[Observation], best: usize) -> Option<Directions> {
        let n = Self::PROBES;
        if self.blend_after.is_some() || log.len() != self.start + self.batch * (n + 1) {
            return None;
        }
        let midpoint = log[0].value;
        let first = &log[self.start..self.start + n];
        let wins = |rows: &[Observation]| rows.iter().filter(|p| p.value < midpoint).count();
        let count = wins(first);
        let provisional = self.batch == Self::PREVIEW_BATCH + 1;
        if count > 1 || provisional != (count != 0) {
            return None;
        }
        let second = self.start + 2 * n + usize::from(!provisional);
        let third = second + n + 1;
        let u = log[second].value;
        let v = log[third].value;
        let probes = &log[second - n..second];
        if u >= midpoint
            || v >= u
            || wins(probes) != count
            || (provisional && log.last()?.value >= v)
            || log[third - n..third].iter().any(|p| p.value <= v)
        {
            return None;
        }
        let (earlier, recent) = log[..self.start].split_at(self.start - BLOCK);
        let prior = recent.iter().map(|p| p.value).min()?;
        // A tie leaves the earlier incumbent in place. Both batches
        // must lose to the local winner and the second fitted center.
        if earlier.iter().any(|p| p.value <= prior)
            || first.iter().chain(probes).any(|p| p.value <= prior.max(u))
        {
            return None;
        }
        self.center = Center::Measured(best);
        Some(Self::LONG_CYCLE)
    }

    // When the fourth batch preview holds the record, the full fit
    // can still improve on a probe that both preceding centers lost to.
    // Keep the preview if the third batch's probes all went backwards.
    fn regroup_winning_preview(&mut self, log: &[Observation], best: usize) -> Option<Directions> {
        let n = Self::PROBES;
        // Flat partial contrasts can skip the preview. Check that the
        // next probe really followed the extra measurement at call 128.
        if self.blend_after.is_some()
            || best + 1 != Self::RECHECK
            || self.probes[Self::PREVIEW_ROWS] != Self::RECHECK
        {
            return None;
        }
        let low = |rows: &[Observation]| rows.iter().map(|p| p.value).min().unwrap();
        let prior = low(&log[..self.start]);
        let first = low(&log[self.start..self.start + n]);
        if first >= log[0].value || first <= prior {
            return None;
        }
        // The first center was provisional. The second and third
        // centers were measured after their respective full batches.
        let second = self.start + 2 * n;
        let third = second + n + 1;
        let b = low(&log[second - n..second]);
        let u = log[second].value;
        let v = log[third].value;
        let last = log.last()?.value;
        // The second fit beat the local winner, then both the fit
        // and the best probe fell back. When the fourth fit recovers
        // but trails its preview, retain half the move from the preview.
        if last < u && u < prior && prior < v && v < b && b < low(&log[third - n..third]) {
            self.center = Self::between(&log[best], log.last()?);
            return Some(Self::DELAYED_REGROUP);
        }
        if last < b && b < v && v < u && u < prior && u < low(&log[third - n..third]) {
            self.center = Center::Measured(best);
            return Some(Directions::Balanced {
                radius: 0.04,
                stride: 0.12,
                period: Self::PROBES,
            });
        }
        None
    }

    // Revisit a sparse start after four batches, once any preview
    // has been spent. The third fit lost to its own probes.
    fn regroup_sparse(&mut self, log: &[Observation], best: usize) -> Option<Directions> {
        let n = Self::PROBES;
        let low = |rows: &[Observation]| rows.iter().map(|p| p.value).min().unwrap();
        let first = &log[self.start..self.start + n];
        let midpoint = log[0].value;
        let wins = first.iter().filter(|p| p.value < midpoint).count();
        if wins == 0 || wins >= n / 4 {
            return None;
        }
        let a = low(first);
        let provisional = a > low(&log[..self.start]);
        let second = self.start + 2 * n + usize::from(!provisional);
        let third = second + n + usize::from(self.blend_after.is_none());
        let b = low(&log[second - n..second]);
        let c = low(&log[third - n..third]);
        let fit = log[third].value;
        if fit <= c {
            return None;
        }
        if b <= a {
            // After two deferred centers the probe winners can keep
            // improving while the measured fits slip backwards. Split
            // the distance to the still-unbeaten local winner.
            if self.blend_after.is_some()
                && provisional
                && best < self.start
                && b < a
                && fit < b
                && log.last()?.value > fit
            {
                self.center = Self::between(log.last()?, &log[best]);
                return Some(Self::REGROUP);
            }
            return None;
        }
        if self.blend_after.is_some() {
            // Both centers were deferred and the entire second batch
            // lost to the midpoint. Keep the scheduled blend.
            if provisional && b > midpoint {
                if best < self.start {
                    return Some(Self::RECOVERY_DIRECTIONS);
                }
                // The third fit beat the first probes despite losing to
                // its own. Keep a fourth fit that confirms a new record.
                if fit < a && best + 1 == log.len() {
                    return Some(Self::HALF_CYCLE);
                }
            }
            return None;
        }
        let u = log[second].value;
        if u <= b || u <= log[third].value {
            return None;
        }
        if provisional {
            // With three worsening winners and no new record, move
            // halfway back to the incumbent.
            if c <= b || best >= self.start {
                return None;
            }
            self.center = Self::between(&log[log.len() - 1], &log[best]);
        } else if u <= log[self.start + n].value || best + 1 != log.len() {
            // After a measured reversal, keep a winning fourth fit.
            return None;
        }
        Some(Self::REGROUP)
    }

    // A lone probe beat both the midpoint and the local winner.
    // If the next batch lost that advantage, wait for two consecutive
    // record fits before changing the signs around the latest center.
    fn confirm_sparse(&self, log: &[Observation], best: usize) -> Option<Directions> {
        let width = Self::PROBES + 1;
        if best + 1 != log.len() || log.len() != self.start + self.batch * width {
            return None;
        }
        let previous = best - width;
        if log[..previous]
            .iter()
            .any(|p| p.value <= log[previous].value)
        {
            return None;
        }
        let first = &log[self.start..self.start + Self::PROBES];
        let mut wins = first.iter().filter(|p| p.value < log[0].value);
        let winner = wins.next()?.value;
        let second = self.start + width;
        (wins.next().is_none()
            && log[..self.start].iter().all(|p| p.value > winner)
            && log[second..second + Self::PROBES]
                .iter()
                .all(|p| p.value > winner))
        .then_some(Self::DELAYED_REGROUP)
    }

    // Review a provisional first center only when the second and third
    // centers were measured. Later reviews also check recent fits.
    fn regroup_preview(&self, log: &[Observation], best: usize, half: usize) -> Option<Directions> {
        let eighth = self.batch == Self::PROBES / 2;
        if !eighth
            && self.batch != 2 * Self::PREVIEW_BATCH
            && self.batch != half
            && self.batch != half + 4
        {
            return None;
        }
        let best_cost = |rows: &[Observation]| rows.iter().map(|p| p.value).min().unwrap();
        let prior = best_cost(&log[..self.start]);
        let midpoint = log[0].value;
        let mut rows = &log[self.start..];
        let first = &rows[..Self::PROBES];
        let a = best_cost(first);
        if a >= midpoint || a <= prior {
            return None;
        }
        rows = &rows[Self::PROBES..];
        let second = &rows[..Self::PROBES];
        let u = rows[Self::PROBES].value;
        rows = &rows[Self::PROBES + 1..];
        let third = &rows[..Self::PROBES];
        let v = rows[Self::PROBES].value;
        let b = best_cost(second);
        let c = best_cost(third);

        // A center that beat every batch winner was followed by one
        // that lost to all of them. Check that the local winner still
        // stands after twice as many batches before changing direction.
        if self.batch == 2 * Self::PREVIEW_BATCH {
            return (best < self.start && u < a.min(b).min(c) && v > a.max(b).max(c))
                .then_some(Self::REGROUP);
        }

        let below = |batch: &[Observation]| batch.iter().filter(|p| p.value < midpoint).count();
        let wins = below(first);
        if eighth {
            // The second fit beat its probes but fell short of the
            // incumbent. The third set a record despite fewer useful
            // probes and a weaker probe winner. Wait for a new record
            // on a full fit before keeping it and changing directions.
            return (log.len() == self.start + self.batch * (Self::PROBES + 1)
                && best + 1 == log.len()
                && wins < Self::PROBES / 4
                && below(third) < below(second)
                && b < a.min(c)
                && u < b
                && u > prior
                && v < prior)
                .then_some(Self::HALF_CYCLE);
        }
        if u >= midpoint || v >= midpoint || wins >= Self::PROBES / 2 {
            return None;
        }
        let initial = best_cost(&log[..3]);
        let peak = log[3..3 + BLOCK]
            .iter()
            .map(|p| p.value.abs_diff(initial))
            .max()
            .unwrap();
        let joint = log[3 + BLOCK].value.min(log[4 + BLOCK].value);
        let strong = initial.saturating_sub(joint) > peak;
        if self.batch > half {
            // Give a sparse start four more full batches to establish a
            // record. Keep that measured center when changing the signs.
            if !strong || best + 1 != log.len() || below(third) < below(second) {
                return None;
            }
            // A single useful first probe led to a winning third fit.
            if wins == 1 && v < prior.min(u).min(b).min(c) {
                return Some(Directions::Balanced {
                    radius: 0.03,
                    stride: 0.12,
                    period: Self::PROBES,
                });
            }
            // The second fit gave back over half the best probe's gain.
            // Its successor lost to the first probe winner even as the
            // third batch retained at least as many useful directions.
            return (c > b && u > midpoint.midpoint(b) && v > a).then_some(Directions::Balanced {
                radius: 0.04,
                stride: 0.125,
                period: Self::WINDOW,
            });
        }
        // Despite improving centers, few probes initially beat the
        // midpoint. Wait until half a probe per axis to reassess them.
        if v >= u || wins >= Self::PROBES / 4 {
            return None;
        }
        if !strong {
            // With a weak joint fit, wait for a sustained reversal. The
            // last four centers come after the provisional batch, so each
            // is measured and exactly one complete batch apart.
            return log
                .iter()
                .rev()
                .step_by(Self::PROBES + 1)
                .take(Self::PREVIEW_BATCH + 1)
                .is_sorted_by(|newer, older| newer.value > older.value)
                .then_some(Self::REGROUP);
        }
        // Watch for a weaker second batch with few good probes and
        // no winning center, or a third-batch reversal after a majority
        // of the second batch improved on the midpoint.
        ((b > a && below(third) < Self::PROBES / 2 && v > prior)
            || (c > b && below(second) > Self::PROBES / 2))
            .then_some(Self::REGROUP)
    }

    const DELAYED_REGROUP: Directions = Directions::Balanced {
        radius: 0.04,
        stride: 0.12,
        period: Self::WINDOW,
    };

    // A productive local search can go quiet well before the planned
    // switch. Require a fading third window and an entire fourth window
    // without a record. Keep half the displacement from the midpoint.
    fn review_wait(&mut self, log: &[Observation], best: usize) {
        if !(Self::RECHECK..Self::THIRD_WINDOW).contains(&best) {
            return;
        }
        let low = |rows: &[Observation]| rows.iter().map(|p| p.value).min().unwrap();
        let initial = low(&log[..3]);
        let peak = log[3..3 + BLOCK]
            .iter()
            .map(|p| p.value.abs_diff(initial))
            .max()
            .unwrap();
        let prior = low(&log[..Self::RECHECK]);
        if prior - log[best].value < peak
            && Self::records(prior, &log[Self::RECHECK..Self::THIRD_WINDOW]) >= 2
            && Self::records(low(&log[..Self::WINDOW]), &log[Self::WINDOW..Self::RECHECK])
                >= Self::WINDOW / Self::PROBES
        {
            self.start = Self::RECOVERY;
            self.center = Self::between(&log[0], &log[best]);
            self.directions = Self::DELAYED_REGROUP;
        }
    }

    // Review a delayed start once, before the first joint probe. Record
    // both the size and frequency of improvements in each 64-call window.
    // Missing a record is distinct from setting several small ones.
    fn start_delayed(&mut self, model: &Surrogate, best: usize, dimension: usize) {
        let log = &model.observations;
        debug_assert!(matches!(log.len(), Self::RECOVERY | Self::DELAYED));
        let mut low = log[0].value;
        let mut wins = [0; Self::DELAYED / Self::WINDOW];
        let mut gains = [0; Self::DELAYED / Self::WINDOW];
        for (i, rows) in log.chunks_exact(Self::WINDOW).enumerate() {
            let before = low;
            for p in rows {
                if p.value < low {
                    low = p.value;
                    wins[i] += 1;
                }
            }
            gains[i] = before - low;
        }
        let initial = log[..3].iter().map(|p| p.value).min().unwrap();
        let peak = log[3..3 + BLOCK]
            .iter()
            .map(|p| p.value.abs_diff(initial))
            .max()
            .unwrap();
        let strong = peak.saturating_mul(2);
        let few = Self::WINDOW / Self::PROBES;
        const LOCAL: Directions = Directions::Balanced {
            radius: 0.035,
            stride: 0.12,
            period: Projection::WINDOW / 2,
        };
        let balanced = |stride| Directions::Balanced {
            radius: 0.045,
            stride,
            period: Self::WINDOW / 2,
        };
        if self.start == Self::RECOVERY {
            if wins[1] >= few && wins[2] >= wins[1] && gains[2] < gains[1] && wins[3] == 0 {
                // Smaller gains despite sustained records, then a complete
                // stop. Keep half the winning displacement for a long cycle.
                self.center = Self::between(&log[0], &log[best]);
                self.directions = Self::LONG_CYCLE;
            } else if log[0].value - low < strong.saturating_mul(2)
                && wins[..4].iter().all(|&n| n >= few)
            {
                // A steady stream of small records favors keeping the
                // same axis grouping longer.
                self.directions = balanced(0.14);
            } else if initial.saturating_sub(log[3 + BLOCK].value.min(log[4 + BLOCK].value)) > peak
                && gains[1] > 0
                && gains[1] < peak / 2
                && wins[2] >= few
                && gains[3] > strong
            {
                // A rounded one-unit move can disappear as soon as the
                // radius shrinks. Keep the wider schedule if the second
                // batch would put every probe back at its center.
                let radius = Self::scales_at(LOCAL, 1, dimension).0;
                if model.spans.iter().any(|&m| magnitude(m) * radius >= 0.5) {
                    self.directions = LOCAL;
                }
            }
            return;
        }
        // One isolated gain, then frequent records through the final
        // three windows. Return to the midpoint and keep the same grouping
        // for longer if progress had already recovered in window three.
        if wins[1] == 1 && wins[3..].iter().all(|&n| n >= few) {
            self.directions = if wins[2] >= few {
                Directions::Balanced {
                    radius: 0.05,
                    stride: 0.15,
                    period: Self::WINDOW,
                }
            } else {
                Self::RECOVERY_DIRECTIONS
            };
            return;
        }
        // After frequent early records the last two productive windows
        // can differ sharply in gain despite a declining record count.
        // Keep half the displacement. When the larger gain came first,
        // refresh the signs sooner to break the subsequent stall.
        if wins[1] >= few
            && wins[3] >= few
            && wins[4] >= 2
            && wins[4] < wins[3]
            && wins[5] == 0
            && gains[3].min(gains[4]) < peak / 2
            && gains[3].max(gains[4]) > peak
        {
            self.center = Self::between(&log[0], &log[best]);
            self.directions = if gains[4] > peak {
                Self::DELAYED_REGROUP
            } else {
                Self::RECOVERY_DIRECTIONS
            };
            return;
        }
        let middle = gains[2] + gains[3];
        let recent = gains[4] + gains[5];
        let renewed = wins[1] < few && gains[4] / 2 >= peak;
        let fading = gains[3] < gains[2] && wins[4] >= 2 && wins[5] < wins[4];
        let slowed = middle > strong && recent < middle;
        let sustained = slowed && wins[2] >= few;
        let stalled = slowed && wins[3] >= few && wins[5] == 0;
        let isolated = wins[4] == 1 && wins[5] == 1;
        // After a flat window, look for two bursts of records with
        // a quieter window between them. One late win is insufficient.
        let rebound = wins[2] == 0 && wins[3] >= few && wins[4] < few && wins[5] >= few;
        // Two adjacent windows can expose a stall hidden by the total gain.
        // After two strong windows, a complete stop takes priority.
        let stopped = gains[3] > peak && gains[4] > peak && wins[5] == 0;
        // More records after a long stall or more records for less
        // gain after a strong window support a halfway restart. Use
        // the longer step if progress resumed before the final pair.
        let restarting = wins[1] == 0 && wins[2] == 0 && middle < peak && wins[5] >= few;
        let shrinking = gains[3] > strong && gains[5] < gains[4];
        if wins[5] > wins[4] && (restarting || shrinking) {
            self.center = Self::between(&log[0], &log[best]);
            self.directions = balanced(if restarting && wins[3] > 0 {
                0.14
            } else {
                0.125
            });
            return;
        }
        // A recovery after a full stall followed by dwindling records
        // calls for a local search at the measured incumbent.
        if renewed && wins[2] == 0 && wins[3] >= few && wins[5] < few {
            self.center = Center::Measured(best);
            self.directions = Directions::Balanced {
                radius: 0.035,
                stride: 0.125,
                period: Self::PROBES,
            };
            return;
        }
        self.directions = if stopped {
            LOCAL
        } else if sustained {
            // Sustained mid-sweep progress followed by smaller gains.
            Directions::Balanced {
                radius: 0.045,
                stride: 0.14,
                period: Self::WINDOW,
            }
        } else if fading || renewed {
            // A shrinking gain followed by fewer wins calls for a smaller
            // stride. If substantial progress resumed after a slow start,
            // retain more displacement and use a longer cycle of signs.
            Directions::Balanced {
                radius: 0.05,
                stride: 0.125,
                period: if fading {
                    Self::WINDOW / 2
                } else {
                    Self::WINDOW
                },
            }
        } else if gains[1] > strong.saturating_mul(2)
            && middle < strong
            && recent < strong
            && wins[4] >= few
            && wins[5] >= few
        {
            // Two pairs of windows gained less together than the second
            // window alone. Frequent small records favor retaining more of
            // the winner but refreshing the signs after half a cycle.
            Self::WIDE_HALF_CYCLE
        } else if slowed && gains[3] < gains[2] && isolated {
            // Only isolated records in both final windows. Retain most
            // of the incumbent displacement and regroup immediately.
            Self::DELAYED_REGROUP
        } else if stalled || rebound {
            // Keep more of a late improvement with a smaller radius.
            LOCAL
        } else if wins[1] >= few
            && wins[3] >= few
            && gains[3] > peak
            && middle <= strong
            && recent <= strong
        {
            // Most of a modest middle gain came in the fourth window,
            // with no strong recovery since. Keep three quarters of the
            // displacement. If the fifth window already gained more than
            // one probe response, progress has since slowed. Take the
            // shorter step in that case and the longest on a rising gain.
            Directions::Balanced {
                radius: 0.04,
                stride: if gains[4] > peak {
                    0.125
                } else if gains[5] > gains[4] {
                    0.15
                } else {
                    0.14
                },
                period: Self::WINDOW,
            }
        } else if slowed
            && wins[3] >= few
            && gains[3] > strong
            && recent > peak / 2
            && gains[5] < peak
        {
            // A strong fourth window slowed to less than one probe response
            // in the final window. Take a longer step after an isolated win.
            if wins[5] == 1 {
                Directions::Balanced {
                    radius: 0.04,
                    stride: 0.14,
                    period: Self::WINDOW,
                }
            } else {
                LOCAL
            }
        } else if wins[2] >= 2 && wins[5] >= 2 && middle < strong && recent < peak {
            // Repeated records with little overall progress.
            LOCAL
        } else {
            // Keep the midpoint start. After a flat third window and
            // several small late records, refresh the signs sooner.
            // Frequent records throughout instead support a wider probe
            // and the full cycle. Neither case moves the center.
            if wins[2] == 0 && middle <= peak / 2 && recent < strong && wins[4] + wins[5] >= few {
                self.directions = Self::WIDE_HALF_CYCLE;
            } else if wins[1..].iter().all(|&n| n >= few) {
                self.directions = Directions::Balanced {
                    radius: 0.05,
                    stride: 0.125,
                    period: Self::WINDOW,
                };
            }
            return;
        };
        self.center = Self::between(&log[0], &log[best]);
        // Even after sustained progress, favor the winner when the
        // last two gains are isolated and the second one is larger.
        let retain_more = if stopped {
            true
        } else if sustained {
            isolated && gains[5] > gains[4]
        } else {
            // When already frequent records keep accelerating after a
            // recovery, use the wider halfway start for the joint search.
            let accelerating = renewed && wins[4] >= 2 * few && wins[5] > wins[4];
            !fading && !accelerating
        };
        if retain_more {
            if let Center::Proposed(x) = &mut self.center {
                for (v, &b) in x.iter_mut().zip(&log[best].input) {
                    *v = v.midpoint(b);
                }
            }
        }
    }

    // Review delayed searches at complete batch boundaries.
    fn regroup_delayed(
        &mut self,
        log: &[Observation],
        best: usize,
        axes: usize,
    ) -> Option<Directions> {
        const WINDOW: usize = 4;
        const ROWS: usize = Projection::PROBES + 1;
        // A late local record survived two full batches. If both fits
        // improved but retained less than an eighth of the local gain,
        // recover halfway toward the winner and rebalance the axes.
        if self.batch == 2
            && (self.start - Self::PROBES..self.start).contains(&best)
            && matches!(self.directions, Directions::Random)
        {
            let midpoint = log[0].value;
            let first = log[self.start + Self::PROBES].value;
            let second = log[self.start + 2 * ROWS - 1].value;
            if first < midpoint
                && second < first
                && midpoint - second < (midpoint - log[best].value) / 8
                && log[self.start..self.start + Self::PROBES]
                    .iter()
                    .filter(|p| p.value < midpoint)
                    .count()
                    <= Self::PROBES / 2
            {
                self.center = Self::between(&log[0], &log[best]);
                return Some(Self::RECOVERY_DIRECTIONS);
            }
        }
        // With three improving fits, keep the latest center if it
        // finally beat the first probe winner, while the best probe
        // itself retreated. All three fits still lost to their probes.
        if self.batch == Self::PREVIEW_BATCH
            && best < self.start
            && matches!(self.directions, Directions::Random)
        {
            let fit = |i: usize| log[self.start + i * ROWS + Self::PROBES].value;
            let probe = |i: usize| {
                let start = self.start + i * ROWS;
                log[start..start + Self::PROBES]
                    .iter()
                    .map(|p| p.value)
                    .min()
                    .unwrap()
            };
            if fit(1) < fit(0) && fit(2) < fit(1) {
                let first = probe(0);
                let third = probe(2);
                if probe(1) < third && third < fit(2) && fit(2) < first && first < fit(1) {
                    return Some(Self::RECOVERY_DIRECTIONS);
                }
            }
            return None;
        }
        // Four complete batches after a delayed start, the incumbent
        // can still be far ahead. Require the first three probe winners
        // to improve in sequence before acting on a reversal.
        if self.batch == WINDOW && best < self.start {
            let n = Self::PROBES;
            let fourth = log.len() - 1;
            let third = fourth - ROWS;
            let second = third - ROWS;
            let first = second - ROWS;
            let probes = |end| &log[end - n..end];
            let low = |end| probes(end).iter().map(|p| p.value).min().unwrap();
            let latest = low(fourth);
            let peak = low(third);
            let prior = low(second);
            if peak >= prior || prior >= low(first) {
                return None;
            }
            let wins = |end| {
                probes(end)
                    .iter()
                    .filter(|p| p.value < log[0].value)
                    .count()
            };
            let count = wins(first);
            let fit = log[fourth].value;
            let cycle = if matches!(self.directions, Directions::Random) && count >= n / 2 {
                // With broad and growing support, a reversal in either
                // the fits or the best probes breaks the improving trend.
                let next = wins(second);
                if count >= next
                    || next >= wins(third)
                    || (latest <= peak && fit <= log[third].value)
                {
                    return None;
                }
                Self::DELAYED_REGROUP
            } else {
                // With sparse early wins, require a worse probe winner
                // against an improving fit.
                if !(1..n / 4).contains(&count) || latest <= peak || fit >= log[third].value {
                    return None;
                }
                Directions::Balanced {
                    radius: 0.05,
                    stride: 0.14,
                    period: Self::WINDOW,
                }
            };
            if fit >= latest {
                self.center = Center::Measured(best);
            }
            return Some(cycle);
        }
        // A fading sweep already uses balanced signs. If six improving
        // centers still trail the local winner, narrow the radius when
        // the latest fit overtakes its probes as their winner retreats.
        if self.batch == 2 * Self::PREVIEW_BATCH
            && best < self.start
            && matches!(self.directions, Directions::Balanced { period, .. } if period == Self::WINDOW / 2)
        {
            let mut batches = log[self.start..].rchunks_exact(ROWS);
            let latest = batches.next()?;
            let prior = batches.next()?;
            let low = |batch: &[Observation]| {
                batch[..Self::PROBES].iter().map(|p| p.value).min().unwrap()
            };
            let fit = latest[Self::PROBES].value;
            let winner = low(prior);
            if winner < prior[Self::PROBES].value
                && low(latest) > winner.max(fit)
                && log[self.start..]
                    .chunks_exact(ROWS)
                    .map(|b| b[Self::PROBES].value)
                    .is_sorted_by(|x, y| x > y)
            {
                return Some(Self::HALF_CYCLE);
            }
        }
        // A large gain before the switch can hide progress in the
        // probes. Look for three improving probe winners, crossing
        // halfway back to the incumbent on the third. If all three
        // fits lost to their probes but both latest fits won, keep
        // the latest center and start a fresh cycle of directions.
        if self.batch == 2 * WINDOW
            && best < self.start
            && log.len() == self.start + self.batch * ROWS
        {
            let batches = &log[self.start..];
            let n = Self::PROBES;
            let low = |batch: &[Observation]| batch[..n].iter().map(|p| p.value).min().unwrap();
            let halfway = log[0].value.midpoint(log[best].value);
            let mut groups = batches.chunks_exact(ROWS);
            let a = groups.next()?;
            let b = groups.next()?;
            let c = groups.next()?;
            if low(c) < halfway
                && low(b) > halfway
                && low(a) > low(b)
                && [a, b, c].iter().all(|rows| low(rows) < rows[n].value)
                && groups.rev().take(2).all(|rows| rows[n].value < low(rows))
            {
                return Some(Directions::Balanced {
                    radius: 0.04,
                    stride: 0.14,
                    period: Self::WINDOW,
                });
            }
        }
        // Include a retraced third center, but leave longer cycles
        // alone at the later review.
        if !matches!(
            self.directions,
            Directions::Random
                | Directions::Balanced {
                    period: Self::PROBES,
                    ..
                }
        ) {
            return None;
        }
        // After a flat third window, wait for two successive measured
        // centers to set records. At a quarter probe per axis we can
        // keep the winning center and change signs without a restart.
        let low = |rows: &[Observation]| rows.iter().map(|p| p.value).min().unwrap();
        if self.batch == axes.div_ceil(4 * Self::PROBES)
            && best + 1 == log.len()
            && log.len() == self.start + self.batch * ROWS
        {
            let previous = best - ROWS;
            if log[previous].value < low(&log[..previous])
                && low(&log[Self::RECHECK..3 * Self::WINDOW]) >= low(&log[..Self::RECHECK])
            {
                return Some(Directions::Balanced {
                    radius: 0.035,
                    stride: 0.09,
                    period: Self::WINDOW,
                });
            }
        }
        let half = axes.div_ceil(2 * Self::PROBES);
        if self.extend_review && self.batch == half + WINDOW {
            // A winning center warrants a longer step at the same
            // ratio of step to probe radius.
            let (radius, stride) = if best + 1 == log.len() {
                (0.06, 0.15)
            } else {
                (0.04, 0.10)
            };
            return Some(Directions::Balanced {
                radius,
                stride,
                period: Self::WINDOW,
            });
        }
        if self.batch != half {
            return None;
        }
        // A deferred center (or a subsequent blend) changes row offsets.
        if log.len() != self.start + self.batch * ROWS || best < self.start {
            return None;
        }
        let prior = low(&log[..self.start]);
        // Allow two windows of four batches to recover the local
        // winner. This requires an eighth of its gain per batch.
        let early = &log[self.start..self.start + 2 * WINDOW * ROWS];
        let (first, last) = early.split_at(2 * (WINDOW - 1) * ROWS);
        let before = low(first);
        let burst = low(&last[..ROWS]);
        if before < prior
            || before.saturating_sub(burst)
                <= log[0].value.saturating_sub(prior) / (2 * WINDOW) as u128
            || low(&last[ROWS..]) <= burst
        {
            return None;
        }

        // Regroup promptly if progress has already more than halved.
        // Otherwise finish one more window before changing directions.
        let end = log.len();
        let a = low(&log[..end - 2 * WINDOW * ROWS]);
        let b = a.min(low(&log[end - 2 * WINDOW * ROWS..end - WINDOW * ROWS]));
        if (b - log[best].value).saturating_mul(2) >= a - b {
            self.extend_review = true;
            return None;
        }
        Some(Directions::Balanced {
            radius: 0.04,
            stride: 0.12,
            period: Self::PROBES,
        })
    }

    // Review only measured centers. A provisional first center shifts both
    // indices. The two paths below share a trend of improving probe winners
    // and a third center that loses to its own probes.
    fn review_fit(&self, log: &[Observation]) -> Directions {
        let third = log.len() - 1;
        let second = third - (Self::PROBES + 1);
        let best = |rows: &[Observation]| rows.iter().map(|p| p.value).min().unwrap();
        let first_batch = &log[self.start..self.start + Self::PROBES];
        let second_batch = &log[second - Self::PROBES..second];
        let first_probe = best(first_batch);
        let second_probe = best(second_batch);
        let third_probe = best(&log[third - Self::PROBES..third]);
        if third_probe >= second_probe
            || second_probe >= first_probe
            || log[third].value <= third_probe
        {
            return Directions::Random;
        }
        let prior = best(&log[..self.start]);
        if log[second].value < prior {
            // The second fit won, but the third gave back over half the gain.
            let strongest = log[second].value.min(third_probe);
            if log[third].value > log[second].value
                && log[third].value > best(&log[..second])
                && log[third].value > log[0].value.midpoint(strongest)
            {
                return Directions::AfterReview;
            }
        } else if first_probe < log[0].value
            && third_probe < prior
            && second_batch
                .iter()
                .filter(|p| p.value < log[0].value)
                .count()
                <= Self::PROBES / 4
        {
            // Only a few probes improve the midpoint. A new winner is weak
            // if its gain is less than half the early local cost range.
            let window = &log[3 + BLOCK + 2..self.start];
            let range = window.iter().map(|p| p.value).max().unwrap() - best(window);
            if (log[0].value - third_probe).saturating_mul(2) < range {
                return Directions::AfterPreview;
            }
        }
        Directions::Random
    }

    fn next(
        &mut self,
        model: &Surrogate,
        best: usize,
        axes: &[usize],
        rng: &mut u64,
        seen: &Visited,
    ) -> Option<(Vec<u128>, u128)> {
        let log = &model.observations;
        let wide = axes.len() > 2 * Self::RECOVERY;
        if self.start == Self::EXTENDED && log.len() == self.start {
            self.center = Self::between(&log[0], &log[best]);
        }
        if wide
            && log.len() == self.start
            && (self.start == Self::DELAYED
                || (self.start == Self::RECOVERY
                    && matches!(self.center, Center::Measured(0))
                    && matches!(self.directions, Directions::Balanced { .. })))
        {
            self.start_delayed(model, best, axes.len());
        }
        // After an incomplete sweep, check the first three centers only
        // if all were measured and nothing beat the pre-switch winner.
        // On a strict reversal, return to the middle center and regroup
        // the axes, keeping the probe radius schedule's initial scale.
        if self.start == Self::DELAYED
            && matches!(self.directions, Directions::Random)
            && axes.len() > self.start
            && best < self.start
            && self.rows == 0
            && self.batch == 3
            && self.blend_after.is_none()
        {
            let first = self.start + Self::PROBES;
            let second = first + Self::PROBES + 1;
            let third = second + Self::PROBES + 1;
            debug_assert_eq!(third + 1, log.len());
            if log[second].value < log[first].value && log[third].value > log[second].value {
                self.directions = Directions::Balanced {
                    radius: 0.035,
                    stride: 0.14,
                    period: Self::PROBES,
                };
                self.center = Center::Measured(second);
                self.cycle_seed = word(rng) as u64;
            }
        }
        if self.start == Self::DELAYED && wide && self.rows == 0 && self.blend_after.is_none() {
            if let Some(directions) = self.regroup_delayed(log, best, axes.len()) {
                self.directions = directions;
                // At a cycle boundary prepare() already draws the seed.
                if matches!(directions, Directions::Balanced {period, ..} if !self.batch.is_multiple_of(period))
                {
                    self.cycle_seed = word(rng) as u64;
                }
            }
        }
        if self.start == Self::WINDOW && wide && self.rows == 0 {
            if matches!(self.directions, Directions::Random) {
                let switch = match self.batch {
                    2 if self.blend_after.is_none() => self.regroup_pair(log, best),
                    Self::PREVIEW_BATCH => self.regroup_rising_fits(log, best),
                    n if n == Self::PREVIEW_BATCH + 1 => self
                        .regroup_sparse(log, best)
                        .or_else(|| self.regroup_winning_preview(log, best))
                        .or_else(|| self.regroup_rising_fits(log, best)),
                    _ => None,
                };
                if let Some(directions) = switch {
                    self.directions = directions;
                    self.cycle_seed = word(rng) as u64;
                }
            }
            if self.batch == Self::PREVIEW_BATCH
                && self.blend_after.is_none()
                && matches!(self.directions, Directions::Random)
            {
                self.directions = self.review_fit(log);
            }
            // Finish a pending provisional step and its batch before moving
            // the center. An earlier strong fit gets until the 256-call review.
            let regroup = match self.directions {
                Directions::AfterPreview if !self.preview => {
                    self.center = Self::between(&log[log.len() - 1], &log[best]);
                    true
                }
                Directions::AfterReview => self.batch == Self::REVIEW_BATCH,
                _ => false,
            };
            if regroup {
                self.directions = Self::REGROUP;
                self.cycle_seed = word(rng) as u64;
            } else if self.blend_after.is_none() && matches!(self.directions, Directions::Random) {
                let half = axes.len().div_ceil(2 * Self::PROBES);
                let switch = if self.batch == half.div_ceil(2) {
                    self.confirm_sparse(log, best)
                } else {
                    self.regroup_preview(log, best, half)
                };
                if let Some(directions) = switch {
                    self.directions = directions;
                    self.cycle_seed = word(rng) as u64;
                }
            }
            if matches!(
                self.batch,
                1 | 2 | Self::PREVIEW_BATCH | 4 | 6 | Self::REVIEW_BATCH | Self::PROBES
            ) && matches!(self.directions, Directions::Random)
            {
                if let Some(directions) = self.review_early(log, best) {
                    self.directions = directions;
                    self.cycle_seed = word(rng) as u64;
                }
            }
        }
        if self.blend_after == Some(self.batch) {
            self.blend_after = None;
            let (x, key) = self.blend(log);
            if !seen.contains(model, &x, key) {
                return Some((x, key));
            }
        }
        loop {
            // Only the endpoints of a batch need the current scales.
            if self.rows == 0 {
                self.prepare(axes, model, rng, self.scales(axes.len()).0);
            }
            if self.rows == Self::PROBES {
                let step = self.step(axes, model, self.scales(axes.len()).1)?;
                self.batch += 1;
                self.rows = 0;
                // When a probe improves the midpoint but the incumbent
                // is better still, keep sampling from the fitted center
                // and spend its check on a better informed direction.
                // Only measurements can update the winner or stop search.
                if self.batch == 1 && self.start == Self::WINDOW {
                    let winner = log[..self.start].iter().map(|p| p.value).min()?;
                    let best_probe = self.probes.iter().map(|&i| log[i].value).min()?;
                    if winner < best_probe && best_probe < log[0].value {
                        self.center = Center::Proposed(step);
                        self.preview = true;
                        continue;
                    }
                }
                if self.batch == 2 && self.start != Self::RECOVERY && self.defer_second(log) {
                    // Spend the saved call after the last complete batch
                    // within the first power of two covering all axes.
                    // Even a delayed start leaves at least seven batches.
                    let horizon = axes.len().next_power_of_two();
                    self.blend_after = Some((horizon - self.start) / (Self::PROBES + 1));
                    self.center = Center::Proposed(step);
                    continue;
                }
                self.center = Center::Measured(log.len());
                let key = Self::step_key(&step, self.uniform_word.then_some(model.spans[0]));
                return Some((step, key));
            }
            if self.preview && self.batch == Self::PREVIEW_BATCH && self.rows == Self::PREVIEW_ROWS
            {
                self.preview = false;
                if let Some(x) = self.step(axes, model, self.scales(axes.len()).1) {
                    return Some(Visited::point(x));
                }
            }
            let row = self.rows;
            // Only record probes. A provisional step must never become
            // an extra row of the transform.
            self.probes[self.rows] = log.len();
            self.rows += 1;
            let x = if self.uniform_word && self.signs.is_empty() {
                let bit = 1u64 << row;
                let pick = move |[tagged, lo]: [u64; 2]| {
                    if tagged & bit == 0 {
                        (tagged >> Self::PROBES) as u128
                    } else {
                        lo as u128
                    }
                };
                let (groups, tail) = self.narrow.as_chunks::<8>();
                let mut x = Vec::with_capacity(self.narrow.len());
                // Capture the row mask by value through both closures
                // so the inner loop can keep it in a register.
                x.extend(groups.iter().flat_map(move |g| g.map(pick)));
                x.extend(tail.iter().copied().map(pick));
                x
            } else if self.uniform_word {
                // Select eight independent coordinates per group, then handle
                // any tail with the same word selection rule.
                let bit = 1 << row;
                let pick = |pair: [u64; 2], signs: u16| {
                    let mask = ((signs & bit != 0) as u64).wrapping_neg();
                    (pair[0] ^ (mask & pair[1])) as u128
                };
                let (chunks, rest) = self.narrow.as_chunks::<8>();
                let (bits, tail) = self.signs.as_chunks::<8>();
                let mut x = Vec::with_capacity(self.narrow.len());
                x.extend(
                    chunks
                        .iter()
                        .zip(bits)
                        .flat_map(|(a, b)| std::array::from_fn::<_, 8, _>(|i| pick(a[i], b[i]))),
                );
                x.extend(rest.iter().zip(tail).map(|(&a, &b)| pick(a, b)));
                x
            } else {
                self.choices
                    .iter()
                    .zip(&self.signs)
                    .map(|(pair, &signs)| pair[((signs >> row) & 1) as usize])
                    .collect()
            };
            return Some((x, self.keys[row]));
        }
    }

    // Unlike a probe, the fitted center has no prepared key. For a
    // 48-bit box with at most 2^11 coordinates each odd weight is
    // below 2^12, so sixteen weighted terms fit in one word.
    fn step_key(input: &[u128], uniform_max: Option<u128>) -> u128 {
        if input.len() > 2048 || !matches!(uniform_max, Some(m) if m <= u128::from(u64::MAX >> 16))
        {
            return Visited::key(input);
        }
        let (groups, tail) = input.as_chunks::<16>();
        let mut weight = 1u64;
        let mut key = 0u128;
        for group in groups {
            let mut sum = 0u64;
            for &x in group {
                sum += x as u64 * weight;
                weight += 2;
            }
            key += u128::from(sum);
        }
        for &x in tail {
            key += u128::from(x as u64 * weight);
            weight += 2;
        }
        key
    }

    fn step(&self, axes: &[usize], model: &Surrogate, stride: f64) -> Option<Vec<u128>> {
        let mut values = [0.; Self::PROBES];
        let cost = |index: usize| model.observations[index].value;
        let base = cost(self.probes[0]);
        for (v, &i) in values.iter_mut().zip(&self.probes[..self.rows]) {
            *v = delta(cost(i), base);
        }
        if self.rows < Self::PROBES {
            // Mean-center the observed rows. Unseen rows contribute zero
            // to this provisional contrast, including for a constant cost.
            let mean = values.iter().sum::<f64>() / self.rows as f64;
            for v in &mut values[..self.rows] {
                *v -= mean;
            }
        }
        transform(&mut values);
        // A sign flip cannot change a square. Keep the original order
        // of summation, including repeated columns.
        let squares = values.map(|v| v * v);
        let norm = (axes
            .iter()
            .map(|&j| squares[(self.columns[j] >> 1) as usize])
            .sum::<f64>()
            / Self::PROBES as f64)
            .sqrt();
        if norm == 0. {
            return None;
        }
        // Equal spans and columns imply identical step magnitudes.
        // Cache one magnitude per column for the first active span.
        let first = model.spans[axes[0]];
        let scale = magnitude(first) * stride;
        let steps = values.map(|v| (scale * v / norm).abs().round());

        // Test every rounded magnitude before casting. i64::MAX as f64
        // rounds up to 2^63, so use a strict test. Both signs must fit.
        if self.uniform_word && steps.iter().all(|&s| s < i64::MAX as f64) {
            let mut offsets = [0i64; 2 * Self::PROBES];
            for (i, pair) in offsets.chunks_exact_mut(2).enumerate() {
                let a = steps[i] as i64;
                let down = if values[i] > 0. { -a } else { a };
                pair.copy_from_slice(&[down, -down]);
            }
            // On smaller spans both a coordinate and a full-span move
            // fit in half the positive range. Clip once per column.
            if first <= (i64::MAX / 2) as u128 {
                let limit = first as i64;
                for step in &mut offsets {
                    *step = (*step).clamp(-limit, limit);
                }
                return Some(
                    self.center
                        .input(model)
                        .iter()
                        .zip(&self.columns)
                        .map(|(&v, &column)| {
                            (v as i64 + offsets[column as usize]).clamp(0, limit) as u128
                        })
                        .collect(),
                );
            }
            // Flipping the sign bit maps u64 in order onto the entire
            // i64 range. Signed saturation then clips at the same bounds.
            const SIGN: u64 = 1 << 63;
            let limit = (first as u64 ^ SIGN) as i64;
            let x = self
                .center
                .input(model)
                .iter()
                .zip(&self.columns)
                .map(|(&v, &column)| {
                    let step = offsets[column as usize];
                    let value = (v as u64 ^ SIGN) as i64;
                    let shifted = value.saturating_add(step).min(limit);
                    (shifted as u64 ^ SIGN) as u128
                })
                .collect();
            return Some(x);
        }
        // Keep the shuffled order for the norm above, but write the new
        // center in one pass over adjacent coordinates. Fixed axes have
        // span zero so neither direction can move them.
        let steps = steps.map(step_size);
        let x = self
            .center
            .input(model)
            .iter()
            .zip(&model.spans)
            .zip(&self.columns)
            .map(|((&v, &span), &column)| {
                let idx = (column >> 1) as usize;
                let amount = if span == first {
                    steps[idx]
                } else {
                    step_size(
                        (magnitude(span) * stride * values[idx] / norm)
                            .abs()
                            .round(),
                    )
                };
                // Descend against the contrast unless the column is
                // flipped. Either direction gives the same zero step
                // when the contrast vanishes.
                let positive = values[idx] > 0.;
                let lo = v.saturating_sub(amount);
                let hi = v.saturating_add(amount).min(span);
                if positive ^ (column & 1 == 1) {
                    lo
                } else {
                    hi
                }
            })
            .collect();
        Some(x)
    }
}

fn walsh(values: &mut [f64], probes: &[Observation]) {
    debug_assert_eq!(probes.len(), values.len());
    // Transform measured differences in O(rows log rows) using fixed
    // scratch space. Subtract before converting large offsets to f64.
    for (v, p) in values.iter_mut().zip(probes) {
        *v = delta(p.value, probes[0].value);
    }
    transform(values);
}

fn transform(values: &mut [f64]) {
    let rows = values.len();
    debug_assert!(rows.is_power_of_two());
    let mut half = 1;
    while half < rows {
        for chunk in values.chunks_exact_mut(2 * half) {
            let (left, right) = chunk.split_at_mut(half);
            for (a, b) in left.iter_mut().zip(right) {
                (*a, *b) = (*a + *b, *a - *b);
            }
        }
        half *= 2;
    }
}

// Spans and cost differences often fit in one word. Skip the full-width
// conversion helper when narrowing is exact.
fn magnitude(x: u128) -> f64 {
    if x <= u64::MAX as u128 {
        x as u64 as f64
    } else {
        x as f64
    }
}

fn delta(x: u128, y: u128) -> f64 {
    // Exact signed subtraction needs just one word when both operands
    // are nonnegative i64 values, including differences beyond 2^53.
    if x | y <= i64::MAX as u128 {
        return (x as i64 - y as i64) as f64;
    }
    let v = magnitude(x.abs_diff(y));
    if x >= y {
        v
    } else {
        -v
    }
}

fn shifted(x: u128, max: u128, step: f64) -> u128 {
    let step = step.round();
    // Saturating the rounded step to i64 keeps the same clipped
    // endpoint whenever the entire span fits in a positive i64.
    if max <= i64::MAX as u128 {
        return (x as i64).saturating_add(step as i64).clamp(0, max as i64) as u128;
    }
    offset(x, max, step < 0., step_size(step.abs()))
}

// A word conversion suffices for short steps. Since u64::MAX rounds
// to 2^64, keep the boundary itself on the full-width path.
fn step_size(amount: f64) -> u128 {
    if amount < u64::MAX as f64 {
        amount as u64 as u128
    } else {
        amount as u128
    }
}

fn offset(x: u128, max: u128, negative: bool, amount: u128) -> u128 {
    if negative {
        x.saturating_sub(amount)
    } else {
        x.saturating_add(amount).min(max)
    }
}

fn direction(
    axes: &[usize],
    spans: &[u128],
    probes: &[Observation],
    origin: &Observation,
) -> Option<Vec<f64>> {
    let mut g: Vec<_> = axes
        .iter()
        .zip(probes)
        .map(|(&j, p)| {
            delta(p.value, origin.value) * spans[j] as f64 / delta(p.input[j], origin.input[j])
        })
        .collect();
    let norm = g.iter().fold(0f64, |s, v| s.max(v.abs()));
    if norm == 0. {
        return None;
    }
    for v in &mut g {
        *v /= norm;
    }
    Some(g)
}

#[test]
fn one_word_conversions_preserve_full_width_rounding() {
    let limit = 1u128 << 64;
    for amount in [
        0,
        (1u128 << 53) + 1,
        limit - 2048,
        limit - 1,
        limit,
        limit + 1,
        limit + 4096,
        u128::MAX,
    ] {
        let high = u128::MAX;
        let low = high - amount;
        assert_eq!(delta(high, low), amount as f64);
        assert_eq!(delta(low, high), -(amount as f64));
        let step = amount as f64;
        let rounded = step.round() as u128;
        assert_eq!(shifted(0, high, step), rounded);
        assert_eq!(shifted(high, high, -step), high - rounded);
    }
}

#[test]
fn cached_columns_match_direct_draws_across_the_boundary() {
    let d = 323; // Three coordinates after the last full group.
    let axes: Vec<_> = (0..d).rev().collect();
    let mut call = 0;
    let model = super::minimize(&vec![1000; d], Projection::WINDOW, None, |_| {
        call += 1;
        Ok(match call {
            4 => 101,
            Projection::WINDOW => 110,
            _ => 100,
        })
    })
    .unwrap()
    .model;
    let seen = Visited::new(Projection::WINDOW);
    let end = 16 * 1024;
    // End exactly at the cache boundary, straddle it, or start outside.
    for offset in [0, end - d, end - d + 1, end] {
        let mut rng = super::SEED;
        for _ in 0..offset {
            word(&mut rng);
        }
        let mut direct = rng;
        let mut columns = vec![0; d];
        for &j in &axes {
            columns[j] = 2 + word(&mut direct) as usize % (2 * (Projection::PROBES - 1));
        }
        let mut fit = Projection::consider(&model.observations, d, true).unwrap();
        for row in 0..Projection::PROBES {
            let (x, key) = fit.next(&model, 0, &axes, &mut rng, &seen).unwrap();
            assert_eq!(rng, direct);
            assert_eq!(x.len(), d);
            for (j, &column) in columns.iter().enumerate() {
                let low = ((2 * row + 1) & column).count_ones() & 1 != 0;
                assert_eq!(x[j], if low { 465 } else { 535 });
            }
            assert_eq!(key, Visited::key(&x));
        }
    }
}

#[test]
fn first_shuffle_matches_direct_draws_and_preserves_stream() {
    // Revisit strided sizes, fill and evict the twelve small slots and
    // cross both cache boundaries.
    for n in [
        BLOCK, 323, 324, 323, 329, 335, 341, 323, 347, 353, 329, BLOCK, 359, 365, 371, 377, 383,
        389, 395, 323, 1024, 1025, 2048, 2049, 1025, 1024,
    ] {
        for (fixed, advanced) in [
            (false, false),
            (false, false),
            (false, false),
            (true, false),
            (false, true),
        ] {
            let mut axes: Vec<_> = (0..n).map(|i| i + usize::from(fixed)).collect();
            let mut expected = axes.clone();
            let mut rng = super::SEED;
            if advanced {
                word(&mut rng);
            }
            let mut direct = rng;
            let mut deferred_rng = rng;
            for i in (1..n).rev() {
                expected.swap(i, word(&mut direct) as usize % (i + 1));
            }
            let mut blocks = Blocks::new(&mut axes, n, false).unwrap();
            blocks.begin(0, 3, &mut rng, n + usize::from(fixed));
            assert_eq!(blocks.axes, expected);
            assert_eq!(rng, direct);
            if !fixed {
                // A uniform box can defer loading the identity even if a
                // duplicate corner advanced the stream before the first block.
                let mut empty = Vec::with_capacity(n);
                let mut deferred = Blocks::new(&mut empty, n, true).unwrap();
                deferred.begin(0, 3, &mut deferred_rng, n);
                assert_eq!(deferred.axes, expected);
                assert_eq!(deferred_rng, direct);
            }
        }
    }
}

#[test]
fn signed_masks_do_not_displace_endpoint_bits() {
    let d = 323;
    let axes: Vec<_> = (0..d).rev().collect();
    let packed_max = u128::from(u64::MAX >> Projection::PROBES);
    for max in [packed_max, packed_max + 1, u128::from(u64::MAX)] {
        let mut call = 0;
        let model = super::minimize(&vec![max; d], Projection::WINDOW, None, |_| {
            call += 1;
            Ok(match call {
                4 => 101,
                Projection::WINDOW => 110,
                _ => 100,
            })
        })
        .unwrap()
        .model;
        let mut fit = Projection::consider(&model.observations, d, true).unwrap();
        // Force clipping at the upper endpoint so its top bit matters
        // even when the span just exceeds the packed range.
        fit.center = Center::Measured(2);
        let seen = Visited::new(Projection::WINDOW);
        let mut rng = super::SEED;
        let step = (max as f64 * 0.035).round() as u128;
        for row in 0..Projection::PROBES {
            let (x, key) = fit.next(&model, 0, &axes, &mut rng, &seen).unwrap();
            assert_eq!(x.len(), d);
            for (&v, &column) in x.iter().zip(&fit.columns) {
                let low = ((2 * row + 1) & usize::from(column)).count_ones() & 1 != 0;
                assert_eq!(v, if low { max - step } else { max });
            }
            assert_eq!(key, Visited::key(&x));
        }
    }
}

#[test]
fn short_step_and_difference_match_full_width_boundaries() {
    let signed = 1u128 << 63;
    let word = 1u128 << 64;
    let limits = [
        0,
        1,
        (1u128 << 53) + 1,
        signed - 1,
        signed,
        signed + 1,
        word - 1,
        word,
        u128::MAX,
    ];
    for max in limits {
        for x in limits.into_iter().filter(|&x| x <= max) {
            let d = (max - x) as f64;
            assert_eq!(delta(max, x), d);
            assert_eq!(delta(x, max), -d);
            for amount in [
                0.49,
                0.5,
                1.5,
                (signed - 1024) as f64,
                signed as f64,
                word as f64,
            ] {
                let rounded = amount.round() as u128;
                assert_eq!(shifted(x, max, amount), x.saturating_add(rounded).min(max));
                assert_eq!(shifted(x, max, -amount), x.saturating_sub(rounded));
            }
        }
    }
}

#[test]
fn weighted_probe_keys_cross_the_single_word_limit() {
    let max = u128::from(u64::MAX >> Projection::PROBES);
    // At this span, twice the initial step times d² fits through d=967.
    // The smaller step in batch two fits at both dimensions.
    for d in [967, 968] {
        let axes: Vec<_> = (0..d).collect();
        let mut call = 0;
        let model = super::minimize(&vec![max; d], Projection::WINDOW, None, |_| {
            call += 1;
            Ok(match call {
                4 => 101,
                Projection::WINDOW => 110,
                _ => 100,
            })
        })
        .unwrap()
        .model;
        let mut fit = Projection::consider(&model.observations, d, true).unwrap();
        let seen = Visited::new(Projection::WINDOW);
        let mut rng = super::SEED;
        for batch in 0..=1 {
            fit.batch = batch;
            fit.rows = 0;
            let step = (max as f64 * fit.scales(d).0).round() as u128;
            for row in 0..Projection::PROBES {
                let (x, key) = fit.next(&model, 0, &axes, &mut rng, &seen).unwrap();
                assert_eq!(fit.signs.is_empty(), d == 967 || batch == 1);
                assert_eq!(x.len(), d);
                for (&v, &column) in x.iter().zip(&fit.columns) {
                    let low = ((2 * row + 1) & usize::from(column)).count_ones() & 1 != 0;
                    let mid = model.observations[0].input[0];
                    assert_eq!(v, if low { mid - step } else { mid + step });
                }
                assert_eq!(key, Visited::key(&x));
            }
        }
    }
}

#[test]
fn word_conversion_preserves_rounding_at_the_limits() {
    for n in [0, 1u128 << 53, 1 << 63, 1 << 64, 1 << 127, u128::MAX] {
        for delta in [0, 1, 3, 1023, 1024, 1025] {
            for v in [n.saturating_sub(delta), n.saturating_add(delta)] {
                assert_eq!(magnitude(v), v as f64);
            }
        }
    }
}

#[test]
fn grouped_center_keys_match_full_width_weighted_sums() {
    let bound = u128::from(u64::MAX >> 16);
    for d in [15, 16, 17, 1025, 2047, 2048, 2049] {
        for max in [bound, bound + 1, u128::MAX] {
            let mut x = vec![max; d];
            assert_eq!(Projection::step_key(&x, Some(max)), Visited::key(&x));
            for (j, v) in x.iter_mut().enumerate() {
                *v -= (j * j) as u128;
            }
            assert_eq!(Projection::step_key(&x, Some(max)), Visited::key(&x));
        }
        let mut x = vec![bound; d];
        x[d - 1] = u128::MAX;
        assert_eq!(Projection::step_key(&x, None), Visited::key(&x));
    }
}
