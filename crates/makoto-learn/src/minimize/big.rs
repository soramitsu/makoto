//! Exact-integer search for objectives with arbitrary-precision arguments or results.
//!
//! Coordinates and costs have their original signs and units. A missing endpoint
//! means the line extends indefinitely. Models can suggest distant points but
//! only observations enter the result or satisfy the target.

use super::Stop;
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};
use std::collections::HashMap;
use std::hash::{DefaultHasher, Hash, Hasher};

mod curve;
mod joint;
mod line;
mod newton;
mod planes;
mod pool;
mod solve;
#[cfg(test)]
mod tests;
mod wander;

pub use pool::{minimize_pool, Candidates, IndexGuide};

use line::{Knot, Line};

#[derive(Debug, PartialEq, Eq)]
pub struct Observation {
    pub input: Vec<BigInt>,
    pub value: BigInt,
    /// Original pool index, even when several rows have the same features.
    pub index: Option<usize>,
}

/// Evidence that an objective may decrease forever: on some open side the best
/// input is also the farthest one measured, after at least four improvements
/// that each doubled its distance from the start. This does not prove that no
/// minimum exists.
#[derive(Debug, PartialEq, Eq)]
pub struct Descent {
    /// The largest number of such improvements along one coordinate.
    pub steps: usize,
    /// The coordinates that were still falling.
    pub axes: Vec<usize>,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Minimum {
    /// Index of the first lowest measurement in `observations`.
    pub best: usize,
    pub observations: Vec<Observation>,
    pub stop: Stop,
    /// How many observations came from `Search::prior`.
    pub reused: usize,
    pub descent: Option<Descent>,
    /// What the guide did, if there was one.
    pub guidance: Option<Guidance>,
}

/// The work of a guide. None of its values enter the result.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Guidance {
    /// Calls to the guide, including repeated inputs.
    pub evaluations: usize,
    /// The guide's own minimizer, unless it rejected its first input or
    /// seems to decrease forever.
    pub start: Option<Vec<BigInt>>,
    /// Inputs measured because the guide ranked them first.
    pub proposals: usize,
    /// How many of these improved the best measurement.
    pub improvements: usize,
}

type Bound = (Option<BigInt>, Option<BigInt>);

/// What to minimize over and when to stop. Every field besides `bounds` and
/// `budget` is optional.
#[derive(Default)]
pub struct Search<'a> {
    /// Inclusive intervals, each possibly unbounded.
    pub bounds: &'a [Bound],
    /// The number of new measurements. Prior ones are free.
    pub budget: usize,
    pub target: Option<&'a BigInt>,
    /// The output type's true minimum, or `None` for a signed BigInt.
    pub floor: Option<&'a BigInt>,
    /// Distinct measurements from an earlier search inside these bounds, in
    /// their original order. A search with the same bounds and guide repeats
    /// its earlier decisions from them and then continues.
    pub prior: Vec<(Vec<BigInt>, BigInt)>,
    /// A cheap approximation of the objective on the same inputs, or nothing
    /// where it does not apply. It suggests a starting point and can replace
    /// every other exploratory leap. After two predicted improvements in a
    /// row that fail, or a start no better than the first input, it is not
    /// consulted again.
    pub guide: Option<Guide<'a>>,
}

pub type Guide<'a> = Box<dyn FnMut(&[BigInt]) -> Option<BigInt> + 'a>;

/// Minimize over a product of inclusive intervals, each possibly unbounded.
/// `floor` is the output type's true minimum, or `None` for a signed BigInt.
/// No finite search on an unbounded domain can exhaust the domain.
pub fn minimize(
    bounds: &[Bound],
    budget: usize,
    target: Option<&BigInt>,
    floor: Option<&BigInt>,
    measure: impl FnMut(&[BigInt]) -> Result<BigInt, String>,
) -> Result<Minimum, String> {
    let search = Search {
        bounds,
        budget,
        target,
        floor,
        ..Search::default()
    };
    search.run(measure)
}

// Unwinds the search from any depth once a call settles it.
enum Halt {
    Stop(Stop),
    Failed(String),
}

type Step<T> = Result<T, Halt>;
type Measure<'a> = &'a mut dyn FnMut(&[BigInt]) -> Result<BigInt, String>;

// Coordinates may always reach 64 bits. A call can then add as many bits as
// the widest coordinate already has, up to 4,096, or reach the width of the
// largest output so far. Beyond 65,536 bits, a call adds at most 256.
const FREE_BITS: u64 = 64;
const FAST_BITS: u64 = 4096;
const WIDE_BITS: u64 = 65536;
const SLOW_BITS: u64 = 256;
// Calls to minimize the guide before the first descent.
const GUIDE_CALLS: usize = 1024;
// Failed predictions in a row after which a guide no longer proposes inputs.
const PATIENCE: usize = 2;

struct Run<'a> {
    search: Search<'a>,
    measure: Measure<'a>,
    // Coordinates with more than one legal value.
    axes: Vec<usize>,
    origin: Vec<BigInt>,
    observations: Vec<Observation>,
    // Hashes only narrow the comparison. Exact rows decide equality.
    seen: HashMap<u64, Vec<usize>>,
    prior: HashMap<u64, Vec<usize>>,
    waiting: usize,
    reused: usize,
    best: usize,
    // Bit lengths that limit the next coordinates.
    widest: u64,
    loudest: u64,
    // The first step on an axis where unit steps change nothing.
    grain: BigInt,
    // The last point where moves along a ridge failed, and how often.
    ridge: (usize, u32),
    // Distant points do not fit a curve before this many observations.
    doubtful: usize,
    // The improvement from the last successful descent.
    gain: Option<BigInt>,
    rng: u64,
    cursor: Vec<BigInt>,
    guidance: Guidance,
    // Leaps that only a guide considers draw from their own stream, so a
    // rejected guide leaves the other choices as they were.
    spare: u64,
    // Proposals in a row that did not improve the result as predicted.
    doubt: usize,
}

fn digest(x: &[BigInt]) -> u64 {
    let mut state = DefaultHasher::new();
    x.hash(&mut state);
    state.finish()
}

impl Search<'_> {
    /// Search with a deterministic objective. No input is measured twice and
    /// a larger budget extends the same sequence of queries.
    pub fn run(
        self,
        mut measure: impl FnMut(&[BigInt]) -> Result<BigInt, String>,
    ) -> Result<Minimum, String> {
        if self.budget == 0 || self.bounds.is_empty() {
            return Err("minimization needs a positive budget and at least one coordinate".into());
        }
        let mut origin = Vec::with_capacity(self.bounds.len());
        let mut axes = Vec::new();
        let mut widest = FREE_BITS;
        for (j, (lo, hi)) in self.bounds.iter().enumerate() {
            let start = match (lo, hi) {
                (Some(l), Some(h)) if h < l => return Err("minimum exceeds maximum".into()),
                (Some(l), Some(h)) => (l + h + 1u8) >> 1,
                (None, None) => BigInt::zero(),
                (Some(x), None) | (None, Some(x)) => x.clone(),
            };
            if lo.is_none() || lo != hi {
                axes.push(j);
            }
            for x in [lo, hi].into_iter().flatten() {
                widest = widest.max(x.bits());
            }
            origin.push(start);
        }
        let mut prior: HashMap<u64, Vec<usize>> = HashMap::new();
        for (i, (x, _)) in self.prior.iter().enumerate() {
            if !inside(self.bounds, x) {
                return Err("a prior measurement is outside the bounds".into());
            }
            let row = prior.entry(digest(x)).or_default();
            if row.iter().any(|&j| self.prior[j].0 == *x) {
                return Err("a prior measurement is repeated".into());
            }
            row.push(i);
        }
        // Earlier measurements may already suffice. Report the best of all.
        let done = finished(self.prior.iter().map(|o| &o.1), self.target, self.floor);
        if let Some(stop) = done {
            let rows = self.prior.into_iter();
            let observations: Vec<_> = rows
                .map(|(input, value)| Observation {
                    input,
                    value,
                    index: None,
                })
                .collect();
            let best = (0..observations.len()).min_by_key(|&i| &observations[i].value);
            return Ok(Minimum {
                best: best.expect("a measurement"),
                reused: observations.len(),
                observations,
                stop,
                descent: None,
                guidance: self.guide.map(|_| Guidance::default()),
            });
        }
        let mut run = Run {
            waiting: self.prior.len(),
            axes,
            origin,
            observations: Vec::with_capacity(
                self.budget.min(super::INITIAL_CAPACITY) + self.prior.len(),
            ),
            seen: HashMap::new(),
            prior,
            reused: 0,
            best: 0,
            widest,
            loudest: 0,
            grain: BigInt::one(),
            ridge: (0, 0),
            doubtful: 0,
            gain: None,
            rng: super::SEED,
            cursor: Vec::new(),
            guidance: Guidance::default(),
            spare: super::SEED,
            doubt: 0,
            search: self,
            measure: &mut measure,
        };
        let stop = match run.explore() {
            Halt::Stop(stop) => stop,
            Halt::Failed(message) => return Err(message),
        };
        let descent = run.descent();
        let guided = run.search.guide.is_some();
        Ok(Minimum {
            guidance: guided.then_some(run.guidance),
            best: run.best,
            observations: run.observations,
            stop,
            reused: run.reused,
            descent,
        })
    }
}

// Whether measurements already answer the question.
fn finished<'a>(
    mut values: impl Iterator<Item = &'a BigInt> + Clone,
    target: Option<&BigInt>,
    floor: Option<&BigInt>,
) -> Option<Stop> {
    if target.is_some_and(|t| values.clone().any(|y| y <= t)) {
        return Some(Stop::Target);
    }
    values.any(|y| Some(y) == floor).then_some(Stop::LowerBound)
}

fn inside(bounds: &[Bound], x: &[BigInt]) -> bool {
    x.len() == bounds.len()
        && x.iter().zip(bounds).all(|(x, (lo, hi))| {
            lo.as_ref().is_none_or(|l| l <= x) && hi.as_ref().is_none_or(|h| x <= h)
        })
}

impl Run<'_> {
    fn known(&self, x: &[BigInt]) -> Option<usize> {
        let row = self.seen.get(&digest(x))?;
        row.iter()
            .copied()
            .find(|&i| self.observations[i].input == x)
    }

    fn accept(&mut self, input: Vec<BigInt>, value: BigInt) -> Step<usize> {
        let i = self.observations.len();
        self.seen.entry(digest(&input)).or_default().push(i);
        let widest = input.iter().map(BigInt::bits).max().unwrap_or(0);
        self.widest = self.widest.max(widest);
        self.loudest = self.loudest.max(value.bits());
        self.observations.push(Observation {
            input,
            value,
            index: None,
        });
        if i > 0 && self.observations[i].value >= self.observations[self.best].value {
            return Ok(i);
        }
        self.best = i;
        let low = std::iter::once(&self.observations[i].value);
        match finished(low, self.search.target, self.search.floor) {
            Some(stop) => Err(Halt::Stop(stop)),
            None => Ok(i),
        }
    }

    /// The observation at `x`. Only an input that has never been measured
    /// uses the budget.
    fn probe(&mut self, x: Vec<BigInt>) -> Step<usize> {
        debug_assert!(inside(self.search.bounds, &x));
        if let Some(i) = self.known(&x) {
            return Ok(i);
        }
        if self.waiting > 0 {
            let row = self.prior.get(&digest(&x)).into_iter().flatten();
            let old = row.copied().find(|&i| self.search.prior[i].0 == x);
            if let Some(i) = old {
                self.waiting -= 1;
                self.reused += 1;
                let y = self.search.prior[i].1.clone();
                return self.accept(x, y);
            }
            // The earlier run took a different path. Learn from everything
            // it measured before spending another call.
            self.waiting = 0;
            for (x, y) in std::mem::take(&mut self.search.prior) {
                if self.known(&x).is_none() {
                    self.reused += 1;
                    self.accept(x, y)?;
                }
            }
        }
        if self.observations.len() - self.reused == self.search.budget {
            return Err(Halt::Stop(Stop::Budget));
        }
        let y = (self.measure)(&x).map_err(Halt::Failed)?;
        self.accept(x, y)
    }

    fn consult(&mut self, x: &[BigInt]) -> Option<BigInt> {
        let guide = self.search.guide.as_mut()?;
        self.guidance.evaluations += 1;
        guide(x)
    }

    // Measure a point that the guide prefers.
    fn suggest(&mut self, x: Vec<BigInt>) -> Step<usize> {
        let (best, count) = (self.best, self.observations.len());
        let result = self.probe(x);
        self.guidance.proposals += usize::from(self.observations.len() > count);
        self.guidance.improvements += usize::from(self.best != best);
        result
    }

    // Minimize the guide itself and measure its best input. This jump may
    // reach 65,536 bits at once.
    fn guided_start(&mut self) -> Step<()> {
        if self.search.guide.is_none() {
            return Ok(());
        }
        let search = Search {
            bounds: self.search.bounds,
            budget: GUIDE_CALLS,
            ..Search::default()
        };
        let limit = self.reach().max(WIDE_BITS);
        let mut low: Option<(BigInt, Vec<BigInt>)> = None;
        let mut escaped = false;
        let result = search.run(|x| {
            escaped = x.iter().any(|x| x.bits() > limit);
            if escaped {
                return Err("the guide seems to have no minimum".into());
            }
            let y = self.consult(x).ok_or("outside the guide's domain")?;
            if low.as_ref().is_none_or(|(best, _)| y < *best) {
                low = Some((y.clone(), x.to_vec()));
            }
            Ok(y)
        });
        escaped |= result.is_ok_and(|run| run.descent.is_some());
        if let Some((_, x)) = low.filter(|_| !escaped) {
            self.guidance.start = Some(x.clone());
            let origin = self.best;
            self.suggest(x)?;
            if self.best == origin {
                self.doubt = PATIENCE;
            }
        }
        Ok(())
    }

    fn value(&self, i: usize) -> &BigInt {
        &self.observations[i].value
    }

    fn input(&self, i: usize) -> &[BigInt] {
        &self.observations[i].input
    }

    // Bits allowed in the next coordinate. Prevents an objective without a
    // minimum from turning a small budget into unlimited memory use.
    fn reach(&self) -> u64 {
        let next = if self.widest < WIDE_BITS {
            self.widest + self.widest.min(FAST_BITS)
        } else {
            self.widest + SLOW_BITS
        };
        next.max((self.loudest + FREE_BITS).min(WIDE_BITS))
    }

    // Legal values of one coordinate under the bounds and the growth limit.
    fn range(&self, j: usize) -> (BigInt, BigInt) {
        let cap = BigInt::one() << self.reach();
        let (lo, hi) = &self.search.bounds[j];
        (
            lo.clone().unwrap_or_else(|| -&cap),
            hi.clone().unwrap_or(cap),
        )
    }

    fn admit(&self, mut x: Vec<BigInt>) -> Vec<BigInt> {
        for &j in &self.axes {
            let (lo, hi) = self.range(j);
            if x[j] < lo {
                x[j] = lo;
            } else if x[j] > hi {
                x[j] = hi;
            }
        }
        x
    }

    // The next unmeasured point of a finite box in odometer order. The cursor
    // advances once per measured input and never materializes the product.
    fn next_unseen(&mut self) -> Option<Vec<BigInt>> {
        let bounds = self.search.bounds;
        if self.cursor.is_empty() {
            let low: Option<Vec<_>> = bounds.iter().map(|b| b.0.clone()).collect();
            self.cursor = low?;
        }
        while self.known(&self.cursor).is_some() {
            let j = (0..bounds.len())
                .find(|&j| bounds[j].1.as_ref().is_none_or(|h| self.cursor[j] < *h))?;
            for (x, (lo, _)) in self.cursor.iter_mut().zip(bounds).take(j) {
                x.clone_from(lo.as_ref().unwrap());
            }
            self.cursor[j] += 1u8;
        }
        Some(self.cursor.clone())
    }

    // Count the improvements that at least doubled the distance to the start
    // along an axis whose farthest measured point is also the best one.
    fn descent(&self) -> Option<Descent> {
        let mut records: Vec<usize> = Vec::new();
        for i in 0..self.observations.len() {
            if records
                .last()
                .is_none_or(|&r| self.value(i) < self.value(r))
            {
                records.push(i);
            }
        }
        let distance = |i: usize, j: usize| &self.input(i)[j] - &self.origin[j];
        let best = self.best;
        let mut result = Descent {
            steps: 0,
            axes: Vec::new(),
        };
        for &j in &self.axes {
            let end = distance(best, j);
            let (lo, hi) = &self.search.bounds[j];
            let side = if end.is_negative() { lo } else { hi };
            let farther = |i: usize| {
                let d = distance(i, j);
                d.sign() == end.sign() && d.magnitude() > end.magnitude()
            };
            if end.is_zero() || side.is_some() || (0..self.observations.len()).any(farther) {
                continue;
            }
            let (mut steps, mut last) = (0, BigInt::zero());
            for &i in &records {
                let d = distance(i, j).abs();
                if d > &last * 2u8 {
                    steps += 1;
                    last = d;
                }
            }
            if steps >= 4 {
                result.steps = result.steps.max(steps);
                result.axes.push(j);
            }
        }
        (result.steps > 0).then_some(result)
    }
}
