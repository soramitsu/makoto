//! Search a finite list of candidates without replacement.

use super::*;
use std::cmp::{Ordering, Reverse};
use std::collections::VecDeque;

// One coordinate's distance divided by 2^scale. Compare leading bit
// positions before aligning significands. Even for a very wide axis the
// alignment never allocates more bits than the larger of the two deltas.
pub(super) struct Distance {
    pub delta: BigInt,
    pub scale: u64,
}

impl Distance {
    pub fn compare(&self, other: &Self) -> Ordering {
        if self.delta.is_zero() || other.delta.is_zero() {
            return self.delta.cmp(&other.delta);
        }
        let exponent = |d: &Self| i128::from(d.delta.bits()) - i128::from(d.scale);
        exponent(self)
            .cmp(&exponent(other))
            .then_with(|| match self.scale.cmp(&other.scale) {
                Ordering::Greater => self
                    .delta
                    .cmp(&(&other.delta << (self.scale - other.scale))),
                Ordering::Less => (&self.delta << (other.scale - self.scale)).cmp(&other.delta),
                Ordering::Equal => self.delta.cmp(&other.delta),
            })
    }
}

/// Which candidates to choose from and when to stop. Every field besides
/// `rows` and `budget` is optional.
#[derive(Default)]
pub struct Candidates<'a> {
    /// The features of each candidate. Equal features may describe distinct
    /// underlying values, so candidates are identified by index throughout.
    pub rows: &'a [Vec<BigInt>],
    /// The number of new measurements. Prior ones are free.
    pub budget: usize,
    pub target: Option<&'a BigInt>,
    /// The output type's true minimum, or `None` for a signed BigInt.
    pub floor: Option<&'a BigInt>,
    /// Indices and values from an earlier search of the same rows, in their
    /// original order.
    pub prior: Vec<(usize, BigInt)>,
    /// A cheap approximation of the objective, by index. It chooses the first
    /// candidate and every other one after that.
    pub guide: Option<IndexGuide<'a>>,
}

pub type IndexGuide<'a> = Box<dyn FnMut(usize) -> Option<BigInt> + 'a>;

/// Search a list without a guide or earlier measurements.
pub fn minimize_pool(
    rows: &[Vec<BigInt>],
    budget: usize,
    target: Option<&BigInt>,
    floor: Option<&BigInt>,
    measure: impl FnMut(usize) -> Result<BigInt, String>,
) -> Result<Minimum, String> {
    let search = Candidates {
        rows,
        budget,
        target,
        floor,
        ..Candidates::default()
    };
    search.run(measure)
}

impl Candidates<'_> {
    /// No candidate is measured twice and a larger budget extends the same
    /// sequence of choices.
    pub fn run(
        mut self,
        mut measure: impl FnMut(usize) -> Result<BigInt, String>,
    ) -> Result<Minimum, String> {
        let rows = self.rows;
        let first = rows.first().ok_or("empty minimization pool")?;
        if rows.iter().any(|row| row.len() != first.len()) {
            return Err("inconsistent feature dimensions".into());
        }
        if self.budget == 0 || first.is_empty() {
            return Err("minimization needs a positive budget and at least one coordinate".into());
        }
        let mut waiting: HashMap<usize, BigInt> = HashMap::new();
        for (i, y) in &self.prior {
            if *i >= rows.len() {
                return Err("a prior measurement is not in the pool".into());
            }
            if waiting.insert(*i, y.clone()).is_some() {
                return Err("a prior measurement is repeated".into());
            }
        }
        let done = finished(self.prior.iter().map(|(_, y)| y), self.target, self.floor);
        let mut queue: VecDeque<usize> = VecDeque::new();
        let mut guidance = Guidance::default();
        let ranks = self.guide.as_mut().map(|guide| {
            guidance.evaluations = rows.len();
            let mut ranks: Vec<_> = (0..rows.len())
                .filter_map(|i| guide(i).map(|y| (y, i)))
                .collect();
            ranks.sort();
            guidance.start = ranks.first().map(|(_, i)| rows[*i].clone());
            ranks.into_iter().map(|(_, i)| i).collect::<Vec<_>>()
        });
        let mut choice = Choice::new(rows);
        let mut observations: Vec<Observation> =
            Vec::with_capacity(rows.len().min(self.budget + self.prior.len()));
        let mut best = 0;
        let mut fresh = 0;
        let stop = loop {
            if done.is_some() && waiting.is_empty() {
                break done.expect("a reason");
            }
            if observations.len() == rows.len() {
                break Stop::Exhausted;
            }
            if fresh == self.budget && waiting.is_empty() {
                break Stop::Budget;
            }
            let turn = observations.len();
            let ranked = ranks
                .as_ref()
                .filter(|_| turn.is_multiple_of(2))
                .and_then(|ranks| ranks.iter().copied().find(|&i| !choice.used[i]));
            let mut index = choice.next(&observations);
            index = ranked.unwrap_or(index);
            if !waiting.is_empty()
                && queue.is_empty()
                && (done.is_some() || !waiting.contains_key(&index))
            {
                // Another version chose differently. Learn from all of its
                // measurements before spending a call.
                queue = self
                    .prior
                    .iter()
                    .map(|o| o.0)
                    .filter(|i| waiting.contains_key(i))
                    .collect();
            }
            if let Some(i) = queue.pop_front() {
                index = i;
            }
            let value = match waiting.remove(&index) {
                Some(y) => y,
                None => {
                    fresh += 1;
                    guidance.proposals += usize::from(ranked.is_some());
                    measure(index)?
                }
            };
            choice.record(index, &value);
            let better = turn == 0 || value < observations[best].value;
            observations.push(Observation {
                input: rows[index].clone(),
                value,
                index: Some(index),
            });
            if better {
                best = turn;
                guidance.improvements += usize::from(turn > 0 && ranked == Some(index));
                if done.is_none() {
                    let low = std::iter::once(&observations[best].value);
                    if let Some(stop) = finished(low, self.target, self.floor) {
                        break stop;
                    }
                }
            }
        };
        Ok(Minimum {
            best,
            reused: observations.len() - fresh,
            observations,
            stop,
            descent: None,
            guidance: ranks.is_some().then_some(guidance),
        })
    }
}

// The state of the selection. Store the nearest observation of every row and
// the axis realizing its maximum normalized distance. Recompute just that one
// difference instead of retaining an arbitrarily large integer per row.
struct Choice<'a> {
    rows: &'a [Vec<BigInt>],
    used: Vec<bool>,
    nearest: Vec<Option<(usize, usize)>>,
    spans: Vec<u64>,
    // With a single feature, three of four choices are the rows nearest to
    // where the line models point.
    line: Option<(Line, BigInt, BigInt)>,
}

impl<'a> Choice<'a> {
    fn new(rows: &'a [Vec<BigInt>]) -> Self {
        let limits: Vec<_> = (0..rows[0].len())
            .map(|j| {
                let values = rows.iter().map(|row| &row[j]);
                (values.clone().min().unwrap(), values.max().unwrap())
            })
            .collect();
        let line = match limits[..] {
            [(min, max)] => Some((Line::new(Vec::new()), min.clone(), max.clone())),
            _ => None,
        };
        Self {
            rows,
            used: vec![false; rows.len()],
            nearest: vec![None; rows.len()],
            spans: limits
                .iter()
                .map(|(min, max)| (*max - *min).bits())
                .collect(),
            line,
        }
    }

    // An unmeasured row. There must be one.
    fn next(&mut self, history: &[Observation]) -> usize {
        if history.is_empty() {
            return 0;
        }
        let last = history.len() - 1;
        let explore = history.len().is_multiple_of(4);
        let mut best = None;
        for (i, (row, entry)) in self.rows.iter().zip(&mut self.nearest).enumerate() {
            if self.used[i] {
                continue;
            }
            let component = |k: usize, j: usize| Distance {
                delta: (&row[j] - &history[k].input[j]).abs(),
                scale: self.spans[j],
            };
            let (axis, fresh) = (0..row.len())
                .map(|j| (j, component(last, j)))
                .max_by(|(_, a), (_, b)| a.compare(b))
                .unwrap();
            let prior = entry.map(|(k, j)| (k, component(k, j)));
            let (neighbor, d) = if let Some(old) = prior.filter(|(_, d)| !fresh.compare(d).is_lt())
            {
                old
            } else {
                *entry = Some((last, axis));
                (last, fresh)
            };
            // Favor lower predicted costs and break ties by distance.
            // Every fourth step explores by distance alone.
            let rank = (!explore).then_some(Reverse(&history[neighbor].value));
            if best
                .as_ref()
                .is_none_or(|(_, r, old)| rank.cmp(r).then_with(|| d.compare(old)).is_gt())
            {
                best = Some((i, rank, d));
            }
        }
        let index = best.expect("an unmeasured row").0;
        if explore {
            return index;
        }
        let Some((line, min, max)) = &mut self.line else {
            return index;
        };
        let Some(t) = line.next(min, max) else {
            return index;
        };
        // A second row with the same feature says nothing new about the line.
        let fresh = |i: &usize| !self.used[*i] && line.at(&self.rows[*i][0]).is_none();
        let fresh = (0..self.rows.len()).filter(fresh);
        fresh
            .min_by_key(|&i| (&self.rows[i][0] - &t).abs())
            .unwrap_or(index)
    }

    fn record(&mut self, index: usize, value: &BigInt) {
        self.used[index] = true;
        if let Some((line, ..)) = &mut self.line {
            let t = self.rows[index][0].clone();
            line.expect(&t);
            line.record(t, value.clone());
        }
    }
}
