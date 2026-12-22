//! Re-estimate the local correlation length after each refinement stage.
//! Only the requested observations and their row indices are available.
//!
//! ```
//! use makoto_learn::extrema::{Direction, series::multiscale::online::{Mode, Search}};
//! let search = Search::new(Direction::Max, 64, 1024, Mode::Local)?;
//! let (stages, report) = search.search(8192, Some(7), |i| Ok((i, (i as f64 / 20.).sin())))?;
//! assert_eq!((report.uniform_calls, report.calls), (16, 64));
//! assert_eq!(stages[0].calls, 24);
//! assert_eq!(stages.last().unwrap().next, 1);
//! # Ok::<(), String>(())
//! ```

use super::{pilot, Direction, Goal, Plan, Report, Sample, Strategy, Value};
use crate::extrema::{series::Refinement, uniform};
use std::cmp::Reverse;
use std::collections::BinaryHeap;

/// Choice of refinement order and stride rule after a uniform quarter-budget pilot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    /// Keep the ordinary priority queue, adapting only the stride.
    Local,
    /// Split the widest unread interval at coarse scales, then refine
    /// promising observations. Adapt the stride after each stage.
    Coverage,
    /// The same interval splitting with the ordinary fixed stride schedule.
    Even,
}

/// A decision made before the next stage, using only the first `calls` observations.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Decision {
    /// Total reads so far, including the pilot.
    pub calls: usize,
    /// Stride of the stage just completed.
    pub current: usize,
    /// Next stride under the ordinary factor-of-four reduction.
    pub nominal: usize,
    /// Actual next stride.
    pub next: usize,
    /// Estimated local correlation length in retained rows, when available.
    pub length: Option<f64>,
}

/// Stage decisions in read order, followed by the best observed sample and read counts.
pub type Outcome<R, V> = (Vec<Decision>, Report<Sample<R, V>>);

/// Empirical best-value search with an inspectable sequence of stride updates.
#[derive(Clone, Copy, Debug)]
pub struct Search {
    direction: Direction,
    budget: usize,
    stride: usize,
    mode: Mode,
}

impl Search {
    /// The initial stride is a positive power of two in retained rows.
    pub fn new(
        direction: Direction,
        budget: usize,
        stride: usize,
        mode: Mode,
    ) -> Result<Self, String> {
        super::row_level(stride)?;
        if budget == 0 {
            return Err("expected a positive read budget".into());
        }
        Ok(Self {
            direction,
            budget,
            stride,
            mode,
        })
    }

    /// Return the stage decisions and search report. The fixed control
    /// [Mode::Even] returns an empty decision list.
    pub fn search<R>(
        self,
        len: usize,
        seed: Option<u64>,
        read: impl FnMut(usize) -> Result<(R, f64), String>,
    ) -> Result<Outcome<R, f64>, String> {
        self.search_by(len, seed, read, |v| v)
    }

    /// Project measurements to finite values only for correlation estimation.
    /// Ranking and the returned winner retain the original measurement type.
    pub fn search_by<R, V: Value>(
        self,
        len: usize,
        seed: Option<u64>,
        read: impl FnMut(usize) -> Result<(R, V), String>,
        project: impl FnMut(V) -> f64,
    ) -> Result<Outcome<R, V>, String> {
        let cap = self.budget.min(len);
        let mut plan = Plan::new(self.direction, cap, Goal::Best);
        plan.seed = seed;
        plan.strategy = Strategy::Refined {
            uniform_budget: cap.div_ceil(4),
        };
        let mut state = State {
            mode: self.mode,
            len,
            resolution: len / cap.max(1),
            project,
            samples: Vec::new(),
            stage_start: cap.div_ceil(4),
            winner: 0,
            gaps: None,
            decisions: Vec::new(),
        };
        let result = plan.run_refined(
            len,
            None,
            |n, s| (n, uniform::times(len, s).take(n)),
            |_, _, _| Ok(self.stride),
            &mut state,
            read,
        )?;
        Ok((state.decisions, result))
    }
}

struct State<F> {
    mode: Mode,
    len: usize,
    resolution: usize,
    project: F,
    samples: Vec<(usize, f64)>,
    stage_start: usize,
    winner: usize,
    gaps: Option<Gaps>,
    decisions: Vec<Decision>,
}

// Use the nearest half around the current winner. Cap the likelihood
// calculation at 24 points to keep it local even with large budgets.
fn local_length(samples: &mut [(usize, f64)], winner: usize) -> Option<f64> {
    if samples.len() < 8 {
        return None;
    }
    let n = samples.len().div_ceil(2).clamp(8, 24);
    samples.select_nth_unstable_by_key(n - 1, |&(i, _)| (i.abs_diff(winner), i));
    let mut window = [(0usize, 0.); 24];
    let window = &mut window[..n];
    window.copy_from_slice(&samples[..n]);
    window.sort_unstable_by_key(|p| p.0);
    let lo = window.iter().map(|p| p.1).fold(f64::INFINITY, f64::min);
    let hi = window.iter().map(|p| p.1).fold(f64::NEG_INFINITY, f64::max);
    if lo == hi {
        return None;
    }
    let scale = if (hi - lo).is_finite() { 1. } else { 0.5 };
    for (_, v) in window.iter_mut() {
        *v = (*v * scale - lo * scale) / (hi * scale - lo * scale);
    }
    pilot::estimate(window)
}

impl<V, F: FnMut(V) -> f64> Refinement<V> for State<F> {
    fn record(&mut self, index: usize, value: V, winner: usize) -> Result<(), String> {
        let v = if self.mode == Mode::Even {
            0.
        } else {
            (self.project)(value)
        };
        if !v.is_finite() {
            return Err("expected a finite refinement projection".into());
        }
        self.samples.push((index, v));
        self.winner = winner;
        Ok(())
    }

    fn advance(&mut self, current: usize, nominal: usize) -> usize {
        if self.mode == Mode::Even {
            return nominal;
        }
        // A short budget or an exhausted residue class can skip a scale.
        // In that case keep the nominal reduction without fitting the pilot
        // alone or acting twice on identical evidence.
        let length = if self.samples.len() > self.stage_start {
            local_length(&mut self.samples, self.winner)
        } else {
            None
        };
        self.stage_start = self.samples.len();
        // Keep larger steps on smooth neighborhoods, or approach a short
        // scale sooner. Always preserve the last unit-stride stage.
        let next = match length {
            Some(l) if nominal > 1 && l >= current as f64 => current / 2,
            Some(l) if nominal > 4 && l < nominal as f64 / 2. => current / 8,
            _ => nominal,
        };
        self.decisions.push(Decision {
            calls: self.samples.len(),
            current,
            nominal,
            next,
            length,
        });
        next
    }

    fn explore(&mut self, stride: usize) -> Option<usize> {
        if self.mode == Mode::Local || stride <= self.resolution.max(1) {
            return None;
        }
        // Strides only decrease, so all reads before this phase ends
        // are accounted for by the pilot and the interval splits.
        let gaps = self
            .gaps
            .get_or_insert_with(|| Gaps::new(&mut self.samples, self.len));
        Some(gaps.split())
    }
}

// Half-open unread intervals ordered by width, then lower starting row.
struct Gaps(BinaryHeap<(usize, Reverse<usize>)>);

impl Gaps {
    fn new(samples: &mut [(usize, f64)], len: usize) -> Self {
        samples.sort_unstable_by_key(|p| p.0);
        let mut gaps = Self(BinaryHeap::new());
        let mut left = 0;
        for &(i, _) in samples.iter() {
            gaps.push(left, i);
            left = i + 1;
        }
        gaps.push(left, len);
        gaps
    }

    fn push(&mut self, left: usize, right: usize) {
        if left < right {
            self.0.push((right - left, Reverse(left)));
        }
    }

    fn split(&mut self) -> usize {
        let (width, Reverse(left)) = self.0.pop().expect("remaining unread rows");
        let mid = left + width / 2;
        self.push(left, mid);
        self.push(mid + 1, left + width);
        mid
    }
}

#[cfg(test)]
mod tests;
