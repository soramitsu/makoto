//! Branch and bound under an instrument-supplied limit on change per tick.
use super::{Direction, Observation, Report, StopReason, MAX_COUNT};
use std::collections::BinaryHeap;

type Point = (usize, u16); // Time and score, with minima reflected into maxima.

// The heap orders intervals by attainable score, preferring wider intervals
// on ties. Consistency makes the nearest reading on each side sufficient:
// any more distant reading gives an equal or looser bound.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Interval {
    upper: u16,
    width: usize,
    time: usize,
    left: Option<Point>,
    right: Option<Point>,
}

impl Interval {
    fn new(len: usize, change: u16, left: Option<Point>, right: Option<Point>) -> Option<Self> {
        // An absent neighbor imposes only the physical ceiling.
        let (start, l) = left.map_or((0, MAX_COUNT), |(t, s)| (t + 1, s));
        let (end, r) = right.unwrap_or((len, MAX_COUNT));
        let width = end - start;
        if width == 0 {
            return None;
        }

        // At offset x the two bounds are l + step*(x+1) and r + step*(n-x).
        // Their minimum peaks at the nearest integer to their intersection.
        // Round before clamping and widen before multiplying by the row length.
        let n = width as i128;
        let step = i128::from(change);
        let (l, r) = (i128::from(l), i128::from(r));
        let x = (step * n + r - l)
            .checked_div(2 * step)
            .unwrap_or(n / 2)
            .clamp(0, n - 1);
        let upper = (l + step * (x + 1))
            .min(r + step * (n - x))
            .min(i128::from(MAX_COUNT));
        Some(Self {
            upper: upper as u16,
            width,
            time: start + x as usize,
            left,
            right,
        })
    }
}

pub(super) fn search(
    len: usize,
    direction: Direction,
    budget: usize,
    max_change: u16,
    gap: u16,
    mut read: impl FnMut(usize) -> Result<u16, String>,
) -> Result<Report, String> {
    let interval = |left, right| Interval::new(len, max_change, left, right);
    let mut current = interval(None, None).expect("nonempty recording");
    let mut pending = BinaryHeap::new();
    let mut calls = 0;
    let mut best = None;
    loop {
        let time = current.time;
        let count = read(time)?;
        calls += 1;
        let score = direction.score(count);
        for (t, s) in [current.left, current.right].into_iter().flatten() {
            let allowed = time.abs_diff(t).saturating_mul(usize::from(max_change));
            if usize::from(score.abs_diff(s)) > allowed {
                return Err(format!(
                    "readings at {t} and {time} violate the per-tick change limit {max_change}"
                ));
            }
        }
        let reading = Observation { time, count };
        let best = best.get_or_insert(reading);
        if score > direction.score(best.count) {
            *best = reading;
        }
        let point = Some((time, score));
        pending.extend(interval(current.left, point));
        pending.extend(interval(point, current.right));
        let remaining_gap = pending.peek().map_or(0, |i: &Interval| {
            i.upper.saturating_sub(direction.score(best.count))
        });
        let stop = if score == MAX_COUNT {
            StopReason::PhysicalLimit
        } else if calls == len {
            StopReason::Exhausted
        } else if remaining_gap <= gap {
            StopReason::GapCertified
        } else if calls == budget {
            StopReason::BudgetReached
        } else {
            current = pending.pop().expect("positive remaining gap");
            continue;
        };
        return Ok(Report::bounded(*best, calls, stop, remaining_gap));
    }
}

#[cfg(test)]
mod tests;
