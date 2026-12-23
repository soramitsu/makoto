//! Locate the boundary between two pieces with exact teacher queries.
//!
//! Observations only bracket a cut. Two queries settle a proposed limit when
//! both neighboring points agree with their pieces. Otherwise bisect the
//! segment between the closest observations. A gap of `2^500` takes about 500
//! queries.

use super::{Cut, Formula, Model, Range};
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};

#[derive(Debug, Default)]
pub struct Refinement {
    /// New labeled inputs next to each boundary.
    pub rows: Vec<Vec<BigInt>>,
    pub labels: Vec<BigInt>,
    pub queries: usize,
    /// The query budget ended before every boundary was settled.
    pub exhausted: bool,
}

struct Probe<'a, F> {
    oracle: F,
    budget: usize,
    range: &'a Range,
    max_error: &'a BigInt,
    result: Refinement,
}

struct Side<'a> {
    row: &'a [BigInt],
    formula: &'a Formula,
}

// Points on the segment between two rows, at `steps + 1` integer positions.
fn point(a: &[BigInt], b: &[BigInt], k: &BigInt, steps: &BigInt) -> Vec<BigInt> {
    a.iter()
        .zip(b)
        .map(|(a, b)| a + (b - a) * k / steps)
        .collect()
}

impl<F> Probe<'_, F>
where
    F: FnMut(&[BigInt]) -> Result<Option<BigInt>, String>,
{
    /// `None` at an ineligible input or an exhausted budget.
    fn query(&mut self, x: &[BigInt]) -> Result<Option<BigInt>, String> {
        if self.result.queries == self.budget {
            self.result.exhausted = true;
            return Ok(None);
        }
        self.result.queries += 1;
        (self.oracle)(x)
    }

    fn agrees(&self, x: &[BigInt], y: &BigInt, f: &Formula) -> bool {
        (self.range.clamp(f.predict(x)) - y).abs() <= *self.max_error
    }

    fn settle(&mut self, cut: &Cut, below: &Side, above: &Side) -> Result<(), String> {
        let steps = below
            .row
            .iter()
            .zip(above.row)
            .map(|(a, b)| (a - b).abs())
            .max()
            .unwrap_or_default();
        if steps <= BigInt::one() {
            return Ok(());
        }
        let at = |k: &BigInt| point(below.row, above.row, k, &steps);
        // The last position below the proposed limit needs no query.
        let (mut low, mut high) = (BigInt::zero(), steps.clone());
        while &high - &low > BigInt::one() {
            let middle: BigInt = (&low + &high) >> 1;
            if cut.below(&at(&middle)) {
                low = middle;
            } else {
                high = middle;
            }
        }
        let (a, b) = (at(&low), at(&high));
        let Some(left) = self.query(&a)? else {
            return Ok(());
        };
        let Some(right) = self.query(&b)? else {
            return Ok(());
        };
        let before = self.agrees(&a, &left, below.formula);
        let after = self.agrees(&b, &right, above.formula);
        self.result.rows.extend([a, b]);
        self.result.labels.extend([left, right]);
        // Find where the piece below stops, on whichever side disagreed.
        let (mut low, mut high) = match (before, after) {
            (true, true) => return Ok(()),
            (false, _) => (BigInt::zero(), low),
            (true, false) => (low, steps.clone()),
        };
        let mut ends = [None, None];
        while &high - &low > BigInt::one() {
            let middle: BigInt = (&low + &high) >> 1;
            let x = at(&middle);
            let Some(y) = self.query(&x)? else { break };
            if self.agrees(&x, &y, below.formula) {
                low = middle;
                ends[0] = Some((x, y));
            } else {
                high = middle;
                ends[1] = Some((x, y));
            }
        }
        for (x, y) in ends.into_iter().flatten() {
            self.result.rows.push(x);
            self.result.labels.push(y);
        }
        Ok(())
    }

    fn walk(&mut self, model: &Model, rows: &[&Vec<BigInt>]) -> Result<(), String> {
        let Model::Split { cut, below, above } = model else {
            return Ok(());
        };
        let (left, right): (Vec<&Vec<BigInt>>, Vec<&Vec<BigInt>>) =
            rows.iter().partition(|x| cut.below(x));
        let closest = left
            .iter()
            .max_by_key(|x| cut.value(x))
            .zip(right.iter().min_by_key(|x| cut.value(x)));
        if let Some((a, b)) = closest {
            self.settle(
                cut,
                &Side {
                    row: a,
                    formula: below.leaf(a),
                },
                &Side {
                    row: b,
                    formula: above.leaf(b),
                },
            )?;
        }
        self.walk(below, &left)?;
        self.walk(above, &right)
    }
}

/// Query near every cut of a fitted model. The oracle returns `None` for an
/// input outside the teacher's precondition.
pub fn refine(
    model: &Model,
    rows: &[Vec<BigInt>],
    range: &Range,
    max_error: &BigInt,
    budget: usize,
    oracle: impl FnMut(&[BigInt]) -> Result<Option<BigInt>, String>,
) -> Result<Refinement, String> {
    let mut probe = Probe {
        oracle,
        budget,
        range,
        max_error,
        result: Refinement::default(),
    };
    let rows: Vec<&Vec<BigInt>> = rows.iter().collect();
    probe.walk(model, &rows)?;
    Ok(probe.result)
}
