//! Learn clipped affine heads and compare complete autoregressive rollouts.
//! Exact row counts are a condition of admission, even for approximate fits.
use super::{Context, Decoder, Head, MAX_FEATURES, MAX_WIDTH};

type Error = (u8, u128);

pub(super) struct Search<'a, N> {
    labels: &'a [Vec<Vec<u8>>],
    width: usize,
    channels: usize,
    best_error: Error,
    streaming: bool,
    seen: Vec<Vec<Context>>,
    pub(super) best: Option<(N, Decoder)>,
}

impl<'a, N> Search<'a, N> {
    pub(super) fn new(labels: &'a [Vec<Vec<u8>>], width: usize, channels: usize) -> Self {
        Self {
            labels,
            width,
            channels,
            best_error: (u8::MAX, u128::MAX),
            streaming: false,
            seen: vec![],
            best: None,
        }
    }

    // In stream mode the caller has already established an exact machine-
    // sized length for each sequence. The decoder's byte head is unused.
    pub(super) fn streaming(labels: &'a [Vec<Vec<u8>>], width: usize, channels: usize) -> Self {
        Self {
            streaming: true,
            ..Self::new(labels, width, channels)
        }
    }

    /// Stop at the first exact rollout. Two encoders with identical training
    /// contexts induce the same decoder search, so fit only the first.
    pub(super) fn consider(&mut self, net: N, contexts: Vec<Context>) -> bool {
        if self.seen.contains(&contexts) {
            return false;
        }
        let pairs = contexts.iter().zip(self.labels);
        let length = if self.streaming {
            Head {
                weights: vec![0; self.width],
                bias: 0,
            }
        } else {
            let lengths = pairs.clone().map(|(x, y)| Row::new(x, y.len() as u8));
            let Some(length) = fit(lengths, self.width, None, true) else {
                return false;
            };
            length
        };
        let initial = first_rows(self.labels, &contexts, self.width, self.channels);
        let transition =
            |recurrent| steps(self.labels, &contexts, self.width, self.channels, recurrent);
        let mut decoder = Decoder {
            length,
            initial,
            transition: transition(true),
        };
        let mut error = self.score(&decoder, &contexts);
        if error.0 != 0 {
            // A small one-step residual can grow on autoregressive rollout.
            // Also try position and context alone, with no feedback drift.
            let stable = Decoder {
                transition: transition(false),
                ..decoder.clone()
            };
            let other = self.score(&stable, &contexts);
            if other < error {
                (decoder, error) = (stable, other);
            }
        }
        if error < self.best_error {
            self.best = Some((net, decoder));
            self.best_error = error;
        }
        self.seen.push(contexts);
        error.0 == 0
    }

    fn score(&self, decoder: &Decoder, contexts: &[Context]) -> Error {
        let mut error = (0, 0);
        for (x, ys) in contexts.iter().zip(self.labels) {
            if self.streaming {
                let rows = super::stream::Rows::new(decoder, &x[..self.width], ys.len());
                for (row, target) in rows.zip(ys) {
                    for (&a, &b) in row.as_ref().iter().zip(target) {
                        let d = a.abs_diff(b);
                        error.0 = error.0.max(d);
                        error.1 += u128::from(d).pow(2);
                    }
                    if error > self.best_error {
                        return error;
                    }
                }
                continue;
            }
            let bytes = decoder.generate(&x[..self.width]);
            debug_assert_eq!(bytes.len(), ys.len() * self.channels);
            for (a, &b) in bytes.into_iter().zip(ys.iter().flatten()) {
                let d = a.abs_diff(b);
                error.0 = error.0.max(d);
                error.1 += u128::from(d).pow(2);
            }
            if error > self.best_error {
                break;
            }
        }
        error
    }
}

/// Fit the initial heads using examples with an observed first row.
pub(super) fn first_rows(
    labels: &[Vec<Vec<u8>>],
    contexts: &[Context],
    width: usize,
    channels: usize,
) -> Vec<Head> {
    let pairs = contexts.iter().zip(labels);
    (0..channels)
        .map(|c| {
            let first = pairs
                .clone()
                .filter_map(|(x, y)| Some(Row::new(x, y.first()?[c])));
            fit(first, width, None, false).expect("constant readout")
        })
        .collect()
}

/// Teacher-forced update, excluding any unobserved terminal row.
pub(super) fn steps(
    labels: &[Vec<Vec<u8>>],
    contexts: &[Context],
    width: usize,
    channels: usize,
    recurrent: bool,
) -> Vec<Head> {
    let pairs = contexts.iter().zip(labels);

    (0..channels)
        .map(|c| {
            let rows = pairs.clone().flat_map(move |(x, y)| {
                y.windows(2).enumerate().map(move |(i, ys)| {
                    let mut row = Row::new(x, ys[1][c]);
                    let end = width + ys[0].len();
                    row.x[width..end].copy_from_slice(&ys[0]);
                    row.x[end] = (i + 1) as u8;
                    row
                })
            });
            fit(
                rows,
                width + channels + 1,
                Some((width, c, recurrent)),
                false,
            )
            .expect("constant readout")
        })
        .collect()
}

#[derive(Clone, Copy)]
struct Row {
    x: [u8; MAX_FEATURES],
    y: u8,
}
impl Row {
    fn new(context: &Context, y: u8) -> Self {
        let mut x = [0; MAX_FEATURES];
        x[..MAX_WIDTH].copy_from_slice(context);
        Self { x, y }
    }
}

type Term = (usize, i32);

fn dot(terms: &[Term], row: Row) -> i32 {
    terms.iter().map(|&(i, w)| w * i32::from(row.x[i])).sum()
}

// An interior target fixes the bias. Clipped endpoints only constrain one
// side of its feasible interval. An empty intersection is a counterexample.
fn constrain(terms: &[Term], row: Row, lo: &mut i32, hi: &mut i32) -> bool {
    let b = i32::from(row.y) - dot(terms, row);
    if row.y > 0 {
        *lo = (*lo).max(b);
    }
    if row.y < 255 {
        *hi = (*hi).min(b);
    }
    lo <= hi
}

fn head(terms: &[Term], features: usize, bias: i32) -> Head {
    let mut weights = vec![0; features];
    for &(i, w) in terms {
        weights[i] = w;
    }
    Head { weights, bias }
}

// Enumerate sparse affine maps by number of nonzero coefficients. Allow
// every combination on a hidden vector and up to three inputs on wider
// transitions. The recursion depth is bounded by MAX_WIDTH, not sequence size.
fn combinations(
    order: &[usize],
    left: usize,
    terms: &mut Vec<Term>,
    visit: &mut impl FnMut(&[Term]) -> Option<Head>,
) -> Option<Head> {
    if left == 0 {
        return visit(terms);
    }
    for j in 0..=order.len() - left {
        for weight in [1, -1, 2, -2] {
            terms.push((order[j], weight));
            let result = combinations(&order[j + 1..], left - 1, terms, visit);
            terms.pop();
            if result.is_some() {
                return result;
            }
        }
    }
    None
}

fn fit(
    rows: impl Iterator<Item = Row> + Clone,
    features: usize,
    transition: Option<(usize, usize, bool)>,
    exact: bool,
) -> Option<Head> {
    let mut order = Vec::with_capacity(features);
    if let Some((width, channel, recurrent)) = transition {
        // Prefer feedback from this channel when the training set cannot
        // distinguish two equally sparse coefficients.
        if recurrent {
            order.push(width + channel);
            order.extend((width..features - 1).filter(|&i| i != width + channel));
        }
        order.extend(0..width);
        order.push(features - 1);
    } else {
        order.extend(0..features);
    }

    // Start with a few constraints. Save a late failing row so similar
    // proposals can fail early without another scan of a long sequence.
    let mut checks = rows.clone().take(8).collect::<Vec<_>>();
    let limit = if order.len() <= MAX_WIDTH {
        order.len()
    } else {
        3
    };
    let mut terms = Vec::with_capacity(MAX_WIDTH);
    for size in 0..=limit {
        if let Some(found) = combinations(&order, size, &mut terms, &mut |terms| {
            let (mut lo, mut hi) = (-255, 255);
            for &row in &checks {
                if !constrain(terms, row, &mut lo, &mut hi) {
                    return None;
                }
            }
            for row in rows.clone().skip(8) {
                if !constrain(terms, row, &mut lo, &mut hi) {
                    if checks.len() < 64 {
                        checks.push(row);
                    }
                    return None;
                }
            }
            Some(head(terms, features, 0.clamp(lo, hi)))
        }) {
            return Some(found);
        }
    }
    if exact {
        return None;
    }

    // Approximate heads use a bounded, evenly spaced sample. Constant,
    // unary and binary maps compete on maximum byte error then sum of
    // squared errors. Complete rollouts are always checked on all inputs.
    let count = rows.clone().count();
    let sample = rows.step_by(count.div_ceil(64).max(1)).collect::<Vec<_>>();
    let mut best = (u8::MAX, u64::MAX);
    let mut answer = None;
    for size in 0..=order.len().min(2) {
        combinations(&order, size, &mut terms, &mut |terms| {
            let (mut lo, mut hi) = (-255, 255);
            for &row in &sample {
                constrain(terms, row, &mut lo, &mut hi);
            }
            let mid = (lo + hi).div_euclid(2);
            for b in [mid, mid + 1, 0] {
                let b = b.clamp(-255, 255);
                let mut error = (0, 0);
                for &row in &sample {
                    let d = ((dot(terms, row) + b).clamp(0, 255) as u8).abs_diff(row.y);
                    error.0 = error.0.max(d);
                    error.1 += u64::from(d).pow(2);
                    if error >= best {
                        break;
                    }
                }
                if error < best {
                    best = error;
                    answer = Some(head(terms, features, b));
                }
            }
            None
        });
    }
    answer
}
