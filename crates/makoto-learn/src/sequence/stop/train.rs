//! Infer termination on free-running trajectories. Every emitted row
//! constrains the continuation side, and each trajectory shorter than
//! its budget contributes one inferred terminal state.
use super::{stream, Context, Decoder, Op, Operand, Stop, DEFAULT_LIMIT};
use crate::sequence::{search, Head, MAX_OUTPUTS};

type Error = (u8, u128);

/// Learned and user-supplied guards share candidate order, censored
/// boundaries and free-running decoder predictions. A supplied guard
/// can reject a trial immediately using its feedback function.
pub(in crate::sequence) trait Classifier<F = ()> {
    type Output;
    const NEEDS_TERMINAL: bool = true;
    fn new(width: usize, channels: usize) -> Self;
    fn start(&mut self, _rows: usize, _channels: usize) -> Option<()> {
        Some(())
    }
    fn observe(
        &mut self,
        row: &[u8],
        context: &Context,
        index: usize,
        terminal: bool,
        feedback: &mut F,
    ) -> Option<()>;
    fn select(self, channels: usize) -> Option<Self::Output>;
}

pub(in crate::sequence) struct Search<'a, N, C: Classifier<F> = Rules, F = ()> {
    feedback: F,
    labels: &'a [Vec<Vec<u8>>],
    terminal: Vec<bool>,
    width: usize,
    channels: usize,
    seen: Vec<Vec<Context>>,
    best_error: Error,
    pub(in crate::sequence) best: Option<(N, Decoder, C::Output)>,
}

impl<'a, N, C: Classifier<F>, F> Search<'a, N, C, F> {
    pub(in crate::sequence) fn new(
        labels: &'a [Vec<Vec<u8>>],
        width: usize,
        channels: usize,
        limits: Option<&[usize]>,
        feedback: F,
    ) -> Result<Option<Self>, String> {
        if limits.is_some_and(|xs| xs.len() != labels.len()) {
            return Err("expected one safety limit per input".into());
        }
        let mut terminal = Vec::with_capacity(labels.len());
        for (i, ys) in labels.iter().enumerate() {
            let limit = limits.map_or(DEFAULT_LIMIT, |xs| xs[i]);
            if ys.len() > limit {
                return Err(format!(
                    "sequence {i} exceeds its safety limit of {limit} rows"
                ));
            }
            terminal.push(ys.len() < limit);
        }
        if C::NEEDS_TERMINAL && !terminal.contains(&true) {
            return Ok(None);
        }
        Ok(Some(Self {
            feedback,
            labels,
            terminal,
            width,
            channels,
            seen: Vec::new(),
            best_error: (u8::MAX, u128::MAX),
            best: None,
        }))
    }

    pub(in crate::sequence) fn consider(&mut self, net: N, contexts: Vec<Context>) -> bool {
        if self.seen.contains(&contexts) {
            return false;
        }
        let width = self.width;
        let channels = self.channels;
        let initial = search::first_rows(self.labels, &contexts, width, channels);
        let mut best = None;
        let mut tried = vec![];
        for recurrent in [true, false] {
            let transition = search::steps(self.labels, &contexts, width, channels, recurrent);
            if tried.contains(&transition) {
                continue;
            }
            let mut decoder = Decoder {
                length: Head {
                    weights: vec![0; width],
                    bias: 0,
                },
                initial: initial.clone(),
                transition,
            };
            // If a channel starts at the same value on every visible row,
            // its fitted constant and a context projection may agree. Only
            // the empty sequences can then distinguish their first states.
            for offset in 0..=width {
                if offset != 0 {
                    let mut changed = false;
                    for (c, h) in decoder.initial.iter_mut().enumerate() {
                        let j = (c + offset - 1) % width;
                        if self
                            .labels
                            .iter()
                            .zip(&contexts)
                            .all(|(ys, x)| ys.first().is_none_or(|y| y[c] == x[j]))
                        {
                            let identity = (0..width).map(|i| i32::from(i == j)).collect();
                            *h = Head {
                                weights: identity,
                                bias: 0,
                            };
                            changed |= *h != initial[c];
                        } else {
                            h.clone_from(&initial[c]);
                        }
                    }
                    if !changed {
                        continue;
                    }
                }
                if let Some((error, stop)) = self.score(&decoder, &contexts) {
                    self.best_error = error;
                    if error.0 == 0 {
                        self.best = Some((net, decoder, stop));
                        return true;
                    }
                    best = Some((decoder.clone(), stop));
                }
            }
            tried.push(decoder.transition);
        }
        if let Some((decoder, stop)) = best {
            self.best = Some((net, decoder, stop));
        }
        self.seen.push(contexts);
        false
    }

    fn score(&mut self, d: &Decoder, contexts: &[Context]) -> Option<(Error, C::Output)> {
        let mut rules = C::new(self.width, self.channels);
        let mut error = (0, 0);
        for ((ys, x), &terminal) in self.labels.iter().zip(contexts).zip(&self.terminal) {
            // Empty examples test the proposed initial state. For nonempty
            // examples, the first omitted state is reached using the model's
            // own previous output, never a synthetic target byte.
            rules.start(ys.len(), self.channels)?;
            let n = ys.len().checked_add(usize::from(terminal))?;
            let mut rows = stream::Rows::new(d, &x[..self.width], n);
            for (index, expected) in ys.iter().enumerate() {
                let predicted = rows.next()?;
                for (&a, &b) in predicted.as_ref().iter().zip(expected) {
                    let diff = a.abs_diff(b);
                    error.0 = error.0.max(diff);
                    error.1 += u128::from(diff).pow(2);
                }
                if error >= self.best_error {
                    return None;
                }
                rules.observe(predicted.as_ref(), x, index, false, &mut self.feedback)?;
            }
            if terminal {
                rules.observe(rows.next()?.as_ref(), x, ys.len(), true, &mut self.feedback)?;
            }
        }
        rules.select(self.channels).map(|rule| (error, rule))
    }
}

pub(in crate::sequence) struct Rules {
    // Keep endpoint constraints as i16 to express impossible thresholds
    // just outside the byte range.
    le: [(i16, i16); MAX_OUTPUTS],
    ge: [(i16, i16); MAX_OUTPUTS],
    comparisons: Vec<Stop>,
}

impl Classifier for Rules {
    type Output = Stop;
    fn new(width: usize, channels: usize) -> Self {
        let mut comparisons = vec![];
        for channel in 0..channels {
            for rhs in (0..channels)
                .filter(|&j| j != channel)
                .map(Operand::Channel)
                .chain((0..width).map(Operand::Context))
            {
                for op in [Op::Le, Op::Ge] {
                    comparisons.push(Stop { channel, op, rhs });
                }
            }
        }
        Self {
            le: [(0, 255); MAX_OUTPUTS],
            ge: [(0, 255); MAX_OUTPUTS],
            comparisons,
        }
    }

    fn observe(
        &mut self,
        row: &[u8],
        x: &Context,
        _: usize,
        terminal: bool,
        _: &mut (),
    ) -> Option<()> {
        for (i, &v) in row.iter().enumerate() {
            let v = i16::from(v);
            if terminal {
                self.le[i].0 = self.le[i].0.max(v);
                self.ge[i].1 = self.ge[i].1.min(v);
            } else {
                self.le[i].1 = self.le[i].1.min(v - 1);
                self.ge[i].0 = self.ge[i].0.max(v + 1);
            }
        }
        self.comparisons
            .retain(|rule| rule.fires(row, x) == terminal);
        Some(())
    }

    fn select(self, channels: usize) -> Option<Stop> {
        for channel in 0..channels {
            for (op, (lo, hi)) in [(Op::Le, self.le[channel]), (Op::Ge, self.ge[channel])] {
                if lo <= hi {
                    // Choose the observed terminal endpoint if the training
                    // data leave several thresholds indistinguishable.
                    let rhs = Operand::Constant(if op == Op::Le { lo } else { hi } as u8);
                    return Some(Stop { channel, op, rhs });
                }
            }
        }
        self.comparisons.first().copied()
    }
}
