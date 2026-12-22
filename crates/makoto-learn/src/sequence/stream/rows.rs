//! Keep exactly the decoder inputs, current row and an optional second
//! state for stationary period-two recurrences. Each next step reads the
//! complete previous row, even for simultaneous updates such as swaps.
use super::Decoder;
use crate::sequence::{Head, MAX_FEATURES, MAX_OUTPUTS};
use std::iter::FusedIterator;

/// One row, stored inline. Only its active bytes are exposed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Row {
    bytes: [u8; MAX_OUTPUTS],
    width: u8,
}

impl AsRef<[u8]> for Row {
    fn as_ref(&self) -> &[u8] {
        &self.bytes[..self.width as usize]
    }
}

impl Row {
    fn from_heads(heads: &[Head], inputs: &[u8]) -> Self {
        let mut bytes = [0; MAX_OUTPUTS];
        for (dst, h) in bytes.iter_mut().zip(heads) {
            *dst = h.value(inputs);
        }
        Self {
            bytes,
            width: heads.len() as u8,
        }
    }
}

/// Incremental, allocation-free decoding after the encoder has finished.
/// The iterator borrows only the decoder. Its length counts remaining
/// rows and can reach `usize::MAX` regardless of row width.
#[derive(Clone, Debug)]
pub struct Rows<'a> {
    transition: &'a [Head],
    inputs: [u8; MAX_FEATURES],
    context_width: usize,
    row: Row,
    alternate: Option<Row>,
    remaining: usize,
}

impl<'a> Rows<'a> {
    pub(in crate::sequence) fn new(decoder: &'a Decoder, context: &[u8], n: usize) -> Self {
        let mut inputs = [0; MAX_FEATURES];
        inputs[..context.len()].copy_from_slice(context);
        let row = Row::from_heads(&decoder.initial, context);
        let mut rows = Self {
            transition: &decoder.transition,
            inputs,
            context_width: context.len(),
            row,
            alternate: None,
            remaining: n,
        };
        // A time-independent recurrence is determined by the previous row.
        // Returning to the first state after two updates proves both states
        // repeat forever. Never reuse this argument for position-aware heads.
        if n >= 3 && rows.transition.iter().all(|h| h.weights.last() == Some(&0)) {
            let second = rows.update(row);
            if rows.update(second) == row {
                rows.alternate = Some(second);
            }
            rows.inputs[context.len() + decoder.transition.len()] = 0;
        }
        rows
    }

    pub(in crate::sequence) fn current(&self) -> Option<Row> {
        (self.remaining != 0).then_some(self.row)
    }

    fn update(&mut self, previous: Row) -> Row {
        let end = self.context_width + self.transition.len();
        self.inputs[self.context_width..end].copy_from_slice(previous.as_ref());
        self.inputs[end] = self.inputs[end].wrapping_add(1);
        Row::from_heads(self.transition, &self.inputs)
    }

    /// Collect the remaining flat bytes, checking the byte count and
    /// reserving the entire destination before decoding. Returns `None`
    /// if the result cannot be represented or reserved.
    pub fn try_collect_flat(mut self) -> Option<Vec<u8>> {
        let bytes = self.remaining.checked_mul(self.transition.len())?;
        let mut out = Vec::new();
        out.try_reserve_exact(bytes).ok()?;
        // For a general decoder, the index byte and previous row determine
        // the next row. Once both repeat, reuse the entire generated block.
        // Compare at a multiple of 256 to align even a wrapped position.
        let block = if self.alternate.is_some() { 2 } else { 256 };
        while self.remaining != 0 {
            let start = out.len();
            let first = self.row;
            for _ in 0..self.remaining.min(block) {
                out.extend_from_slice(self.next()?.as_ref());
            }
            if self.remaining != 0 && first == self.row {
                while out.len() < bytes {
                    let copy = (out.len() - start).min(bytes - out.len());
                    out.extend_from_within(start..start + copy);
                }
                break;
            }
        }
        Some(out)
    }

    pub(super) fn collect_rows(self) -> Option<Vec<Vec<u8>>> {
        let mut rows = Vec::new();
        rows.try_reserve_exact(self.remaining).ok()?;
        for row in self {
            let mut bytes = Vec::new();
            bytes.try_reserve_exact(row.as_ref().len()).ok()?;
            bytes.extend_from_slice(row.as_ref());
            rows.push(bytes);
        }
        Some(rows)
    }
}

impl Iterator for Rows<'_> {
    type Item = Row;
    fn next(&mut self) -> Option<Row> {
        self.remaining = self.remaining.checked_sub(1)?;
        let row = self.row;
        if self.remaining != 0 {
            if let Some(other) = &mut self.alternate {
                std::mem::swap(&mut self.row, other);
            } else {
                self.row = self.update(row);
            }
        }
        Some(row)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.remaining, Some(self.remaining))
    }

    fn count(self) -> usize {
        self.remaining
    }

    fn last(mut self) -> Option<Row> {
        self.nth(self.remaining.checked_sub(1)?)
    }

    fn nth(&mut self, n: usize) -> Option<Row> {
        if n >= self.remaining {
            self.remaining = 0;
            return None;
        }
        if let Some(other) = &mut self.alternate {
            if n % 2 == 1 {
                std::mem::swap(&mut self.row, other);
            }
            self.remaining -= n;
        } else {
            let mut left = n;
            while left >= 256 {
                let first = self.row;
                for _ in 0..256 {
                    self.next()?;
                }
                left -= 256;
                if self.row == first {
                    self.remaining -= left - left % 256;
                    left %= 256;
                    break;
                }
            }
            for _ in 0..left {
                self.next()?;
            }
        }
        self.next()
    }
}

impl ExactSizeIterator for Rows<'_> {}
impl FusedIterator for Rows<'_> {}
