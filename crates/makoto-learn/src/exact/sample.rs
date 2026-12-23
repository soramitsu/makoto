//! Deterministic inputs at every scale up to a limit.
//!
//! Uniform draws from a wide range are almost all near its top. Draw the
//! length of a number first, so that small values, word boundaries and values
//! thousands of bits long all occur. Constants from the teacher add the
//! neighborhoods where a rare branch is likely.

use num_bigint::{BigInt, Sign};
use num_traits::{One, Zero};

/// Inclusive endpoints. A missing one is genuinely open.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Axis {
    pub min: Option<BigInt>,
    pub max: Option<BigInt>,
}

pub struct Sampler<'a> {
    axes: &'a [Axis],
    /// Magnitudes of interest, tried with nearby offsets on every axis.
    anchors: &'a [BigInt],
    /// Longest magnitude drawn on an open side.
    bits: u64,
    state: u64,
}

impl Axis {
    pub fn contains(&self, n: &BigInt) -> bool {
        self.min.as_ref().is_none_or(|x| x <= n) && self.max.as_ref().is_none_or(|x| n <= x)
    }

    /// Number of values, if finite.
    pub fn len(&self) -> Option<BigInt> {
        Some(self.max.as_ref()? - self.min.as_ref()? + 1u8)
    }

    pub fn is_empty(&self) -> bool {
        self.len().is_some_and(|n| n <= BigInt::zero())
    }
}

impl<'a> Sampler<'a> {
    /// Streams with different seeds are independent draws.
    pub fn new(axes: &'a [Axis], anchors: &'a [BigInt], bits: u64, seed: u64) -> Self {
        Self {
            axes,
            anchors,
            bits: bits.max(8),
            state: seed,
        }
    }

    fn word(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn below(&mut self, n: u64) -> u64 {
        self.word() % n.max(1)
    }

    /// Uniform in `0..2^bits`.
    fn random(&mut self, bits: u64) -> BigInt {
        let words: Vec<u8> = (0..bits.div_ceil(64))
            .flat_map(|_| self.word().to_le_bytes())
            .collect();
        BigInt::from_bytes_le(Sign::Plus, &words) & ((BigInt::one() << bits) - 1u8)
    }

    fn small(&mut self) -> BigInt {
        BigInt::from(self.below(33)) - 16
    }

    /// Grow the exponent geometrically, so that a few draws cover each octave.
    fn exponent(&mut self, limit: u64) -> u64 {
        let octaves = u64::from(limit.max(2).ilog2());
        let base = 1u64 << self.below(octaves + 1);
        (base + self.below(base)).min(limit)
    }

    fn magnitude(&mut self, limit: u64) -> BigInt {
        match self.below(4) {
            0 => self.small(),
            1 => (BigInt::one() << self.exponent(limit)) + BigInt::from(self.below(3)) - 1,
            _ => {
                let bits = self.exponent(limit);
                self.random(bits)
            }
        }
    }

    fn coordinate(&mut self, axis: usize) -> BigInt {
        let Axis { min, max } = &self.axes[axis];
        let width = match (min, max) {
            (Some(lo), Some(hi)) => (hi - lo).bits(),
            _ => self.bits,
        };
        let anchored = !self.anchors.is_empty() && self.below(4) == 0;
        let n = if anchored {
            let k = self.below(self.anchors.len() as u64) as usize;
            let offset = self.small();
            &self.anchors[k] + offset
        } else {
            self.magnitude(width)
        };
        let n = if self.below(2) == 0 { n } else { -n };
        if self.axes[axis].contains(&n) && self.below(4) != 0 {
            return n;
        }
        // Measure from an endpoint. A folded offset always lies in range.
        let offset = BigInt::from(n.magnitude().clone());
        match (min, max) {
            (Some(lo), Some(hi)) => {
                let offset = offset % (hi - lo + 1u8);
                if self.below(2) == 0 {
                    lo + offset
                } else {
                    hi - offset
                }
            }
            (Some(lo), None) => lo + offset,
            (None, Some(hi)) => hi - offset,
            (None, None) => n,
        }
    }

    pub fn row(&mut self) -> Vec<BigInt> {
        let mut row: Vec<BigInt> = (0..self.axes.len()).map(|j| self.coordinate(j)).collect();
        // Independent draws rarely have nearly equal coordinates or differ in
        // only one, where comparisons and separate effects are visible.
        if row.len() > 1 && self.below(3) == 0 {
            let source = self.below(row.len() as u64) as usize;
            for j in 0..row.len() {
                if j != source && self.below(2) == 0 {
                    let near = &row[source] + self.small();
                    if self.axes[j].contains(&near) {
                        row[j] = near;
                    }
                }
            }
        }
        row
    }

    /// Zero and the endpoints, then draws. Rows may repeat.
    pub fn corners(&self) -> Vec<Vec<BigInt>> {
        let clamp = |n: i8| -> Vec<BigInt> {
            self.axes
                .iter()
                .map(|a| {
                    let n = BigInt::from(n);
                    match (&a.min, &a.max) {
                        (Some(lo), _) if n < *lo => lo.clone(),
                        (_, Some(hi)) if n > *hi => hi.clone(),
                        _ => n,
                    }
                })
                .collect()
        };
        let end = |high: bool| -> Vec<BigInt> {
            self.axes
                .iter()
                .map(|a| {
                    let end = if high { &a.max } else { &a.min };
                    end.clone()
                        .or_else(|| a.min.clone())
                        .or_else(|| a.max.clone())
                        .unwrap_or_default()
                })
                .collect()
        };
        vec![clamp(0), clamp(1), clamp(-1), end(false), end(true)]
    }
}

/// The input and its neighbors one step away on each axis.
pub fn stencil(axes: &[Axis], x: &[BigInt]) -> Vec<Vec<BigInt>> {
    let mut all = vec![x.to_vec()];
    for j in 0..x.len() {
        for step in [-1, 1] {
            let mut y = x.to_vec();
            y[j] += step;
            if axes[j].contains(&y[j]) {
                all.push(y);
            }
        }
    }
    all
}
