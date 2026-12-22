//! Deterministic binary classification. Exact integer Gini comparisons
//! avoid host floating-point decisions. Never accept a mixed leaf.
use super::{
    Context, Decision, Feature, Predicate, Test, MAX_DEPTH, MAX_NODES, MAX_OUTPUTS, MAX_WIDTH,
};
use crate::sequence::{stop::train::Classifier, MAX_FEATURES};

// This bounds storage and the integer cross-products in Split::consider.
pub(super) const LIMIT: usize = 1 << 20;

#[derive(Clone, Copy)]
struct Sample {
    values: [u8; MAX_FEATURES],
    stop: bool,
}

#[derive(Clone, Copy)]
struct Shape {
    channels: usize,
    width: usize,
}

impl Shape {
    fn index(self) -> usize {
        self.channels + self.width
    }

    fn feature(self, j: usize) -> Feature {
        if j < self.channels {
            Feature::Channel(j)
        } else if j < self.index() {
            Feature::Context(j - self.channels)
        } else {
            Feature::Index
        }
    }

    fn matches(self, s: &Sample, test: Test) -> bool {
        test.matches(
            &s.values[..self.channels],
            &s.values[self.channels..self.index()],
            s.values[self.index()],
        )
    }
}

pub(in crate::sequence) struct Learner {
    samples: Vec<Sample>,
    shape: Shape,
}

impl Classifier for Learner {
    type Output = Predicate;
    fn new(width: usize, channels: usize) -> Self {
        Self {
            shape: Shape { channels, width },
            samples: vec![],
        }
    }
    fn observe(
        &mut self,
        row: &[u8],
        x: &Context,
        index: usize,
        terminal: bool,
        _: &mut (),
    ) -> Option<()> {
        self.push(row, &x[..self.shape.width], index, terminal);
        Some(())
    }
    fn select(mut self, _: usize) -> Option<Predicate> {
        // Gini can isolate one rare value after another. A second pass
        // with balanced bit splits can represent any consistent table
        // on up to eight varying bits in at most 511 nodes at depth 8.
        [false, true].into_iter().find_map(|bits_only| {
            let mut budget = MAX_NODES;
            build(&mut self.samples, self.shape, 0, &mut budget, bits_only)
        })
    }
}

impl Learner {
    fn push(&mut self, row: &[u8], x: &[u8], index: usize, stop: bool) {
        let n = self.shape.index();
        let mut values = [0; MAX_FEATURES];
        values[..row.len()].copy_from_slice(row);
        values[row.len()..n].copy_from_slice(x);
        values[n] = index as u8;
        self.samples.push(Sample { values, stop });
    }
}

pub(super) fn fit(data: &[Decision<'_>]) -> Result<Predicate, String> {
    let sample = data.first().ok_or("expected at least one decision")?;
    let channels = sample.row.len();
    let width = sample.context.len();
    if data.len() > LIMIT || !(1..=MAX_OUTPUTS).contains(&channels) || width > MAX_WIDTH {
        return Err(format!("expected up to {LIMIT} decisions, 1..={MAX_OUTPUTS} output bytes and at most {MAX_WIDTH} context bytes"));
    }
    let mut learner = Learner::new(width, channels);
    for d in data {
        if d.row.len() != channels || d.context.len() != width {
            return Err("inconsistent decision dimensions".into());
        }
        learner.push(d.row, d.context, d.index, d.stop);
    }
    learner.select(channels).ok_or_else(|| {
        "conflicting decisions or no exact predicate within the search limits".into()
    })
}

#[derive(Default, Clone, Copy)]
struct Count {
    all: usize,
    stops: usize,
}

impl Count {
    fn add(&mut self, s: &Sample) {
        self.all += 1;
        self.stops += usize::from(s.stop);
    }
}

#[derive(Default)]
struct Split {
    best: Option<Test>,
    gain: u128,
    balance: u128,
    total: Count,
    bits_only: bool,
}

impl Split {
    // The Gini gain is proportional to delta² / (|yes| × |no|).
    // With at most 2^20 samples all cross-products fit in u128.
    // Allow a balanced zero-gain split, essential for learning XOR.
    fn consider(&mut self, test: Test, left: Count) {
        let n = self.total;
        if left.all == 0 || left.all == n.all {
            return;
        }
        let delta =
            (n.all as u128 * left.stops as u128).abs_diff(left.all as u128 * n.stops as u128);
        let gain = if self.bits_only { 0 } else { delta * delta };
        let balance = left.all as u128 * (n.all - left.all) as u128;
        let a = gain * self.balance;
        let b = self.gain * balance;
        if a > b || a == b && balance > self.balance {
            self.gain = gain;
            self.balance = balance;
            self.best = Some(test);
        }
    }

    fn column(&mut self, data: &[Sample], shape: Shape, j: usize) {
        let mut buckets = [Count::default(); 256];
        for row in data {
            buckets[row.values[j] as usize].add(row);
        }
        let feature = shape.feature(j);
        let mut prefix = Count::default();
        let mut bits = [Count::default(); 8];
        for (i, bucket) in buckets.into_iter().enumerate() {
            if bucket.all == 0 {
                continue;
            }
            prefix.all += bucket.all;
            prefix.stops += bucket.stops;
            // Orient a threshold toward the side with more terminal
            // observations per sample. Both orientations partition the
            // same data, including any unobserved values in a gap.
            if !self.bits_only && i < 255 {
                let threshold = if (prefix.stops as u64) * (self.total.all as u64)
                    >= (prefix.all as u64) * (self.total.stops as u64)
                {
                    Test::Le(feature, Feature::Constant(i as u8))
                } else {
                    Test::Le(Feature::Constant((i + 1) as u8), feature)
                };
                self.consider(threshold, prefix);
            }
            if !self.bits_only {
                self.consider(Test::Eq(feature, Feature::Constant(i as u8)), bucket);
            }
            for (bit, sum) in bits.iter_mut().enumerate() {
                if i & (1 << bit) != 0 {
                    sum.all += bucket.all;
                    sum.stops += bucket.stops;
                }
            }
        }
        for (i, count) in bits.into_iter().enumerate() {
            self.consider(Test::Bit(feature, i as u8), count);
        }
    }

    fn pair(&mut self, data: &[Sample], shape: Shape, i: usize, j: usize) {
        let (mut eq, mut le, mut ge) = (Count::default(), Count::default(), Count::default());
        for row in data {
            let (a, b) = (row.values[i], row.values[j]);
            if a == b {
                eq.add(row);
            }
            if a <= b {
                le.add(row);
            }
            if b <= a {
                ge.add(row);
            }
        }
        let (a, b) = (shape.feature(i), shape.feature(j));
        self.consider(Test::Eq(a, b), eq);
        self.consider(Test::Le(a, b), le);
        self.consider(Test::Le(b, a), ge);
    }
}

fn build(
    data: &mut [Sample],
    shape: Shape,
    depth: usize,
    budget: &mut usize,
    bits_only: bool,
) -> Option<Predicate> {
    *budget = budget.checked_sub(1)?;
    let stops = data.iter().filter(|s| s.stop).count();
    if stops == 0 || stops == data.len() {
        return Some(Predicate::Leaf(stops != 0));
    }
    if depth == MAX_DEPTH {
        return None;
    }
    let mut split = Split {
        total: Count {
            all: data.len(),
            stops,
        },
        bits_only,
        ..Split::default()
    };
    for j in 0..=shape.index() {
        split.column(data, shape, j);
    }
    if !bits_only {
        for i in 0..shape.index() {
            for j in i + 1..=shape.index() {
                split.pair(data, shape, i, j);
            }
        }
    }
    let test = split.best?;
    let mut mid = 0;
    for i in 0..data.len() {
        if shape.matches(&data[i], test) {
            data.swap(i, mid);
            mid += 1;
        }
    }
    let (yes, no) = data.split_at_mut(mid);
    Some(Predicate::Branch {
        test,
        yes: Box::new(build(yes, shape, depth + 1, budget, bits_only)?),
        no: Box::new(build(no, shape, depth + 1, budget, bits_only)?),
    })
}
