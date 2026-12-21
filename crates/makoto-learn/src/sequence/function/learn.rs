//! Compact symbolic fits followed by exact, full-state fallback.
use super::{
    predicate, Context, Decision, Feature, Function, Key, Test, MAX_DECISIONS, MAX_DEPTH,
    MAX_NODES, MAX_OUTPUTS, MAX_WIDTH,
};
use crate::sequence::stop::train::Classifier;
use Feature::{Channel, Constant, Context as Enc};
use Function::{Branch, Leaf};
mod expressions;

#[derive(Clone, Copy)]
struct Sample {
    row: [u8; MAX_OUTPUTS],
    x: Context,
    i: usize,
    stop: bool,
}
pub(in crate::sequence) struct Learner<const SYMBOLIC: bool> {
    data: Vec<Sample>,
    width: usize,
    channels: usize,
}
impl<const SYMBOLIC: bool> Classifier for Learner<SYMBOLIC> {
    type Output = Function;
    fn new(width: usize, channels: usize) -> Self {
        Self {
            data: vec![],
            width,
            channels,
        }
    }
    fn observe(&mut self, row: &[u8], x: &Context, i: usize, stop: bool, _: &mut ()) -> Option<()> {
        let mut bytes = [0; MAX_OUTPUTS];
        bytes[..row.len()].copy_from_slice(row);
        self.data.push(Sample {
            row: bytes,
            x: *x,
            i,
            stop,
        });
        Some(())
    }
    fn select(mut self, _: usize) -> Option<Function> {
        let data = &mut self.data;
        if let Some(p) = expressions::fit(data, self.width, self.channels) {
            return Some(p);
        }
        let mut budget = MAX_NODES;
        if let Some(p) = build(data, self.width, self.channels, 0, &mut budget) {
            return Some(canonical(p));
        }
        if SYMBOLIC {
            return None;
        }
        // At most one positive per uncapped input in trajectory mode.
        // Sorting also puts contradictory decisions next to each other.
        data.sort_unstable_by_key(|s| (s.i, s.row, s.x));
        let mut keys = Vec::new();
        for run in data.chunk_by(|a, b| (a.i, a.row, a.x) == (b.i, b.row, b.x)) {
            let s = run[0];
            if run.iter().any(|v| v.stop != s.stop) {
                return None;
            }
            if s.stop {
                keys.push(Key {
                    index: s.i,
                    row: s.row[..self.channels].to_vec(),
                    context: s.x[..self.width].to_vec(),
                });
            }
        }
        Some(Function::Table(keys))
    }
}

pub(super) fn fit<const SYMBOLIC: bool>(data: &[Decision<'_>]) -> Result<Function, String> {
    let first = data.first().ok_or("expected a decision")?;
    let (w, c) = (first.context.len(), first.row.len());
    if w > MAX_WIDTH || !(1..=MAX_OUTPUTS).contains(&c) || data.len() > MAX_DECISIONS {
        return Err("invalid decision dimensions or sample count".into());
    }
    let mut learner = Learner::<SYMBOLIC>::new(w, c);
    for d in data {
        if d.row.len() != c || d.context.len() != w {
            return Err("inconsistent decision dimensions".into());
        }
        let mut x = [0; MAX_WIDTH];
        x[..w].copy_from_slice(d.context);
        learner
            .observe(d.row, &x, d.index, d.stop, &mut ())
            .ok_or("invalid decision")?;
    }
    learner.select(c).ok_or_else(|| {
        if SYMBOLIC {
            "conflicting decisions or no symbolic stop rule found within the search budget".into()
        } else {
            "conflicting decisions at the same state and position".into()
        }
    })
}

fn canonical(p: Function) -> Function {
    let Some(mut tests) = p.any_of() else {
        return p;
    };
    tests.sort_by_key(|t| match t {
        Test::Byte(_) => (0, 0),
        Test::AtLeast {
            base: Some(Enc(i)), ..
        } => (1, *i),
        _ => (2, 0),
    });
    tests
        .into_iter()
        .rev()
        .fold(Leaf(false), |no, test| Branch {
            test,
            yes: Box::new(Leaf(true)),
            no: Box::new(no),
        })
}

// A threshold beyond the largest continuing gap accepts every possible
// terminal for a given base without introducing any false stops.
fn threshold(data: &[Sample], base: Option<Feature>) -> Option<(usize, Test)> {
    let gap = |s: &Sample| {
        s.i.checked_sub(base.map_or(0, |b| usize::from(b.value(&s.row, &s.x, 0))))
    };
    let offset = match data.iter().filter(|s| !s.stop).filter_map(gap).max() {
        Some(n) => n.checked_add(1)?,
        None => 0,
    };
    if base.is_some() && offset > usize::MAX - 255 {
        return None;
    }
    let hits = data
        .iter()
        .filter(|s| s.stop && gap(s).is_some_and(|n| n >= offset))
        .count();
    (hits != 0).then_some((hits, Test::AtLeast { base, offset }))
}

// Prefer an exact single bit or singleton position to many isolated
// thresholds. When position aliases under byte reduction, a high bit
// can also separate mixed data so each side learns its own byte rule.
fn positions(data: &[Sample], stops: usize) -> (Option<Test>, Option<Test>) {
    let first = data.iter().find(|s| s.stop).unwrap().i;
    if data.iter().all(|s| s.stop == (s.i == first)) {
        return (Some(Test::At(first)), None);
    }
    let mut varied = data.iter().fold(0, |bits, s| bits | (s.i ^ first));
    let mut split = None;
    let mut gain = 0u64;
    while varied != 0 {
        let bit = varied.trailing_zeros() as u8;
        varied &= varied - 1;
        let (mut yes, mut positive) = (0usize, 0usize);
        for s in data {
            if s.i & (1 << bit) != 0 {
                yes += 1;
                positive += usize::from(s.stop);
            }
        }
        if yes == stops && positive == stops {
            return (Some(Test::Bit(bit)), None);
        }
        let delta = (positive as u64 * data.len() as u64).abs_diff(yes as u64 * stops as u64);
        if bit >= 8 && (delta > gain || split.is_none()) {
            gain = delta;
            split = Some(Test::Bit(bit));
        }
    }
    (None, split)
}

fn build(
    data: &mut [Sample],
    w: usize,
    c: usize,
    depth: usize,
    budget: &mut usize,
) -> Option<Function> {
    *budget = budget.checked_sub(1)?;
    let stops = data.iter().filter(|s| s.stop).count();
    if stops == 0 || stops == data.len() {
        return Some(Leaf(stops != 0));
    }
    if depth == MAX_DEPTH {
        return None;
    }
    let mut best = None;
    for base in std::iter::once(None)
        .chain((0..w).map(|i| Some(Enc(i))))
        .chain((0..c).map(|i| Some(Channel(i))))
    {
        if let Some((hits, test)) = threshold(data, base) {
            if best.is_none_or(|(n, _)| hits > n) {
                best = Some((hits, test));
            }
        }
    }
    let (exact, split) = if best.is_some_and(|(hits, _)| hits == stops) {
        (None, None)
    } else {
        positions(data, stops)
    };
    // Avoid making a long chain of singleton exceptions when only a
    // tiny suffix happens to be positive in a large truth table.
    let best = best.filter(|(hits, _)| *hits >= stops / 32);
    let test = if let Some(test) = exact.or_else(|| best.map(|(_, test)| test)) {
        test
    } else {
        let rows: Vec<_> = data
            .iter()
            .map(|s| Decision {
                row: &s.row[..c],
                context: &s.x[..w],
                index: s.i,
                stop: s.stop,
            })
            .collect();
        if let Ok(p) = predicate::Predicate::fit(&rows) {
            return bytes(p, depth, budget);
        }
        split?
    };
    let mut mid = 0;
    for i in 0..data.len() {
        let s = &data[i];
        if test.matches(&s.row, &s.x, s.i) {
            data.swap(mid, i);
            mid += 1;
        }
    }
    let (yes, no) = data.split_at_mut(mid);
    Some(Branch {
        test,
        yes: Box::new(build(yes, w, c, depth + 1, budget)?),
        no: Box::new(build(no, w, c, depth + 1, budget)?),
    })
}

fn bytes(p: predicate::Predicate, depth: usize, budget: &mut usize) -> Option<Function> {
    use predicate::{Predicate, Test as Byte};
    match p {
        Predicate::Leaf(x) => Some(Leaf(x)),
        Predicate::Branch { test, yes, no } => {
            if depth >= MAX_DEPTH {
                return None;
            }
            *budget = budget.checked_sub(2)?;
            let test = match test {
                Byte::Le(a, Constant(0)) => Test::Byte(Byte::Eq(a, Constant(0))),
                Byte::Bit(Feature::Index, i) => Test::Bit(i),
                t => Test::Byte(t),
            };
            Some(Branch {
                test,
                yes: Box::new(bytes(*yes, depth + 1, budget)?),
                no: Box::new(bytes(*no, depth + 1, budget)?),
            })
        }
    }
}
