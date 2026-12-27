//! Look for inputs where a comparison changes direction. The positions
//! in a trace are execution ordinals, so an intervening branch can make
//! them incomparable. Only an actual wrong label can trigger a repair.
use std::cmp::Ordering::{self, Equal, Greater, Less};

// Two bits per observation keep the shared label cache bounded, even
// when a callback returns very long traces. Zero means absent.
#[derive(Clone, Copy, Default)]
pub(super) struct Trace(u64);

impl Trace {
    // Bit and trace modes never share a cache. Preserve the difference
    // between a false bit and a cached row carrying only its label.
    pub(super) fn from_bit(bit: Option<bool>) -> Self {
        Self(bit.map_or(0, |b| 1 + u64::from(b)))
    }

    pub(super) fn bit(self) -> Option<bool> {
        (self.0 != 0).then_some(self.0 == 2)
    }

    pub(super) fn new(orders: &[Ordering]) -> Self {
        let mut bits = 0;
        for order in orders.iter().take(32).rev() {
            bits = (bits << 2)
                | match order {
                    Less => 1,
                    Equal => 2,
                    Greater => 3,
                };
        }
        Self(bits)
    }

    // The direction can change on a sweep. An earlier equality that
    // changes truth value can instead select a different branch.
    fn same_prefix(self, other: Self, index: usize) -> bool {
        (0..index).all(|i| (self.get(i) == Some(Equal)) == (other.get(i) == Some(Equal)))
    }

    fn get(self, index: usize) -> Option<Ordering> {
        match (self.0 >> (index * 2)) & 3 {
            1 => Some(Less),
            2 => Some(Equal),
            3 => Some(Greater),
            _ => None,
        }
    }
}

/// Hold a discovered equality fixed while sweeping the other fields.
/// This also reaches comparisons hidden behind short-circuit guards.
/// A missing trace is inconclusive (e.g. a cached training label).
pub(super) fn probe(
    widths: &[u32],
    limit: usize,
    mut visit: impl FnMut(&[u64]) -> Result<Option<Trace>, String>,
) -> Result<(), String> {
    // Match the maximum arity supported by neighborhood verification.
    if widths.len() > 6 || widths.contains(&1) {
        return Ok(());
    }
    let mut left = limit.min(4096);
    // Record which fields were fixed on the way to each equality.
    // Releasing a field here would repeat the parent sweep and spend
    // the comparison budget before reaching later guards.
    let mut anchors = vec![(vec![0; widths.len()], 0u8)];
    let mut next = 0;
    while next < anchors.len() {
        let (mut row, fixed) = anchors[next].clone();
        next += 1;
        for (axis, &width) in widths.iter().enumerate() {
            let bit = 1 << axis;
            if fixed & bit != 0 {
                continue;
            }
            let saved = row[axis];
            let max = u64::MAX >> (64 - width);
            let mut sample = |x| {
                if left == 0 {
                    return Ok(None);
                }
                left -= 1;
                row[axis] = x;
                visit(&row)
            };
            let mut remember = |x| {
                if anchors.len() < 32 && x != saved {
                    let mut anchor = anchors[next - 1].0.clone();
                    anchor[axis] = x;
                    if !anchors.iter().any(|(r, _)| *r == anchor) {
                        anchors.push((anchor, fixed | bit));
                    }
                }
            };
            if !sweep(max, &mut sample, &mut remember)? {
                return Ok(());
            }
            row[axis] = saved;
        }
    }
    Ok(())
}

// Return false when the visitor requests a stop or runs out of budget.
fn sweep(
    max: u64,
    sample: &mut impl FnMut(u64) -> Result<Option<Trace>, String>,
    remember: &mut impl FnMut(u64),
) -> Result<bool, String> {
    let mut endpoints = [(0, Trace::default()), (max, Trace::default())];
    for (x, trace) in &mut endpoints {
        let Some(t) = sample(*x)? else {
            return Ok(false);
        };
        *trace = t;
        if t.0 == 0 {
            // Training often includes zero and the unsigned maximum.
            *x = if *x == 0 { 1 } else { max - 1 };
            let Some(t) = sample(*x)? else {
                return Ok(false);
            };
            *trace = t;
        }
    }
    // At an endpoint an equality can enter a branch and shift every
    // later comparison. Save the match and step inside the domain.
    let [(low, a), (high, b)] = endpoints;
    for (i, other, neighbor) in [(0, b, low + 1), (1, a, high - 1)] {
        let (x, t) = endpoints[i];
        if (0..32).any(|j| t.get(j) == Some(Equal) && other.get(j) != Some(Equal)) {
            remember(x);
            let Some(inner) = sample(neighbor)? else {
                return Ok(false);
            };
            endpoints[i] = (neighbor, inner);
        }
    }
    let [(low, a), (high, b)] = endpoints;
    for index in 0..32 {
        let (Some(start), Some(end)) = (a.get(index), b.get(index)) else {
            break;
        };
        if start == end {
            continue;
        }
        if start == Equal || end == Equal {
            remember(if start == Equal { low } else { high });
            continue;
        }
        // Either operand can be the varying one. When the midpoint
        // reaches an earlier guard, try the adjacent inputs to recover
        // the original comparison before discarding either half.
        let (mut lo, mut hi) = (low, high);
        'bisect: while hi - lo > 1 {
            let mid = lo + (hi - lo) / 2;
            for x in [mid, mid - 1, mid + 1] {
                if x <= lo || x >= hi {
                    continue;
                }
                let Some(t) = sample(x)? else {
                    return Ok(false);
                };
                if !t.same_prefix(a, index) || !t.same_prefix(b, index) {
                    continue;
                }
                match t.get(index) {
                    Some(Equal) => {
                        remember(x);
                        break 'bisect;
                    }
                    Some(order) if order == start => lo = x,
                    Some(_) => hi = x,
                    None => continue,
                }
                continue 'bisect;
            }
            break;
        }
    }
    Ok(true)
}
