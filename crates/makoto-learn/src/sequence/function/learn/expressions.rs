//! Prefer rules supported by distinct terminal states. Propose parameters
//! from complete observations, then check the rule on *every* observation,
//! including continuations of trajectories truncated by their caller.
use super::{Channel, Enc, Feature, Function, Sample, Test, MAX_OUTPUTS, MAX_WIDTH};
use Function::{Branch, Leaf};

fn either(first: Test, rest: Function) -> Function {
    Branch {
        test: first,
        yes: Box::new(Leaf(true)),
        no: Box::new(rest),
    }
}

pub(super) fn fit(data: &[Sample], w: usize, c: usize) -> Option<Function> {
    let mut stops: Vec<_> = data.iter().filter(|s| s.stop).collect();
    if stops.len() < 3 || stops.len() == data.len() {
        return None;
    }
    stops.sort_unstable_by_key(|s| (s.x, s.row, s.i));
    stops.dedup_by_key(|s| (s.x, s.row, s.i));
    if stops.len() < 3 {
        return None;
    }
    let exact = |rule: &Function| {
        data.iter()
            .all(|s| rule.fires(&s.row[..c], &s.x[..w], s.i) == s.stop)
    };
    if let Some(test) = deadline(&stops, w, c) {
        let p = either(test, Leaf(false));
        if exact(&p) {
            return Some(p);
        }
    }

    // Current bytes win ties with their encoder projections for byte
    // tests. For deadlines the encoder columns come first instead.
    let mut candidates = Vec::new();
    for feature in (0..c).map(Channel).chain((0..w).map(Enc)) {
        periods(data, feature, &mut candidates);
    }
    candidates.sort_by_key(|&(hits, m, _)| (std::cmp::Reverse(hits), m));
    // Bound the extra work on large or ambiguous samples. The unrestricted
    // learner can still represent consistent inputs with its exact table.
    for (_, _, test) in candidates.into_iter().take(32) {
        let other: Vec<_> = stops
            .iter()
            .copied()
            .filter(|s| !test.matches(&s.row, &s.x, s.i))
            .collect();
        let tail = if other.is_empty() {
            Leaf(false)
        } else if let Some(end) = deadline(&other, w, c) {
            either(end, Leaf(false))
        } else {
            continue;
        };
        let p = either(test, tail);
        if exact(&p) {
            return Some(p);
        }
    }
    None
}

// Count distinct observed byte values, never repetitions at later steps.
// Three different values in one class require two complete periods. At
// least one negative belongs between them to distinguish a flat range.
fn periods(data: &[Sample], feature: Feature, out: &mut Vec<(usize, u8, Test)>) {
    let mut labels = [0u8; 256];
    for s in data {
        let v = feature.value(&s.row, &s.x, 0);
        labels[v as usize] |= if s.stop { 2 } else { 1 };
    }
    let Some(lo) = labels.iter().position(|&x| x == 2) else {
        return;
    };
    let hi = labels.iter().rposition(|&x| x == 2).unwrap();
    for m in 2..=(hi - lo) / 2 {
        for r in 0..m {
            let mut count = 0;
            let mut first = 256;
            let mut last = 0;
            for i in (r..256).step_by(m) {
                if labels[i] & 1 != 0 {
                    count = 0;
                    break;
                }
                if labels[i] == 2 {
                    count += 1;
                    first = first.min(i);
                    last = i;
                }
            }
            if count >= 3 && labels[first..=last].iter().any(|v| v & 1 != 0) {
                out.push((
                    count,
                    m as u8,
                    Test::Modulo {
                        feature,
                        modulus: m as u8,
                        remainder: r as u8,
                    },
                ));
            }
        }
    }
}

// Intercept, context bytes, row bytes and the observed full position.
const N: usize = 1 + MAX_WIDTH + MAX_OUTPUTS;
type Equation = [i128; N + 1];

// Keep the equation primitive after each elimination to avoid needless
// intermediate growth. Reject arithmetic overflow instead of rounding.
fn reduce(row: &mut [i128]) -> Option<()> {
    let mut gcd = 0i128;
    for &v in row.iter() {
        let mut b = v.checked_abs()?;
        while b != 0 {
            (gcd, b) = (b, gcd % b);
        }
        if gcd == 1 {
            return Some(());
        }
    }
    if gcd > 1 {
        for v in row {
            *v /= gcd;
        }
    }
    Some(())
}

fn deadline(data: &[&Sample], w: usize, c: usize) -> Option<Test> {
    if data.len() < 3 {
        return None;
    }
    let cols = w + c + 1;
    let mut basis: [Option<Equation>; N] = [None; N];
    for s in data {
        let mut a = [0; N + 1];
        a[0] = 1;
        for (slot, &v) in a[1..cols]
            .iter_mut()
            .zip(s.x[..w].iter().chain(&s.row[..c]))
        {
            *slot = i128::from(v);
        }
        a[cols] = s.i as i128;
        for j in 0..cols {
            if a[j] == 0 {
                continue;
            }
            let Some(b) = basis[j] else {
                basis[j] = Some(a);
                break;
            };
            let (u, v) = (a[j], b[j]);
            for k in j..=cols {
                a[k] = a[k].checked_mul(v)?.checked_sub(b[k].checked_mul(u)?)?;
            }
            reduce(&mut a[j + 1..=cols])?;
        }
        if a[..cols].iter().all(|&v| v == 0) && a[cols] != 0 {
            return None;
        }
    }
    let mut coefficients = [0i128; N];
    for j in (0..cols).rev() {
        // Dependent features stay at zero. In particular, the current
        // row may be identical to the context throughout a rollout.
        let Some(a) = basis[j] else {
            continue;
        };
        let mut rhs = a[cols];
        for k in j + 1..cols {
            rhs = rhs.checked_sub(a[k].checked_mul(coefficients[k])?)?;
        }
        if rhs.checked_rem(a[j])? != 0 {
            return None;
        }
        coefficients[j] = rhs.checked_div(a[j])?;
    }
    let offset = usize::try_from(coefficients[0]).ok()?;
    let mut context = [0; MAX_WIDTH];
    let mut row = [0; MAX_OUTPUTS];
    for (v, &k) in context[..w]
        .iter_mut()
        .chain(&mut row[..c])
        .zip(&coefficients[1..cols])
    {
        *v = u8::try_from(k).ok()?;
    }
    let active = coefficients[1..cols].iter().filter(|&&k| k != 0).count();
    if active == 0 {
        return None;
    }
    // Require a distinct supporting observation beyond the minimum to
    // interpolate the coefficients, ignoring unused nuisance features.
    let mut witnesses = Vec::new();
    for s in data {
        let mut projection = [0u8; N];
        for (j, &v) in s.x[..w].iter().chain(&s.row[..c]).enumerate() {
            if coefficients[j + 1] != 0 {
                projection[j] = v;
            }
        }
        if !witnesses.contains(&projection) {
            witnesses.push(projection);
        }
        if witnesses.len() >= active + 2 {
            break;
        }
    }
    if witnesses.len() < active + 2 {
        return None;
    }
    let t = if active == 1 && coefficients[1..cols].contains(&1) {
        let j = coefficients[1..cols].iter().position(|&v| v == 1)?;
        let base = Some(if j < w { Enc(j) } else { Channel(j - w) });
        Test::AtLeast { base, offset }
    } else {
        Test::Deadline {
            context,
            row,
            offset,
        }
    };
    t.valid(w, c).then_some(t)
}
