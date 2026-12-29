//! Local checks use only teacher answers and disagreement with the initial
//! expression. A proposed correction still has to fit the entire cache.
use super::{explore, probes, program::integer, Op, Program, Step};
use makoto_core::BinOp;

#[derive(Clone, Copy)]
pub(super) enum Repair {
    Points(usize),
    Range(Interval),
}

/// Keep only the distinct records needed for neighborhood checks. The
/// fifth rules out point repair. The full label cache survives for refits.
#[derive(Default)]
pub(super) struct Hits {
    pub(super) points: Vec<Vec<u64>>,
    first_label: u64,
}

impl Hits {
    pub(super) fn record(&mut self, row: &[u64], label: u64) {
        if self.points.is_empty() {
            self.first_label = label;
        }
        if self.can_isolate() && !self.points.iter().any(|p| p == row) {
            self.points.push(row.to_vec());
        }
    }

    pub(super) fn can_isolate(&self) -> bool {
        self.points.len() <= 4
    }
}

#[derive(Clone, Copy)]
pub(super) struct Interval {
    axis: usize,
    lo: u64,
    hi: u64,
    label: u64,
}

type Visitor<'a> = &'a mut dyn FnMut(&[u64]) -> Result<(u64, bool), String>;

pub(super) fn probe(
    widths: &[u32],
    rows: &[Vec<u64>],
    mut hits: Hits,
    shifts: &mut Vec<u32>,
    remaining: impl Fn() -> usize,
    mut visit: impl FnMut(&[u64]) -> Result<(u64, bool), String>,
) -> Result<Option<Repair>, String> {
    if hits.points.is_empty() {
        explore::explore(widths, rows, remaining(), |r, shift| {
            let (y, wrong) = visit(r)?;
            if wrong {
                hits.record(r, y);
                if let Some(k) = shift {
                    if !shifts.contains(&k) {
                        shifts.push(k);
                    }
                }
            }
            Ok(wrong)
        })?;
    }
    let Some(point) = hits.points.first() else {
        return Ok(None);
    };
    if widths.contains(&1) || widths.len() > 6 {
        return Ok(None);
    }
    let label = hits.first_label;
    for (axis, &w) in widths.iter().enumerate() {
        // Eight context checks, at most two 64-step bisections with
        // endpoint tests, then five checks per context.
        if remaining() < 8 + 2 * (1 + w as usize) + 5 * 8 {
            break;
        }
        if let Some((lo, hi)) = interval(point, label, axis, w, rows, &mut visit)? {
            // A one-word singleton cannot account for additional hits.
            if lo == hi && hits.points.iter().any(|row| row[axis] != lo) {
                continue;
            }
            return Ok(Some(Repair::Range(Interval {
                axis,
                lo,
                hi,
                label,
            })));
        }
    }
    let isolated = probes::isolated(widths, &hits.points, remaining(), |r| Ok(visit(r)?.1))?;
    Ok(isolated.then_some(Repair::Points(hits.points.len())))
}

// Keep one endpoint known to be inside. The other endpoint can lie on
// either side. Both endpoints may be full-width unsigned integers.
fn edge(
    mut inside: u64,
    mut outside: u64,
    mut matches: impl FnMut(u64) -> Result<bool, String>,
) -> Result<u64, String> {
    if matches(outside)? {
        return Ok(outside);
    }
    while inside.abs_diff(outside) > 1 {
        let mid = inside.min(outside) + inside.abs_diff(outside) / 2;
        if matches(mid)? {
            inside = mid;
        } else {
            outside = mid;
        }
    }
    Ok(inside)
}

fn interval(
    point: &[u64],
    label: u64,
    axis: usize,
    width: u32,
    rows: &[Vec<u64>],
    visit: Visitor<'_>,
) -> Result<Option<(u64, u64)>, String> {
    // Reject a joint condition that stops working when the other fields
    // change. Never infer a multi-field range from just one context.
    let mut contexts = vec![point.to_vec()];
    for base in rows.iter().take(8) {
        let mut r = base.clone();
        r[axis] = point[axis];
        if !contexts.contains(&r) {
            if visit(&r)? != (label, true) {
                return Ok(None);
            }
            contexts.push(r);
            if contexts.len() == 8 {
                break;
            }
        }
    }
    if contexts.len() == 1 && point.len() > 1 {
        return Ok(None);
    }

    let max = u64::MAX >> (64 - width);
    let mut probe = point.to_vec();
    let mut matches = |x| {
        probe[axis] = x;
        Ok(visit(&probe)? == (label, true))
    };
    let lo = edge(point[axis], 0, &mut matches)?;
    let hi = edge(point[axis], max, matches)?;
    // Bisection proposes a range, it doesn't prove monotonicity. Check
    // both transitions and an interior sample across the other fields.
    for mut row in contexts {
        for x in [lo, lo + (hi - lo) / 2, hi] {
            row[axis] = x;
            if visit(&row)?.0 != label {
                return Ok(None);
            }
        }
        for x in [lo.checked_sub(1), hi.checked_add(1).filter(|&v| v <= max)]
            .into_iter()
            .flatten()
        {
            row[axis] = x;
            if visit(&row)?.1 {
                return Ok(None);
            }
        }
    }
    Ok(Some((lo, hi)))
}

impl Interval {
    pub(super) fn append(self, model: &mut Program, widths: &[u32], output: u32) {
        let Self {
            axis,
            lo,
            hi,
            label,
        } = self;
        let w = widths[axis];
        let ty = integer(w).unwrap();
        let base = model.code.len() - 1;
        let mut push = |op, width, args| {
            model.code.push(Step { op, width, args });
            model.code.len() - 1
        };
        let field = push(Op::Field(axis), w, vec![]);
        let mut test = |op, value| {
            let bound = push(Op::Literal(value), w, vec![]);
            push(Op::Binary(op, ty), 1, vec![field, bound])
        };
        let guard = if lo == hi {
            test(BinOp::Eq, lo)
        } else if lo == 0 {
            test(BinOp::Le, hi)
        } else if hi == u64::MAX >> (64 - w) {
            test(BinOp::Ge, lo)
        } else {
            let lower = test(BinOp::Ge, lo);
            let upper = test(BinOp::Le, hi);
            let no = push(Op::Literal(0), 1, vec![]);
            push(Op::If, 1, vec![lower, upper, no])
        };
        let yes = push(Op::Literal(label), output, vec![]);
        push(Op::If, output, vec![guard, yes, base]);
    }
}

// A shift probe supplies a distance, but the direction, affected fields
// and output are hypotheses. Require multiple independent source values
// and confirm the whole conditional, including its fallback, on all rows.
pub(super) fn shifted(
    model: &mut Program,
    widths: &[u32],
    output: u32,
    shifts: &[u32],
    misses: &[(&Vec<u64>, &u64)],
    agrees: impl Fn(&Program) -> bool,
) -> bool {
    if misses.len() < 3 || widths.len() > 6 || widths.contains(&1) {
        return false;
    }
    let base = model.code.len() - 1;
    for &k in shifts {
        for (i, &w) in widths.iter().enumerate() {
            if k >= w {
                continue;
            }
            let mut sources = Vec::new();
            for (r, _) in misses {
                if !sources.contains(&r[i]) {
                    sources.push(r[i]);
                    if sources.len() == 3 {
                        break;
                    }
                }
            }
            if sources.len() < 3 {
                continue;
            }
            for (j, &other) in widths.iter().enumerate() {
                if i == j || w != other {
                    continue;
                }
                for op in [BinOp::Shr, BinOp::ShlWrap] {
                    if !misses.iter().all(|(r, _)| {
                        let shifted = if op == BinOp::Shr {
                            r[i] >> k
                        } else {
                            (r[i] << k) & (u64::MAX >> (64 - w))
                        };
                        shifted == r[j]
                    }) {
                        continue;
                    }
                    let answer = if output == w && misses.iter().all(|(r, y)| r[j] == **y) {
                        Op::Field(j)
                    } else if output == w && misses.iter().all(|(r, y)| r[i] == **y) {
                        Op::Field(i)
                    } else if misses.iter().all(|(_, y)| *y == misses[0].1) {
                        Op::Literal(*misses[0].1)
                    } else {
                        continue;
                    };
                    let ty = integer(w).unwrap();
                    let mut push = |op, width, args| {
                        model.code.push(Step { op, width, args });
                        model.code.len() - 1
                    };
                    let x = push(Op::Field(i), w, vec![]);
                    let distance = push(Op::Literal(k.into()), 32, vec![]);
                    let value = push(Op::Binary(op, ty), w, vec![x, distance]);
                    let y = push(Op::Field(j), w, vec![]);
                    let guard = push(Op::Binary(BinOp::Eq, ty), 1, vec![value, y]);
                    let yes = match answer {
                        Op::Field(a) => {
                            if a == i {
                                x
                            } else {
                                y
                            }
                        }
                        _ => push(answer, output, vec![]),
                    };
                    push(Op::If, output, vec![guard, yes, base]);
                    if agrees(model) {
                        return true;
                    }
                    model.code.truncate(base + 1);
                }
            }
        }
    }
    false
}
