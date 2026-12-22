//! Proof hints for comparisons with different loop boundaries. These
//! guesses are never semantic shortcuts. Expansion leaves a residual loop,
//! and grouping must prove the actual steps, including the trailing guard.
use super::{emit::Cut, layout::Layout};
use crate::{BinOp, LocalId, Operand, Rvalue, Stmt, StmtKind};

#[derive(Default, PartialEq)]
pub(super) struct Hint {
    fuel: Option<usize>,
    width: usize,
    prefix: usize,
    descendants: usize,
}

impl Hint {
    pub(super) fn infer(
        lp: &Layout,
        before: &[Stmt],
        head: &[Stmt],
        body: &[Stmt],
        descendants: usize,
    ) -> Self {
        let mut hint = Self {
            width: 1,
            descendants,
            ..Default::default()
        };
        for stmt in head.iter().rev() {
            let StmtKind::Let {
                rv: Rvalue::Binary { op, lhs, rhs },
                ..
            } = &stmt.kind
            else {
                continue;
            };
            if !op.is_comparison() {
                continue;
            }
            let (v, bound, rev) = match (lhs, rhs) {
                (Operand::Copy(v), b) if lp.carried.contains(v) => (*v, b, false),
                (b, Operand::Copy(v)) if lp.carried.contains(v) => (*v, b, true),
                _ => continue,
            };
            let initial = before.iter().rev().find_map(|s| match &s.kind {
                StmtKind::Let {
                    dst,
                    rv: Rvalue::Use(x),
                } if *dst == v => literal(x),
                _ => None,
            });
            let down = matches!(op, BinOp::Gt | BinOp::Ge) != rev;
            // Prefer induction for large or symbolic counts. Include a final
            // guard, and one additional visit for inclusive comparisons.
            let upper = if down { initial } else { literal(bound) };
            hint.fuel = upper
                .and_then(|n| n.checked_add(1 + usize::from(matches!(op, BinOp::Le | BinOp::Ge))))
                .filter(|n| *n <= 4096);
            hint.width = updates(body, v).max(1);
            hint.prefix = updates(before, v);
            break;
        }
        hint
    }
}

fn literal(x: &Operand) -> Option<usize> {
    let Operand::Const(c) = x else { return None };
    c.as_int()?.0.try_into().ok()
}

// Count writes to the ranking slot outside of nested loops. An inaccurate
// count can only leave an unproved Lean goal.
fn updates(stmts: &[Stmt], id: LocalId) -> usize {
    let mut blocks = vec![stmts];
    let mut count = 0;
    while let Some(block) = blocks.pop() {
        for (index, stmt) in block.iter().enumerate() {
            match &stmt.kind {
                StmtKind::Assign { place, src } if place.local == id => {
                    let delta = match (&block[..index].last().map(|s| &s.kind), src) {
                        (
                            Some(StmtKind::Let {
                                dst,
                                rv:
                                    Rvalue::Binary {
                                        op:
                                            BinOp::Add | BinOp::Sub | BinOp::AddWrap | BinOp::SubWrap,
                                        rhs,
                                        ..
                                    },
                            }),
                            Operand::Copy(temp),
                        ) if *dst == *temp => literal(rhs),
                        _ => None,
                    };
                    count += delta.filter(|d| *d <= 4096).unwrap_or(1);
                }
                StmtKind::If {
                    then_block,
                    else_block,
                    ..
                } => blocks.extend([then_block.as_slice(), else_block.as_slice()]),
                StmtKind::Switch { arms, .. } => {
                    blocks.extend(arms.iter().map(|a| a.body.as_slice()))
                }
                _ => (),
            }
        }
    }
    count
}

#[derive(Clone, Copy, Default)]
pub(super) struct Group {
    pub(super) extra: [usize; 2],
    pub(super) prefix: [usize; 2],
}

impl Group {
    pub(super) fn changed(self) -> bool {
        self.extra != [0; 2] || self.prefix != [0; 2]
    }
    fn between(a: &Hint, b: &Hint) -> Self {
        let (mut x, mut y) = (a.width, b.width);
        while y != 0 {
            (x, y) = (y, x % y);
        }
        Self {
            extra: [b.width / x - 1, a.width / x - 1],
            prefix: [
                b.prefix.saturating_sub(a.prefix),
                a.prefix.saturating_sub(b.prefix),
            ],
        }
    }
}

pub(super) enum Action {
    Expand(char, usize, usize),
    Pair(usize, usize, Group),
}

// Postorder in each body guarantees that a parent can only refer to
// definitions and checked normalization lemmas already in scope.
pub(super) fn plan(left: &[Cut], right: &[Cut], traced: bool) -> Option<Vec<Action>> {
    if traced
        && left
            .iter()
            .map(|c| &c.hint)
            .eq(right.iter().map(|c| &c.hint))
    {
        return None;
    }
    let mut result = vec![];
    let mut i = 0;
    let mut j = 0;
    let mut changed = false;
    while i < left.len() || j < right.len() {
        if traced {
            if let Some(n) = left.get(i).and_then(|c| c.hint.fuel) {
                result.push(Action::Expand('L', i, n));
                i += 1;
                changed = true;
                continue;
            }
            if let Some(n) = right.get(j).and_then(|c| c.hint.fuel) {
                result.push(Action::Expand('R', j, n));
                j += 1;
                changed = true;
                continue;
            }
        }
        let (l, r) = (left.get(i)?, right.get(j)?);
        let group = if traced {
            Group::between(&l.hint, &r.hint)
        } else {
            Group::default()
        };
        changed |= group.changed();
        result.push(Action::Pair(i, j, group));
        i += 1;
        j += 1;
    }
    (!traced || changed).then_some(result)
}
