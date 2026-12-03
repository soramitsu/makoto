//! Hoist affine slice checks out of scalar loops, including loop-carried reductions.
//! The guard is over immutable inputs. It precedes an otherwise identical loop in
//! which only individually justified bounds checks and additions can be elided.
use makoto_core::*;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) struct RangeChecks {
    pub guard: String,
    pub sites: BTreeSet<Site>,
}

pub(crate) fn immutable_usize(func: &Func, op: &Operand) -> Option<String> {
    match op {
        Operand::Const(c) => {
            let (n, IntTy::Usize) = c.as_int()? else {
                return None;
            };
            Some(format!("UINT64_C({n})"))
        }
        Operand::Copy(id)
            if func
                .params
                .iter()
                .any(|p| p.local == *id && p.mode == ParamMode::Value)
                && func.locals[id.index()].ty == Ty::Int(IntTy::Usize) =>
        {
            Some(format!("v{}", id.0))
        }
        _ => None,
    }
}

pub(crate) fn analyze(
    func: &Func,
    head: &[Stmt],
    cond: &Operand,
    body: &[Stmt],
) -> Option<RangeChecks> {
    if head.len() == 2 {
        return window(func, head, cond, body);
    }
    // Version flat loops only, so nested control flow never multiplies code size.
    if body.iter().any(|s| {
        matches!(
            s.kind,
            StmtKind::While { .. } | StmtKind::If { .. } | StmtKind::Switch { .. }
        )
    }) {
        return None;
    }
    let [test] = head else { return None };
    let StmtKind::Let {
        dst,
        rv:
            Rvalue::Binary {
                op: BinOp::Lt,
                lhs: Operand::Copy(index),
                rhs,
            },
    } = &test.kind
    else {
        return None;
    };
    if cond != &Operand::Copy(*dst)
        || func.locals[index.index()].ty != Ty::Int(IntTy::Usize)
        || func.params.iter().any(|p| p.local == *index)
    {
        return None;
    }
    let end = immutable_usize(func, rhs)?;
    accesses(func, body, *index, &end, None)
}

/// A remaining-length head and a matching final increment establish a
/// complete fixed-width window on every iteration of the guarded loop.
fn window(func: &Func, head: &[Stmt], cond: &Operand, body: &[Stmt]) -> Option<RangeChecks> {
    use Operand::Copy;
    use StmtKind::{Assign, BoundsCheck, Call, Ghost, If, Let, Return};
    let [remaining, test] = head else { return None };
    let Let {
        dst: distance,
        rv:
            Rvalue::Binary {
                op: BinOp::Sub,
                lhs: limit,
                rhs: Copy(index),
            },
    } = &remaining.kind
    else {
        return None;
    };
    let Let {
        dst: active,
        rv:
            Rvalue::Binary {
                op: BinOp::Ge,
                lhs: Copy(d),
                rhs: step,
            },
    } = &test.kind
    else {
        return None;
    };
    let Operand::Const(constant) = step else {
        return None;
    };
    let (width, IntTy::Usize) = constant.as_int()? else {
        return None;
    };
    if *cond != Copy(*active)
        || distance != d
        || width == 0
        || func.params.iter().any(|p| p.local == *index)
    {
        return None;
    }
    let end = immutable_usize(func, limit)?;
    let prefix = crate::parallel_loops::before_increment(body, *index, step)?;
    // Every path that reaches the final increment must preserve the cursor.
    // Limit the transformation to flat work and early returns.
    if !prefix.iter().all(|s| match &s.kind {
        Let { dst, .. } | BoundsCheck { dst, .. } => dst != index,
        Assign { place, .. } => place.local != *index,
        Call { dst, args, .. } => {
            *dst != Some(*index)
                && !args
                    .iter()
                    .any(|arg| matches!(arg, Arg::Mut(p) if p.local == *index))
        }
        If {
            then_block,
            else_block,
            ..
        } => then_block
            .iter()
            .chain(else_block)
            .all(|s| matches!(s.kind, Return { .. } | Ghost(_))),
        Ghost(_) => true,
        _ => false,
    }) {
        return None;
    }
    let mut result = accesses(func, prefix, *index, &end, Some(width))?;
    result.guard = format!("v{} <= {end} && {}", index.0, result.guard);
    result
        .sites
        .extend([remaining.site, body[body.len() - 2].site]);
    Some(result)
}

fn accesses(
    func: &Func,
    body: &[Stmt],
    index: LocalId,
    end: &str,
    width: Option<i128>,
) -> Option<RangeChecks> {
    let mut affine = BTreeMap::new();
    let mut guards = BTreeSet::new();
    let mut sites = BTreeSet::new();
    for stmt in body {
        match &stmt.kind {
            StmtKind::Let { dst, rv } => {
                if *dst == index {
                    break;
                }
                affine.remove(dst);
                if let Rvalue::Binary {
                    op: BinOp::Add,
                    lhs,
                    rhs,
                } = rv
                {
                    let offset = if *lhs == Operand::Copy(index) {
                        Some(rhs)
                    } else if *rhs == Operand::Copy(index) {
                        Some(lhs)
                    } else {
                        None
                    };
                    if let Some((op, text)) =
                        offset.and_then(|op| Some((op, immutable_usize(func, op)?)))
                    {
                        let in_window = matches!((width, op), (Some(w), Operand::Const(c))
                            if c.as_int().is_some_and(|(n, _)| n < w));
                        affine.insert(*dst, (text, stmt.site, in_window));
                    }
                }
            }
            StmtKind::BoundsCheck {
                dst,
                index: Operand::Copy(subscript),
                place,
            } => {
                // Only whole parameter slices have the length represented here.
                let len = format!("v{}->len", place.local.0);
                if place.proj.is_empty()
                    && matches!(&func.locals[place.local.index()].ty, Ty::Slice(_))
                    && func.params.iter().any(|p| {
                        p.local == place.local
                            && matches!(p.mode, ParamMode::Ref | ParamMode::RefMut)
                    })
                {
                    if *subscript == index {
                        guards.insert(format!("{end} <= {len}"));
                        sites.insert(stmt.site);
                    } else if let Some((offset, add, in_window)) = affine.get(subscript) {
                        if *in_window {
                            guards.insert(format!("{end} <= {len}"));
                        } else {
                            guards.insert(format!(
                                "({offset} <= {len} && {end} <= {len} - {offset})"
                            ));
                        }
                        sites.extend([*add, stmt.site]);
                    }
                }
                if *dst == index {
                    break;
                }
                affine.remove(dst);
            }
            StmtKind::Assign { place, .. } if place.proj.is_empty() => {
                if place.local == index {
                    break;
                }
                affine.remove(&place.local);
            }
            StmtKind::Assign { .. } | StmtKind::Ghost(_) => {}
            // Further statements can change the induction variable. Earlier
            // sites retain the fact from the original head in every iteration.
            _ => break,
        }
    }
    (!sites.is_empty()).then(|| RangeChecks {
        guard: guards.into_iter().collect::<Vec<_>>().join(" && "),
        sites,
    })
}
