//! Hoist affine slice and fixed-array checks out of scalar loops, including reductions.
//! Entry guards establish bounds for individual subscript and arithmetic sites.
use makoto_core::*;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) struct RangeChecks {
    pub guard: Option<String>,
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

/// Used only for an operand read by the first statement of the loop head.
/// Validation requires that read to be initialized on entry. An owned immutable
/// usize cannot be assigned or borrowed mutably while the guarded loop runs.
fn head_limit(func: &Func, value: &Operand) -> Option<String> {
    if let Operand::Copy(id) = value {
        let slot = func.locals.get(id.index())?;
        if id.index() >= func.params.len() && !slot.mutable && slot.ty == Ty::Int(IntTy::Usize) {
            return Some(format!("v{}", id.0));
        }
    }
    immutable_usize(func, value)
}

pub(crate) fn analyze(
    func: &Func,
    head: &[Stmt],
    cond: &Operand,
    body: &[Stmt],
) -> Option<RangeChecks> {
    let (test, setup) = head.split_last()?;
    let StmtKind::Let {
        dst,
        rv:
            Rvalue::Binary {
                op: order @ (BinOp::Lt | BinOp::Gt),
                lhs: Operand::Copy(index),
                rhs,
            },
    } = &test.kind
    else {
        return window(func, head, cond, body);
    };
    if body
        .iter()
        .any(|s| matches!(s.kind, StmtKind::While { .. }))
    {
        return None;
    }
    if cond != &Operand::Copy(*dst)
        || func.locals[index.index()].ty != Ty::Int(IntTy::Usize)
        || func.params.iter().any(|p| p.local == *index)
    {
        return None;
    }
    let branched = |s: &Stmt| matches!(s.kind, StmtKind::If { .. } | StmtKind::Switch { .. });
    if *order == BinOp::Gt {
        if !setup.is_empty() || body.iter().any(branched) {
            return None;
        }
        let one = Operand::Const(ConstVal::int(1, IntTy::Usize));
        let (work, decrement) = crate::parallel_loops::after_decrement(body, *index, &one)?;
        // The unsigned head guarantees a positive cursor. Each new index is
        // strictly below the initial cursor if the rest of the body preserves it.
        if !preserves_cursor(work, *index) {
            return None;
        }
        let mut result = accesses(
            func,
            [work],
            *index,
            &format!("v{}", index.0),
            None,
            None,
            false,
        )?;
        result.sites.insert(decrement);
        return Some(result);
    }
    let (end, extent) = match setup {
        [] => (head_limit(func, rhs)?, None),
        [
            Stmt {
                kind:
                    StmtKind::Let {
                        dst: limit,
                        rv: Rvalue::Len(place),
                    },
                ..
            },
        ] if *rhs == Operand::Copy(*limit) => {
            (sequence_length(func, place, true)?, Some(place.local))
        }
        _ => return None,
    };
    if body.iter().any(branched) {
        let one = Operand::Const(ConstVal::int(1, IntTy::Usize));
        let prefix = crate::parallel_loops::before_increment(body, *index, &one)?;
        // The specialized scan already guards its bulk loads and runs the scalar
        // tail. Cloning it under another loop guard duplicates the entire scanner.
        if crate::emit::is_grouped_count(func, head, cond, body)
            || crate::byte_scan::recognize(func, head, cond, body).is_some()
        {
            return None;
        }
        let blocks = branch_segments(prefix, *index)?;
        let mut result = accesses(func, blocks, *index, &end, extent, None, false)?;
        // The head proves i < end; the work on every path preserves i.
        result.sites.insert(body[body.len() - 2].site);
        return Some(result);
    }
    // Only version straight-line array loops long enough for a complete
    // 128-element group and the scalar tail. Leave short fixed bounds alone.
    let arrays = match rhs {
        Operand::Const(c) => c.as_int().is_some_and(|(n, _)| n > 128),
        Operand::Copy(_) => true,
        Operand::Move(_) => false,
    };
    accesses(func, [body], *index, &end, extent, None, arrays)
}

/// Partition a bounded single-level decision tree into straight-line segments.
/// Each arm is analyzed under the original head fact. Starting a new segment
/// drops all affine temporaries, including any overwritten on another path or
/// through a call. A return ends its path before the increment. Exclude nested
/// loops so versioning cannot duplicate a guarded loop or specialized byte scan.
fn branch_segments(body: &[Stmt], index: LocalId) -> Option<impl Iterator<Item = &[Stmt]>> {
    const MAX_STATEMENTS: usize = 80;
    let flat = |s: &Stmt| match &s.kind {
        StmtKind::Let { dst, .. } | StmtKind::BoundsCheck { dst, .. } => *dst != index,
        StmtKind::Assign { place, .. } => place.local != index,
        StmtKind::Call { dst, args, .. } => call_preserves_cursor(*dst, args, index),
        StmtKind::Ghost(_) | StmtKind::Return { .. } => true,
        _ => false,
    };
    let mut remaining = MAX_STATEMENTS.checked_sub(body.len())?;
    let mut segments = Vec::new();
    let mut start = 0;
    for (at, stmt) in body.iter().enumerate() {
        if flat(stmt) {
            continue;
        }
        segments.push(&body[start..at]);
        let mut arm = |block: &'_ [Stmt]| {
            remaining = remaining.checked_sub(1 + block.len())?;
            block.iter().all(flat).then_some(())
        };
        match &stmt.kind {
            StmtKind::If {
                then_block,
                else_block,
                ..
            } => {
                arm(then_block)?;
                arm(else_block)?;
                segments.extend([then_block.as_slice(), else_block.as_slice()]);
            }
            StmtKind::Switch { arms, .. } => {
                for a in arms {
                    if matches!(a.pattern, Pattern::Some(Some(bind)) if bind == index) {
                        return None;
                    }
                    arm(&a.body)?;
                    segments.push(&a.body);
                }
            }
            _ => return None,
        }
        start = at + 1;
    }
    segments.push(&body[start..]);
    // Calls in the outer block and in either arm may change arbitrary
    // mutable arguments. Split at each one so only the head fact survives.
    // A slice loan grants access to elements, never its descriptor.
    Some(
        segments
            .into_iter()
            .flat_map(|block| block.split(|stmt| matches!(stmt.kind, StmtKind::Call { .. }))),
    )
}

fn call_preserves_cursor(dst: Option<LocalId>, args: &[Arg], index: LocalId) -> bool {
    dst != Some(index)
        && !args
            .iter()
            .any(|arg| matches!(arg, Arg::Mut(p) if p.local == index))
}

/// A remaining-length head and a matching final increment establish a
/// complete fixed-width window on every iteration of the guarded loop.
fn window(func: &Func, head: &[Stmt], cond: &Operand, body: &[Stmt]) -> Option<RangeChecks> {
    use Operand::Copy;
    use StmtKind::Let;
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
    let end = head_limit(func, limit)?;
    let prefix = crate::parallel_loops::before_increment(body, *index, step)?;
    if !preserves_cursor(prefix, *index) {
        return None;
    }
    let mut result = accesses(func, [prefix], *index, &end, None, Some(width), false)?;
    result.guard = Some(format!("v{} <= {end} && {}", index.0, result.guard?));
    result
        .sites
        .extend([remaining.site, body[body.len() - 2].site]);
    Some(result)
}

/// Every path that continues the loop must preserve the cursor. Allow flat
/// work and the early-return branches already supported by window traversal.
fn preserves_cursor(body: &[Stmt], index: LocalId) -> bool {
    use StmtKind::{Assign, BoundsCheck, Call, Ghost, If, Let, Return};
    body.iter().all(|s| match &s.kind {
        Let { dst, .. } | BoundsCheck { dst, .. } => *dst != index,
        Assign { place, .. } => place.local != index,
        Call { dst, args, .. } => call_preserves_cursor(*dst, args, index),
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
    })
}

/// Array extents come from the type. Only whole borrowed slice parameters
/// have a stable descriptor. A projected field can have a different extent.
fn sequence_length(func: &Func, place: &Place, arrays: bool) -> Option<String> {
    if !place.proj.is_empty() {
        return None;
    }
    let id = place.local.index();
    match func.locals.get(id)?.ty {
        Ty::Array(_, n) if arrays && n > 128 => Some(format!("UINT64_C({n})")),
        Ty::Slice(_)
            if matches!(
                func.params.get(id)?.mode,
                ParamMode::Ref | ParamMode::RefMut
            ) =>
        {
            Some(format!("v{}->len", place.local.0))
        }
        _ => None,
    }
}

fn accesses<'a>(
    func: &Func,
    blocks: impl IntoIterator<Item = &'a [Stmt]>,
    index: LocalId,
    end: &str,
    extent: Option<LocalId>,
    width: Option<i128>,
    arrays: bool,
) -> Option<RangeChecks> {
    let mut guards = BTreeSet::new();
    let mut sites = BTreeSet::new();
    for block in blocks {
        let mut affine = BTreeMap::new();
        for stmt in block {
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
                    if let Some(len) = sequence_length(func, place, arrays) {
                        if *subscript == index {
                            if extent != Some(place.local) && end != len {
                                guards.insert(format!("{end} <= {len}"));
                            }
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
    }
    (!sites.is_empty()).then(|| RangeChecks {
        guard: (!guards.is_empty()).then(|| guards.into_iter().collect::<Vec<_>>().join(" && ")),
        sites,
    })
}
