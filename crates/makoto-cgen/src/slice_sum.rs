//! Sum unsigned slice or array elements in bounded groups before a scalar remainder.
use super::Function;
use crate::{GenResult, Mode};
use makoto_base::Span;
use makoto_core::*;
use std::collections::BTreeSet;

struct Reduction<'a> {
    index: LocalId,
    end: &'a Operand,
    length: Option<&'a Place>,
    total: LocalId,
    data: &'a Place,
    input: IntTy,
    checked_add: bool,
}

fn recognize<'a>(
    f: &Func,
    head: &'a [Stmt],
    cond: &Operand,
    body: &'a [Stmt],
    in_range: &BTreeSet<Site>,
) -> Option<Reduction<'a>> {
    use Operand::Copy;
    use StmtKind::{Assign, BoundsCheck, Let};
    let (test, setup) = head.split_last()?;
    let Let {
        dst: active,
        rv:
            Rvalue::Binary {
                op: BinOp::Lt,
                lhs: Copy(index),
                rhs: end,
            },
    } = &test.kind
    else {
        return None;
    };
    if cond != &Copy(*active) || f.locals[index.index()].ty != Ty::Int(IntTy::Usize) {
        return None;
    }
    let work = crate::parallel_loops::before_increment(
        body,
        *index,
        &Operand::Const(ConstVal::int(1, IntTy::Usize)),
    )?;
    let [reads @ .., add, assign] = work else {
        return None;
    };
    let Assign {
        place: total_place,
        src: Copy(result),
    } = &assign.kind
    else {
        return None;
    };
    let total = total_place.local;
    let Ty::Int(target @ (IntTy::Usize | IntTy::U64)) = f.locals[total.index()].ty else {
        return None;
    };
    let Let {
        dst,
        rv:
            Rvalue::Binary {
                op: op @ (BinOp::Add | BinOp::AddWrap),
                lhs: Copy(lhs),
                rhs: Copy(rhs),
            },
    } = &add.kind
    else {
        return None;
    };
    if dst != result
        || !total_place.proj.is_empty()
        || total == *index
        || f.params
            .iter()
            .any(|p| p.local == total || p.local == *index)
    {
        return None;
    }

    let mut data = None;
    let mut subscript = None;
    let mut element = None;
    let mut widened = None;
    let mut old = total;
    for s in reads {
        match &s.kind {
            BoundsCheck {
                dst,
                place,
                index: Copy(at),
            } if at == index
                && place.proj.is_empty()
                && data.is_none()
                && in_range.contains(&s.site) =>
            {
                data = Some(place);
                subscript = Some(*dst);
            }
            Let {
                dst,
                rv: Rvalue::Load(p),
            } if p == total_place && old == total => old = *dst,
            Let {
                dst,
                rv: Rvalue::Load(p),
            } if data.is_some_and(|a| a.local == p.local)
                && subscript.is_some_and(|id| p.proj == [Proj::Index(id)])
                && element.is_none() =>
            {
                element = Some(*dst)
            }
            Let {
                dst,
                rv: Rvalue::Cast {
                    arg: Copy(v), to, ..
                },
            } if Some(*v) == element && *to == target && widened.is_none() => widened = Some(*dst),
            Let {
                dst,
                rv: Rvalue::Use(Copy(v)),
            } if Some(*v) == element => element = Some(*dst),
            Let {
                dst,
                rv: Rvalue::Use(Copy(v)),
            } if Some(*v) == widened => widened = Some(*dst),
            _ => return None,
        }
    }
    if !((*lhs == old && Some(*rhs) == widened) || (*rhs == old && Some(*lhs) == widened)) {
        return None;
    }
    let data = data?;
    let (Ty::Slice(t) | Ty::Array(t, 1..)) = &f.locals[data.local.index()].ty else {
        return None;
    };
    let Ty::Int(input @ (IntTy::U8 | IntTy::U16 | IntTy::U32)) = **t else {
        return None;
    };

    // All source operands survive each omitted iteration. Also reject reused
    // temporaries in hand-built Core, which could otherwise clobber a read.
    let mut writes = BTreeSet::from([total, *index]);
    for stmt in head.iter().chain(body) {
        if let Let { dst, .. } | BoundsCheck { dst, .. } = stmt.kind {
            if f.locals[dst.index()].mutable
                || f.params.iter().any(|p| p.local == dst)
                || !writes.insert(dst)
            {
                return None;
            }
        }
    }
    if writes.contains(&data.local) {
        return None;
    }
    let length = match setup {
        [] if matches!(end, Operand::Const(_))
            || matches!(end, Copy(id) if !writes.contains(id)) =>
        {
            None
        }
        [
            Stmt {
                kind:
                    Let {
                        dst,
                        rv: Rvalue::Len(p),
                    },
                ..
            },
        ] if end == &Copy(*dst) && p.proj.is_empty() && !writes.contains(&p.local) => Some(p),
        _ => return None,
    };
    Some(Reduction {
        index: *index,
        end,
        length,
        total,
        data,
        input,
        checked_add: *op == BinOp::Add,
    })
}

impl Function<'_, '_> {
    pub(super) fn sum_slice_groups(
        &mut self,
        head: &[Stmt],
        cond: &Operand,
        body: &[Stmt],
        span: Span,
    ) -> GenResult<()> {
        // Only enter the loop version whose bounds site the existing hoister
        // has justified. An invalid input still takes the original scalar path.
        if self.in_range.is_empty() {
            return Ok(());
        }
        let Some(plan) = recognize(self.func, head, cond, body, &self.in_range) else {
            return Ok(());
        };
        let check = plan.checked_add && self.mode == Mode::Checked;
        let widths: &[u16] = match (plan.input, check) {
            (IntTy::U32, false) => return Ok(()),
            (IntTy::U32, true) => &[32],
            (_, true) => &[128, 16],
            (_, false) => &[128],
        };
        let i = self.slot(plan.index, span)?.1;
        let total = self.slot(plan.total, span)?.1;
        let data = self.place(plan.data, span)?.1;
        let end = match plan.length {
            Some(p) => self.length(p, span)?.0,
            None => self.operand(plan.end, span)?.1,
        };
        // Up to 128 elements fit into a partial sum twice the element width.
        // The final scalar iteration refreshes all observable temporary slots.
        let bits = 2 * plan.input.bits();
        self.out.begin(&format!("if ({i} < {end})"));
        for width in widths {
            self.out.begin(&format!("while ({end} - {i} > {width})"));
            self.out.line(format!("uint{bits}_t partial_sum = 0;"));
            self.out.line(format!(
                "for (unsigned k = 0; k < {width}; ++k) partial_sum += {data}.data[{i} + k];"
            ));
            if check {
                // Nonnegative inputs make overflow monotone. Replay an
                // overflowing group from its original cursor to fault in order.
                self.out
                    .line(format!("if (partial_sum > UINT64_MAX - {total}) break;"));
            }
            self.out.line(format!("{total} += partial_sum;"));
            self.out.line(format!("{i} += {width};"));
            self.out.end();
        }
        self.out.end();
        Ok(())
    }
}
