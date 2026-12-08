//! Count integer predicates over in-bounds runs with enough room in the counter.
use super::Function;
use crate::GenResult;
use makoto_base::Span;
use makoto_core::*;
use std::collections::BTreeSet;

struct Count<'a> {
    cursor: LocalId,
    end: &'a Operand,
    length: Option<&'a Place>,
    data: &'a Place,
    op: BinOp,
    element: IntTy,
    element_first: bool,
    needle: &'a Operand,
    counter: LocalId,
    before: Option<LocalId>,
    after: LocalId,
    width: IntTy,
}

/// The branch contains only an increment of one integer local. Keep its
/// temporary results too: hand-written Core may use them after the loop.
fn increment(f: &Func, branch: &[Stmt]) -> Option<(LocalId, Option<LocalId>, LocalId, IntTy)> {
    let [prefix @ .., add, store] = branch else {
        return None;
    };
    let StmtKind::Assign {
        place,
        src: Operand::Copy(result),
    } = &store.kind
    else {
        return None;
    };
    let StmtKind::Let {
        dst,
        rv:
            Rvalue::Binary {
                op: BinOp::Add | BinOp::AddWrap,
                lhs: Operand::Copy(lhs),
                rhs: Operand::Const(one),
            },
    } = &add.kind
    else {
        return None;
    };
    let counter = place.local;
    let Ty::Int(width) = f.locals[counter.index()].ty else {
        return None;
    };
    if !place.proj.is_empty()
        || dst != result
        || one.as_int() != Some((1, width))
        || !f.locals[counter.index()].mutable
        || f.params.iter().any(|p| p.local == counter)
    {
        return None;
    }
    let before = match prefix {
        [] if *lhs == counter => None,
        [
            Stmt {
                kind:
                    StmtKind::Let {
                        dst,
                        rv: Rvalue::Load(src),
                    },
                ..
            },
        ] if *dst == *lhs && src == place => Some(*dst),
        _ => return None,
    };
    Some((counter, before, *result, width))
}

fn recognize<'a>(
    f: &Func,
    head: &'a [Stmt],
    cond: &Operand,
    body: &'a [Stmt],
) -> Option<Count<'a>> {
    use Operand::Copy;
    use StmtKind::{BoundsCheck, If, Let};
    let (test, setup) = head.split_last()?;
    let Let {
        dst: active,
        rv:
            Rvalue::Binary {
                op: BinOp::Lt,
                lhs: Copy(cursor),
                rhs: end,
            },
    } = &test.kind
    else {
        return None;
    };
    if cond != &Copy(*active)
        || f.locals[cursor.index()].ty != Ty::Int(IntTy::Usize)
        || f.params.iter().any(|p| p.local == *cursor)
    {
        return None;
    }
    let prefix = crate::parallel_loops::before_increment(
        body,
        *cursor,
        &Operand::Const(ConstVal::int(1, IntTy::Usize)),
    )?;
    let [bound, load, compare, branch] = prefix else {
        return None;
    };
    let BoundsCheck {
        dst: checked,
        place: data,
        index: Copy(at),
    } = &bound.kind
    else {
        return None;
    };
    let Let {
        dst: loaded,
        rv: Rvalue::Load(element),
    } = &load.kind
    else {
        return None;
    };
    let Let {
        dst: predicate,
        rv: Rvalue::Binary { op, lhs, rhs },
    } = &compare.kind
    else {
        return None;
    };
    let If {
        cond: Copy(take),
        then_block,
        else_block,
    } = &branch.kind
    else {
        return None;
    };
    if at != cursor
        || !data.proj.is_empty()
        || element.local != data.local
        || element.proj != [Proj::Index(*checked)]
        || !op.is_comparison()
        || take != predicate
        || !else_block.is_empty()
    {
        return None;
    }
    let (Ty::Slice(item) | Ty::Array(item, 1..)) = &f.locals[data.local.index()].ty else {
        return None;
    };
    let Ty::Int(element) = **item else {
        return None;
    };
    let (needle, element_first) = match (lhs, rhs) {
        (Copy(id), other) if id == loaded => (other, true),
        (other, Copy(id)) if id == loaded => (other, false),
        _ => return None,
    };
    let (counter, before, after, width) = increment(f, then_block)?;
    if counter == *cursor {
        return None;
    }

    // The bound, threshold and collection must survive a skipped batch. All
    // other scalar destinations must be distinct, non-parameter temporaries.
    let mut written = BTreeSet::from([*cursor, counter]);
    for stmt in head.iter().chain(body).chain(then_block) {
        if let Let { dst, .. } | BoundsCheck { dst, .. } = stmt.kind {
            if f.locals[dst.index()].mutable
                || f.params.iter().any(|p| p.local == dst)
                || !written.insert(dst)
            {
                return None;
            }
        }
    }
    let stable = |op: &Operand| {
        matches!(op, Operand::Const(_)) || matches!(op, Copy(id) if !written.contains(id))
    };
    if written.contains(&data.local) || !stable(needle) {
        return None;
    }
    let length = match setup {
        [] if stable(end) => None,
        [
            Stmt {
                kind:
                    Let {
                        dst,
                        rv: Rvalue::Len(p),
                    },
                ..
            },
        ] if end == &Copy(*dst) && p.proj.is_empty() && !written.contains(&p.local) => Some(p),
        _ => return None,
    };
    Some(Count {
        cursor: *cursor,
        end,
        length,
        data,
        op: *op,
        element,
        element_first,
        needle,
        counter,
        before,
        after,
        width,
    })
}

pub(crate) fn is_grouped_count(f: &Func, head: &[Stmt], cond: &Operand, body: &[Stmt]) -> bool {
    recognize(f, head, cond, body).is_some()
}

impl Function<'_, '_> {
    pub(super) fn count_integer_groups(
        &mut self,
        head: &[Stmt],
        cond: &Operand,
        body: &[Stmt],
        span: Span,
    ) -> GenResult<()> {
        let Some(plan) = recognize(self.func, head, cond, body) else {
            return Ok(());
        };
        let i = self.slot(plan.cursor, span)?.1;
        let end = match plan.length {
            Some(place) => self.length(place, span)?.0,
            None => self.operand(plan.end, span)?.1,
        };
        let len = self.length(plan.data, span)?.0;
        let sequence = self.place(plan.data, span)?.1;
        let count = self.slot(plan.counter, span)?.1;
        let needle = self.operand(plan.needle, span)?.1;
        let value = format!("{sequence}.data[{i} + k]");
        let (lhs, rhs) = if plan.element_first {
            (&value, &needle)
        } else {
            (&needle, &value)
        };
        let predicate = crate::integer::binary(plan.op, plan.element, lhs, rhs).value;
        let previous = plan
            .before
            .map(|id| self.slot(id, span).map(|(_, text)| text))
            .transpose()?;
        let next = self.slot(plan.after, span)?.1;
        let in_range = if end == len {
            String::new()
        } else {
            format!("{end} <= {len} && ")
        };
        let max = plan.width.max();
        // Narrowing max - count to the unsigned carrier gives the exact room
        // for increments, including when a signed seed represents a negative.
        // The scalar path retains the order of bounds and overflow faults.
        let bits = plan.width.bits();
        let add_matches = |out: &mut super::Code| {
            out.begin("if (matches)");
            if let Some(old) = &previous {
                out.line(format!("{old} = {count} + matches - 1;"));
            }
            out.line(format!("{next} = {count} + matches;"));
            out.end();
            out.line(format!("{count} += matches;"));
        };
        let fits = format!("{in_range}{end} - {i} <= (uint{bits}_t)(UINT64_C({max}) - {count})");
        if plan.element.bits() == 8 {
            self.out
                .begin(&format!("if ({i} < {end} && {end} - {i} > 16 && {fits})"));
            for width in [64, 16] {
                self.out.begin(&format!("while ({end} - {i} > {width})"));
                self.out.line("uint8_t matches = 0;");
                self.out.line(format!(
                    "for (unsigned k = 0; k < {width}; ++k) matches += {predicate};"
                ));
                add_matches(self.out);
                self.out.line(format!("{i} += {width};"));
                self.out.end();
            }
            // At least one scalar iteration restores the unconditional bindings.
        } else {
            // At most one match per element. Bound each chunk so a 16- or
            // 32-bit vector lane can accumulate it without widening.
            let partial_bits = plan.element.bits().min(32);
            self.out.begin(&format!("if ({i} < {end} && {fits})"));
            self.out.begin(&format!("while ({i} < {end})"));
            self.out.line(format!("uint64_t remaining = {end} - {i};"));
            self.out.line(format!(
                "uint32_t width = remaining > UINT{partial_bits}_MAX ? UINT{partial_bits}_MAX : (uint32_t)remaining;"
            ));
            self.out.line(format!("uint{partial_bits}_t matches = 0;"));
            self.out.line(format!(
                "for (uint32_t k = 0; k < width; ++k) matches += {predicate};"
            ));
            add_matches(self.out);
            self.out.line(format!("{i} += width;"));
            self.out.end();
            // Restore the last iteration's index, load, predicate and cursor
            // temporaries. Its conditional increment is already in the count.
            self.out.line(format!("{i} = {end} - 1;"));
            for stmt in body {
                if !matches!(stmt.kind, StmtKind::If { .. }) {
                    self.statement(stmt)?;
                }
            }
        }
        self.out.end();
        Ok(())
    }
}
