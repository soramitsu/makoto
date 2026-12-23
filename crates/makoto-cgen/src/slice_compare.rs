//! Compare groups of machine integers in two streams with an early exit on a mismatch.
use super::{Code, Function};
use crate::GenResult;
use makoto_base::Span;
use makoto_core::*;
use std::collections::BTreeSet;

enum Value {
    Operand(Operand),
    Field(Place),
    Length(Place),
}

impl Value {
    fn expression(&self, f: &mut Function<'_, '_>, span: Span) -> GenResult<String> {
        match self {
            Self::Operand(op) => Ok(f.operand(op, span)?.1),
            Self::Field(p) => Ok(f.place(p, span)?.1),
            Self::Length(p) => Ok(f.length(p, span)?.0),
        }
    }
}

struct Access {
    element: IntTy,
    data: Place,
    offset: Option<Value>,
}

fn stable(op: &Operand, cursor: LocalId, writes: &BTreeSet<LocalId>) -> bool {
    match op {
        Operand::Const(_) => true,
        Operand::Copy(id) => *id != cursor && !writes.contains(id),
        Operand::Move(_) => false,
    }
}

fn access(
    f: &Func,
    stmts: &mut &[Stmt],
    cursor: LocalId,
    writes: &BTreeSet<LocalId>,
) -> Option<(Access, LocalId)> {
    use StmtKind::{BoundsCheck, Let};
    let mut subscript = cursor;
    let mut offset = None;
    let mut field = None;
    // A struct field can supply the starting offset, e.g. packet.start + i.
    if let [
        Stmt {
            kind: Let {
                dst,
                rv: Rvalue::Load(p),
            },
            ..
        },
        rest @ ..,
    ] = *stmts
    {
        if p.proj.is_empty()
            || !p.proj.iter().all(|v| matches!(v, Proj::Field(_)))
            || writes.contains(&p.local)
            || p.local == cursor
        {
            return None;
        }
        field = Some((*dst, p));
        *stmts = rest;
    }
    if let [
        Stmt {
            kind:
                Let {
                    dst,
                    rv:
                        Rvalue::Binary {
                            op: BinOp::Add,
                            lhs,
                            rhs,
                        },
                },
            ..
        },
        rest @ ..,
    ] = *stmts
    {
        let origin = if *lhs == Operand::Copy(cursor) {
            rhs
        } else if *rhs == Operand::Copy(cursor) {
            lhs
        } else {
            return None;
        };
        offset = Some(match field {
            Some((id, p)) if *origin == Operand::Copy(id) => Value::Field(p.clone()),
            None if stable(origin, cursor, writes) => Value::Operand(origin.clone()),
            _ => return None,
        });
        subscript = *dst;
        *stmts = rest;
    } else if field.is_some() {
        return None;
    }
    let [
        Stmt {
            kind:
                BoundsCheck {
                    dst: checked,
                    place,
                    index: Operand::Copy(i),
                },
            ..
        },
        Stmt {
            kind:
                Let {
                    dst: byte,
                    rv: Rvalue::Load(p),
                },
            ..
        },
        rest @ ..,
    ] = *stmts
    else {
        return None;
    };
    let item = match &f.locals[place.local.index()].ty {
        Ty::Slice(t) | Ty::Array(t, 1..) => t.as_ref(),
        _ => return None,
    };
    let Ty::Int(element) = *item else { return None };
    if *i != subscript
        || !place.proj.is_empty()
        || writes.contains(&place.local)
        || p.local != place.local
        || p.proj != [Proj::Index(*checked)]
    {
        return None;
    }
    *stmts = rest;
    Some((
        Access {
            element,
            data: place.clone(),
            offset,
        },
        *byte,
    ))
}

struct Comparison {
    cursor: LocalId,
    end: Value,
    streams: [Access; 2],
    // None requests the first mismatching index, resolved by the scalar loop.
    mismatch: Option<Operand>,
}

fn recognize(f: &Func, head: &[Stmt], cond: &Operand, body: &[Stmt]) -> Option<Comparison> {
    use Operand::Copy;
    use StmtKind::{BoundsCheck, If, Let, Return};
    let (test, setup) = head.split_last()?;
    let Let {
        dst: active,
        rv:
            Rvalue::Binary {
                op: BinOp::Lt,
                lhs: Copy(cursor),
                rhs: limit,
            },
    } = &test.kind
    else {
        return None;
    };
    if *cond != Copy(*active)
        || f.locals[cursor.index()].ty != Ty::Int(IntTy::Usize)
        || f.params.iter().any(|p| p.local == *cursor)
    {
        return None;
    }
    let step = Operand::Const(ConstVal::int(1, IntTy::Usize));
    let mut prefix = crate::parallel_loops::before_increment(body, *cursor, &step)?;

    // All other slots are independent temporaries. In particular, none can overwrite
    // either offset or the limit, even in hand-built Core with coalesced locals.
    let mut writes = BTreeSet::new();
    for stmt in head.iter().chain(body) {
        if let Let { dst, .. } | BoundsCheck { dst, .. } = stmt.kind {
            if dst == *cursor
                || f.locals[dst.index()].mutable
                || f.params.iter().any(|p| p.local == dst)
                || !writes.insert(dst)
            {
                return None;
            }
        }
    }
    let end = match setup {
        [
            Stmt {
                kind:
                    Let {
                        dst,
                        rv: Rvalue::Len(p),
                    },
                ..
            },
        ] if *limit == Copy(*dst) && p.proj.is_empty() && !writes.contains(&p.local) => {
            Value::Length(p.clone())
        }
        [] if stable(limit, *cursor, &writes) => Value::Operand(limit.clone()),
        _ => return None,
    };
    let (left, a) = access(f, &mut prefix, *cursor, &writes)?;
    let (right, b) = access(f, &mut prefix, *cursor, &writes)?;
    if left.element != right.element {
        return None;
    }
    let [
        Stmt {
            kind:
                Let {
                    dst,
                    rv:
                        Rvalue::Binary {
                            op: BinOp::Ne,
                            lhs: Copy(x),
                            rhs: Copy(y),
                        },
                },
            ..
        },
        Stmt {
            kind:
                If {
                    cond: Copy(c),
                    then_block,
                    else_block,
                },
            ..
        },
    ] = prefix
    else {
        return None;
    };
    let [
        Stmt {
            kind: Return { value: Some(op) },
            ..
        },
    ] = then_block.as_slice()
    else {
        return None;
    };
    if *dst != *c || !else_block.is_empty() || !((*x == a && *y == b) || (*x == b && *y == a)) {
        return None;
    }
    let mismatch = match op {
        Operand::Const(ConstVal::Bool(_) | ConstVal::Int { .. }) => Some(op.clone()),
        Copy(id) if id == cursor => None,
        _ => return None,
    };
    Some(Comparison {
        cursor: *cursor,
        end,
        streams: [left, right],
        mismatch,
    })
}

fn compare(
    out: &mut Code,
    words: usize,
    advance: usize,
    i: &str,
    streams: &[String],
    mismatch: Option<&str>,
) {
    out.line(format!("uint64_t left[{words}], right[{words}];"));
    out.line(format!(
        "__builtin_memcpy(left, {} + {i}, sizeof left);",
        streams[0]
    ));
    out.line(format!(
        "__builtin_memcpy(right, {} + {i}, sizeof right);",
        streams[1]
    ));
    out.line("uint64_t different = 0;");
    out.line(format!(
        "for (unsigned k = 0; k < {words}; ++k) different |= left[k] ^ right[k];"
    ));
    if let Some(leave) = mismatch {
        out.line(format!("if (different) {leave}"));
    } else {
        out.line("if (different) break;");
    }
    out.line(format!("{i} += {advance};"));
}

pub(super) fn is_grouped_comparison(f: &Func, head: &[Stmt], cond: &Operand, body: &[Stmt]) -> bool {
    recognize(f, head, cond, body).is_some()
}

impl Function<'_, '_> {
    pub(super) fn compare_slice_groups(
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
        let end = plan.end.expression(self, span)?;
        let mismatch = plan
            .mismatch
            .as_ref()
            .map(|op| self.operand(op, span))
            .transpose()?
            .map(|(_, value)| self.return_scalar(&value));
        let element = plan.streams[0].element;
        let byte_constant = element == IntTy::U8 && mismatch.is_some();
        let mut guards = if byte_constant {
            vec![format!("{i} < {end}"), format!("{end} - {i} >= 8")]
        } else {
            // Execute the first comparison with its source fault/return order.
            self.out.begin(&format!("if ({i} < {end})"));
            self.block(body)?;
            Vec::new()
        };
        let mut streams = Vec::new();
        for stream in plan.streams {
            let len = self.length(&stream.data, span)?.0;
            let mut base = self.place(&stream.data, span)?.1 + ".data";
            if let Some(offset) = stream.offset {
                let offset = offset.expression(self, span)?;
                guards.push(format!("{offset} <= {len} && {end} <= {len} - {offset}"));
                base.push_str(&format!(" + {offset}"));
            } else if len != end {
                guards.push(format!("{end} <= {len}"));
            }
            streams.push(base);
        }
        // On an invalid span leave all checks, faults and early returns to the
        // original loop. On a valid span leave at least one original iteration,
        // which restores every observable Core binding before the normal exit.
        if !guards.is_empty() {
            self.out.begin(&format!("if ({})", guards.join(" && ")));
        }
        if byte_constant {
            compare(self.out, 1, 7, &i, &streams, mismatch.as_deref());
            for words in [4, 1] {
                let n = words * 8;
                self.out.begin(&format!("while ({end} - {i} > {n})"));
                compare(self.out, words, n, &i, &streams, mismatch.as_deref());
                self.out.end();
            }
        } else {
            let count = 512 / element.bits() as usize;
            self.out.begin(&format!("while ({end} - {i} > {count})"));
            compare(self.out, 8, count, &i, &streams, mismatch.as_deref());
            self.out.end();
        }
        if !guards.is_empty() {
            self.out.end();
        }
        if !byte_constant {
            self.out.end();
        }
        Ok(())
    }
}
