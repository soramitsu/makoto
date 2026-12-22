//! Replace a bounded loop of checked multiplications by a positive constant
//! with one range check and one multiplication. Only executable Core counts.
use super::Code;
use crate::integer;
use makoto_core::{Operand::*, StmtKind::*, *};

pub(super) struct Scale {
    ty: IntTy,
    rows: Vec<Row>,
}

struct Row {
    low: i128,
    span: u128,
    factor: i128,
}

fn status(n: i128) -> StmtKind {
    Return {
        value: Some(Const(ConstVal::int(n, IntTy::U32))),
    }
}

fn rejects(stmt: &Stmt, flag: u32) -> bool {
    let If {
        cond,
        then_block,
        else_block,
    } = &stmt.kind
    else {
        return false;
    };
    *cond == Copy(LocalId(flag))
        && matches!(then_block.as_slice(), [stop] if stop.kind == status(0))
        && else_block.is_empty()
}

fn constant(stmt: &Stmt, expected: IntTy) -> Option<i128> {
    let Let {
        rv: Rvalue::Binary { rhs: Const(n), .. },
        ..
    } = &stmt.kind
    else {
        return None;
    };
    let (value, ty) = n.as_int()?;
    (ty == expected && ty.contains(value)).then_some(value)
}

pub(super) fn recognize(f: &Func, stmts: &[Stmt]) -> Option<Scale> {
    let [x, exponent, out] = f.params.as_slice() else {
        return None;
    };
    let (Ty::Int(ty), Ty::Int(count)) = (f.locals[0].ty.clone(), f.locals[1].ty.clone()) else {
        return None;
    };
    if !ty.signed()
        || count.signed()
        || count.is_wide()
        || !f.effects.is_empty()
        || f.locals.len() != 13
        || f.locals[2].ty != Ty::Int(ty)
        || f.ret != Ty::Int(IntTy::U32)
        || [x.local.0, exponent.local.0, out.local.0] != [0, 1, 2]
        || [x.mode, exponent.mode, out.mode]
            != [ParamMode::Value, ParamMode::Value, ParamMode::RefMut]
    {
        return None;
    }
    let [limit, reject, input, zero, scan, store, ok] = stmts else {
        return None;
    };
    let While {
        head, cond, body, ..
    } = &scan.kind
    else {
        return None;
    };
    let [test] = head.as_slice() else { return None };
    let [lower, either, overflow, product, save, load, step, inc] = body.as_slice() else {
        return None;
    };
    let If {
        cond: below,
        then_block,
        else_block,
    } = &either.kind
    else {
        return None;
    };
    let ([yes], [upper, merge]) = (then_block.as_slice(), else_block.as_slice()) else {
        return None;
    };
    let cap = constant(limit, count)?;
    let base = constant(product, ty)?;
    // Every factor must fit. A positive base >= 2 would exhaust the
    // signed carrier after at most (width - 1) multiplications.
    if base < 2 || cap >= i128::from(ty.bits()) {
        return None;
    }
    let v = |i| Copy(LocalId(i));
    let num = |n| Const(ConstVal::int(n, ty));
    let index = |n| Const(ConstVal::int(n, count));
    let bind = |i, rv| Let {
        dst: LocalId(i),
        rv,
    };
    let op = |i, op, lhs, rhs| bind(i, Rvalue::Binary { op, lhs, rhs });
    let assign = |i, j| Assign {
        place: Place::local(LocalId(i)),
        src: v(j),
    };
    // Require both exact truncating division bounds, the short-circuit
    // join, the counter update and the sole output store after the loop.
    if limit.kind != op(3, BinOp::Gt, v(1), index(cap))
        || !rejects(reject, 3)
        || input.kind != bind(4, Rvalue::Use(v(0)))
        || zero.kind != bind(5, Rvalue::Use(index(0)))
        || test.kind != op(6, BinOp::Lt, v(5), v(1))
        || *cond != v(6)
        || lower.kind != op(7, BinOp::Lt, v(4), num(ty.min() / base))
        || *below != v(7)
        || yes.kind != bind(8, Rvalue::Use(Const(ConstVal::Bool(true))))
        || upper.kind != op(9, BinOp::Gt, v(4), num(ty.max() / base))
        || merge.kind != bind(8, Rvalue::Use(v(9)))
        || !rejects(overflow, 8)
        || product.kind != op(10, BinOp::Mul, v(4), num(base))
        || save.kind != assign(4, 10)
        || load.kind != bind(11, Rvalue::Load(Place::local(LocalId(5))))
        || step.kind != op(12, BinOp::Add, v(11), index(1))
        || inc.kind != assign(5, 12)
        || store.kind != assign(2, 4)
        || ok.kind != status(1)
    {
        return None;
    }
    // Magnitude is nondecreasing and the sign never changes. Therefore
    // the last product fits iff every intermediate product fits. In the
    // word ring, [low, high] translates to [0, high-low], including the
    // full signed range when the exponent is zero.
    let mut rows = Vec::new();
    let mut factor = 1i128;
    for e in 0..=cap {
        if e > 0 {
            factor = factor.checked_mul(base)?;
            if factor > ty.max() {
                return None;
            }
        }
        let low = ty.min() / factor;
        let span = (ty.max() / factor).wrapping_sub(low) as u128;
        rows.push(Row { low, span, factor });
    }
    Some(Scale { ty, rows })
}

impl Scale {
    pub(super) fn emit_rust(&self, code: &mut Code) {
        let signed = self.ty.name();
        let unsigned = format!("u{}", self.ty.bits());
        code.line(format!(
            "const POWERS: [({signed}, {unsigned}, {signed}); {}] = [",
            self.rows.len()
        ));
        for Row { low, span, factor } in &self.rows {
            code.line(format!("    ({low}, {span}, {factor}),"));
        }
        code.line("];");
        code.line("let Some(&(low, span, factor)) = POWERS.get(v1 as usize) else { return 0; };");
        code.line(format!(
            "if v0.wrapping_sub(low) as {unsigned} > span {{ return 0; }}"
        ));
        code.line("*v2 = v0.wrapping_mul(factor);");
        code.line("1");
    }

    pub(super) fn emit_c(&self, code: &mut Code) {
        let (word, wide, unsigned) = match self.ty {
            IntTy::I8 => ("uint8_t", "uint64_t", IntTy::U8),
            IntTy::I16 => ("uint16_t", "uint64_t", IntTy::U16),
            IntTy::I32 => ("uint32_t", "uint64_t", IntTy::U32),
            IntTy::I64 => ("uint64_t", "uint64_t", IntTy::U64),
            IntTy::I128 => ("mk_u128", "mk_u128", IntTy::U128),
            _ => unreachable!(),
        };
        code.line(format!(
            "static const struct {{ {word} low, span, factor; }} powers[] = {{"
        ));
        for Row { low, span, factor } in &self.rows {
            let low = integer::literal(self.ty, &low.to_string()).unwrap();
            let span = integer::literal(unsigned, &span.to_string()).unwrap();
            let factor = integer::literal(self.ty, &factor.to_string()).unwrap();
            code.line(format!("    {{ {low}, {span}, {factor} }},"));
        }
        code.line("};");
        code.line(format!("if (v1 > {}) return 0;", self.rows.len() - 1));
        code.line(format!(
            "if (({word})(({wide})v0 - powers[v1].low) > powers[v1].span) return 0;"
        ));
        code.line(format!("*v2 = ({word})(({wide})v0 * powers[v1].factor);"));
        code.line("return 1;");
    }
}
