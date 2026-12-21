//! Tabulate small scaled ceiling quotients. For positive x and y, the
//! zero-based index is (x - 1) / y. Neither x + y nor x + y - 1 need fit.
use super::Code;
use makoto_core::{Operand::*, StmtKind::*, *};

pub(super) struct Table {
    ty: IntTy,
    limit: i128,
    scale: i128,
}

fn constant(stmt: &Stmt, left: bool, ty: IntTy) -> Option<i128> {
    let Let {
        rv: Rvalue::Binary { lhs, rhs, .. },
        ..
    } = &stmt.kind
    else {
        return None;
    };
    let Const(c) = (if left { lhs } else { rhs }) else {
        return None;
    };
    let (value, actual) = c.as_int()?;
    (actual == ty).then_some(value)
}

fn zero_exit(stmt: &Stmt, id: u32, ty: IntTy) -> bool {
    let If {
        cond,
        then_block,
        else_block,
    } = &stmt.kind
    else {
        return false;
    };
    let [exit] = then_block.as_slice() else {
        return false;
    };
    *cond == Copy(LocalId(id))
        && else_block.is_empty()
        && exit.kind
            == Return {
                value: Some(Const(ConstVal::int(0, ty))),
            }
}

pub(super) fn recognize(f: &Func, body: &[Stmt]) -> Option<Table> {
    let [den, either, empty, sub, div, bound, reject, add, mul, result] = body else {
        return None;
    };
    let Ty::Int(ty) = f.ret else { return None };
    if ty.signed()
        || ty.is_wide()
        || f.locals.len() != 10
        || f.params.len() != 2
        || f.params.iter().enumerate().any(|(i, p)| {
            p.mode != ParamMode::Value || p.local.index() != i || f.locals[i].ty != f.ret
        })
    {
        return None;
    }
    let If {
        cond,
        then_block,
        else_block,
    } = &either.kind
    else {
        return None;
    };
    let ([yes], [num, save]) = (then_block.as_slice(), else_block.as_slice()) else {
        return None;
    };
    let scale = constant(mul, true, ty)?;
    let limit = constant(bound, false, ty)?;
    // Keep the table small, and check that every represented product
    // fits the original type. The inline ABI already requires 64-bit usize.
    if !(1..=32).contains(&limit) || scale <= 0 || scale * limit > ty.max() {
        return None;
    }
    let v = |i| Copy(LocalId(i));
    let n = |value| Const(ConstVal::int(value, ty));
    let bind = |i, rv| Let {
        dst: LocalId(i),
        rv,
    };
    let op = |i, op, lhs, rhs| bind(i, Rvalue::Binary { op, lhs, rhs });
    (den.kind == op(2, BinOp::Eq, v(1), n(0))
        && *cond == v(2)
        && yes.kind == bind(3, Rvalue::Use(Const(ConstVal::Bool(true))))
        && num.kind == op(4, BinOp::Eq, v(0), n(0))
        && save.kind == bind(3, Rvalue::Use(v(4)))
        && zero_exit(empty, 3, ty)
        && sub.kind == op(5, BinOp::Sub, v(0), n(1))
        && div.kind == op(6, BinOp::Div, v(5), v(1))
        && bound.kind == op(7, BinOp::Ge, v(6), n(limit))
        && zero_exit(reject, 7, ty)
        && add.kind == op(8, BinOp::Add, n(1), v(6))
        && mul.kind == op(9, BinOp::Mul, n(scale), v(8))
        && result.kind == Return { value: Some(v(9)) })
    .then_some(Table { ty, limit, scale })
}

impl Table {
    pub(super) fn emit(self, code: &mut Code) {
        let values = (1..=self.limit).map(|i| i * self.scale).collect::<Vec<_>>();
        code.line(format!(
            "const SCALED: [{}; {}] = {values:?};",
            self.ty.name(),
            self.limit
        ));
        code.line("if v1 == 0 || v0 == 0 { return 0; }");
        code.line("SCALED.get(((v0 - 1) / v1) as usize).copied().unwrap_or(0)");
    }
}
