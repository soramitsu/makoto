//! A single-byte case followed by a two-byte case and a default.
use super::bounded_product::branches;
use super::saturating::{binding, local, returns};
use super::Code;
use makoto_core::{Operand::Const, StmtKind::*, *};

fn byte(value: &ConstVal) -> Option<u8> {
    let (n, IntTy::U8) = value.as_int()? else {
        return None;
    };
    n.try_into().ok()
}

fn test(stmt: &Stmt, id: u32, input: u32) -> Option<u8> {
    let Let {
        dst,
        rv:
            Rvalue::Binary {
                op: BinOp::Eq,
                lhs,
                rhs: Const(value),
            },
    } = &stmt.kind
    else {
        return None;
    };
    if *dst != LocalId(id) || *lhs != local(input) {
        return None;
    }
    byte(value)
}

fn result(stmt: &Stmt) -> Option<u8> {
    let Let {
        dst: LocalId(6),
        rv: Rvalue::Use(Const(value)),
    } = &stmt.kind
    else {
        return None;
    };
    byte(value)
}

pub(super) struct Cases {
    first: u8,
    pair: (u8, u8),
    early: u8,
    matched: u8,
    default: u8,
}

pub(super) fn recognize(f: &Func, body: &[Stmt]) -> Option<Cases> {
    if f.params.len() != 2
        || f.locals.len() != 7
        || f.ret != Ty::Int(IntTy::U8)
        || f.params.iter().enumerate().any(|(i, p)| {
            p.mode != ParamMode::Value || p.local.index() != i || f.locals[i].ty != f.ret
        })
    {
        return None;
    }
    let [first, guard, left, and, choose, ret] = body else {
        return None;
    };
    let ([exit], []) = branches(guard, 2)? else {
        return None;
    };
    let Return {
        value: Some(Const(early)),
    } = &exit.kind
    else {
        return None;
    };
    let ([right, save], [other]) = branches(and, 3)? else {
        return None;
    };
    let ([yes], [no]) = branches(choose, 4)? else {
        return None;
    };
    // Only literal equality tests on unmodified by-value bytes may be
    // combined. Check both paths through the short-circuit temporary.
    if !binding(save, 4, Rvalue::Use(local(5)))
        || !binding(other, 4, Rvalue::Use(Const(ConstVal::Bool(false))))
        || !returns(ret, local(6))
    {
        return None;
    }
    let first = test(first, 2, 0)?;
    let pair = (test(left, 3, 0)?, test(right, 5, 1)?);
    // Repeated first bytes would emit an unreachable pattern.
    if first == pair.0 {
        return None;
    }
    Some(Cases {
        first,
        pair,
        early: byte(early)?,
        matched: result(yes)?,
        default: result(no)?,
    })
}

impl Cases {
    pub(super) fn emit(self, code: &mut Code) {
        code.begin("match (v0, v1)");
        code.line(format!("({}, _) => {},", self.first, self.early));
        code.line(format!(
            "({}, {}) => {},",
            self.pair.0, self.pair.1, self.matched
        ));
        code.line(format!("_ => {},", self.default));
        code.end();
    }
}
