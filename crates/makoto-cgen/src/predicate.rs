//! Native Boolean entries for scalar comparisons exported as byte tags.
use super::bounded_product::branches;
use super::saturating::{binary, binding, local, returns};
use makoto_core::*;

// Lift a presence flag and two values into a choice of optional values.
// The flag must test only the first argument, and both arms must return
// the original operands untouched, including at their type boundaries.
pub(super) fn optional(f: &Func, body: &[Stmt]) -> Option<IntTy> {
    let [test, branch, ret] = body else {
        return None;
    };
    let Ty::Int(word) = f.ret else { return None };
    let ([fallback], []) = branches(branch, 3)? else {
        return None;
    };
    (f.params.len() == 3
        && f.locals.len() == 4
        && f.params
            .iter()
            .enumerate()
            .all(|(i, p)| p.mode == ParamMode::Value && p.local.index() == i)
        && f.locals[0].ty == Ty::Int(IntTy::U8)
        && f.locals[1].ty == f.ret
        && f.locals[2].ty == f.ret
        && binary(
            test,
            3,
            BinOp::Eq,
            local(0),
            Operand::Const(ConstVal::int(0, IntTy::U8)),
        )
        && returns(fallback, local(2))
        && returns(ret, local(1)))
    .then_some(word)
}

pub(super) fn comparison<'a>(f: &Func, body: &'a [Stmt]) -> Option<&'a Rvalue> {
    use BinOp::{Eq, Ge, Gt, Le, Lt, Ne};
    let [test, select, ret] = body else {
        return None;
    };
    let StmtKind::Let { dst, rv } = &test.kind else {
        return None;
    };
    let Rvalue::Binary {
        op: Eq | Ne | Lt | Le | Gt | Ge,
        lhs,
        rhs,
    } = rv
    else {
        return None;
    };
    let n = f.params.len();
    if f.ret != Ty::Int(IntTy::U8)
        || !(1..=2).contains(&n)
        || f.locals.len() != n + 2
        || dst.index() != n
        || f.params.iter().enumerate().any(|(i, p)| {
            p.mode != ParamMode::Value
                || p.local.index() != i
                || !matches!(f.locals[i].ty, Ty::Int(_))
        })
    {
        return None;
    }
    // Both sides must read only parameters or literal integers.
    let input = |x: &Operand| match x {
        Operand::Copy(id) => id.index() < n,
        Operand::Const(ConstVal::Int { .. }) => true,
        _ => false,
    };
    (input(lhs) && input(rhs) && byte_result(select, ret, dst.0, dst.0 + 1)).then_some(rv)
}

// The inline ordering exports encode Less, Equal, Greater as 0, 1, 2.
// When a consumer tests that exact encoding, the host can pass its
// native ordering directly. Other byte inputs still use the byte API.
pub(super) fn order_test(f: &Func, comparison: &Rvalue) -> Option<&'static str> {
    let Rvalue::Binary {
        op: BinOp::Eq,
        lhs: Operand::Copy(LocalId(0)),
        rhs: Operand::Const(value),
    } = comparison
    else {
        return None;
    };
    if f.params.len() != 1 || f.locals[0].ty != Ty::Int(IntTy::U8) {
        return None;
    }
    match value.as_int()? {
        (0, IntTy::U8) => Some("is_lt"),
        (1, IntTy::U8) => Some("is_eq"),
        (2, IntTy::U8) => Some("is_gt"),
        _ => None,
    }
}

pub(super) fn byte_result(select: &Stmt, ret: &Stmt, condition: u32, result: u32) -> bool {
    let Some(([yes], [no])) = branches(select, condition) else {
        return false;
    };
    let byte = |v| Rvalue::Use(Operand::Const(ConstVal::int(v, IntTy::U8)));
    binding(yes, result, byte(1)) && binding(no, result, byte(0)) && returns(ret, local(result))
}
