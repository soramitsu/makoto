//! Fuse a range-checked product with a clamped subtraction from the
//! smaller of an inclusive and an exclusive limit.
use super::saturating::{binary, binding, clamp, local, returns};
use super::Code;
use makoto_core::{Operand::*, StmtKind::*, *};

fn signature(f: &Func, inputs: usize, locals: usize, ty: IntTy) -> bool {
    f.params.len() == inputs
        && f.locals.len() == locals
        && f.ret == Ty::Int(ty)
        && f.params.iter().enumerate().all(|(i, p)| {
            p.mode == ParamMode::Value && p.local.index() == i && f.locals[i].ty == f.ret
        })
}

pub(super) fn branches(stmt: &Stmt, flag: u32) -> Option<(&[Stmt], &[Stmt])> {
    let If {
        cond,
        then_block,
        else_block,
    } = &stmt.kind
    else {
        return None;
    };
    (*cond == local(flag)).then_some((then_block, else_block))
}

fn copy(stmt: &Stmt, dst: u32, arg: Operand) -> bool {
    binding(stmt, dst, Rvalue::Use(arg))
}

// Match the complete short-circuit join, including the alternate value.
pub(super) fn or_test(
    stmt: &Stmt,
    flag: u32,
    dst: u32,
    op: BinOp,
    input: u32,
    rhs: Operand,
) -> Option<()> {
    let ([yes], [test, save]) = branches(stmt, flag)? else {
        return None;
    };
    (copy(yes, dst, Const(ConstVal::Bool(true)))
        && binary(test, dst + 1, op, local(input), rhs)
        && copy(save, dst, local(dst + 1)))
    .then_some(())
}

// min(a, b.saturating_sub(1)).saturating_sub(product)
fn residual(f: &Func, ty: IntTy) -> Option<()> {
    if !signature(f, 3, 9, ty)
        || f.partial
        || f.clear_registers
        || !f.effects.is_empty()
        || f.trait_contract.is_some()
        || !f.decreases.is_empty()
        || !f.requires.is_empty()
    {
        return None;
    }
    let [empty, exit, test, select, save, fits, subtract, ret] = f.body.as_deref()? else {
        return None;
    };
    let ([first], [prior]) = branches(select, 4)? else {
        return None;
    };
    let ([diff], [zero]) = branches(subtract, 7)? else {
        return None;
    };
    let n = |x| Const(ConstVal::int(x, ty));
    (binary(empty, 3, BinOp::Eq, local(1), n(0))
        && clamp(exit, 3, n(0))
        && binary(test, 4, BinOp::Lt, local(0), local(1))
        && copy(first, 5, local(0))
        && binary(prior, 5, BinOp::Sub, local(1), n(1))
        && copy(save, 6, local(5))
        && binary(fits, 7, BinOp::Gt, local(6), local(2))
        && binary(diff, 8, BinOp::Sub, local(6), local(2))
        && copy(zero, 8, n(0))
        && returns(ret, local(8)))
    .then_some(())
}

pub(super) fn recognize(program: &Program, f: &Func, body: &[Stmt]) -> Option<i128> {
    let [empty, x, y0, y, exit, dec, mul, call, ret] = body else {
        return None;
    };
    let Ty::Int(ty) = f.ret else { return None };
    if ty.signed() || ty.is_wide() || !signature(f, 4, 14, ty) {
        return None;
    }
    let (_, [test, _]) = branches(x, 4)? else {
        return None;
    };
    let Let {
        rv: Rvalue::Binary { rhs: Const(c), .. },
        ..
    } = &test.kind
    else {
        return None;
    };
    let (bound, actual) = c.as_int()?;
    if actual != ty || bound <= 0 || !(bound as u128).is_power_of_two() {
        return None;
    }
    let n = |v| Const(ConstVal::int(v, ty));
    or_test(x, 4, 5, BinOp::Gt, 2, n(bound))?;
    or_test(y0, 5, 7, BinOp::Eq, 3, n(0))?;
    or_test(y, 7, 9, BinOp::Gt, 3, n(bound))?;
    let Call {
        dst: Some(LocalId(13)),
        callee: Callee::Fn(id),
        args,
        ghost_args,
    } = &call.kind
    else {
        return None;
    };
    if !ghost_args.is_empty() || args.as_slice() != [0, 1, 12].map(|i| Arg::Value(local(i))) {
        return None;
    }
    residual(program.fns.get(id.index())?, ty)?;
    (binary(empty, 4, BinOp::Eq, local(2), n(0))
        && clamp(exit, 9, n(0))
        && binary(dec, 11, BinOp::Sub, local(2), n(1))
        && binary(mul, 12, BinOp::MulWrap, local(11), local(3))
        && returns(ret, local(13)))
    .then_some(bound)
}

pub(super) fn emit(code: &mut Code, bound: i128) {
    // For power-of-two N, (x-1 | y-1) < N iff both inputs are in
    // 1..=N. Invalid inputs may be zero, so speculate only wrapping
    // operations. The original product also uses wrapping arithmetic.
    code.line("let i = v2.wrapping_sub(1);");
    code.line("let indices = i | v3.wrapping_sub(1);");
    code.line("let product = i.wrapping_mul(v3);");
    code.line("let limit = if v0 < v1 { v0 } else { v1.wrapping_sub(1) };");
    // v1 > product rejects a wrapped exclusive limit at zero. On any
    // positive limit it already follows from limit > product.
    code.line(format!("if (v1 > product) & (indices < {bound}) & (limit > product) {{ limit - product }} else {{ 0 }}"));
}
