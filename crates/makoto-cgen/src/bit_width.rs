//! The number of unsigned halvings until zero is the number of significant
//! bits. Recognize only a complete count with the input type's exact cap.
use super::Code;
use makoto_core::{Operand::*, StmtKind::*, *};

pub(super) fn recognize(f: &Func, stmts: &[Stmt]) -> bool {
    let Ty::Int(ty) = f.ret else { return false };
    let [param] = f.params.as_slice() else {
        return false;
    };
    if ty.signed()
        || ty.is_wide()
        || !f.effects.is_empty()
        || param.mode != ParamMode::Value
        || param.local != LocalId(0)
        || f.locals.len() != 8
        || f.locals[0].ty != f.ret
    {
        return false;
    }
    let [input, zero, scan, result] = stmts else {
        return false;
    };
    let While {
        head, cond, body, ..
    } = &scan.kind
    else {
        return false;
    };
    let [gt] = head.as_slice() else { return false };
    let [cap, exit, div, save, load, step, inc] = body.as_slice() else {
        return false;
    };
    let If {
        cond: full,
        then_block,
        else_block,
    } = &exit.kind
    else {
        return false;
    };
    let [stop] = then_block.as_slice() else {
        return false;
    };
    let num = |n| Const(ConstVal::int(n, ty));
    let v = |i| Copy(LocalId(i));
    let let_ = |i, rv| Let {
        dst: LocalId(i),
        rv,
    };
    let op = |i, op, lhs, rhs| let_(i, Rvalue::Binary { op, lhs, rhs });
    let store = |i, j| Assign {
        place: Place::local(LocalId(i)),
        src: v(j),
    };
    let ret = |value| Return { value: Some(value) };
    let width = i128::from(ty.bits());
    // The cap is unreachable. Each iteration removes one bit before
    // incrementing, so even MAX reaches zero after exactly width steps.
    input.kind == let_(1, Rvalue::Use(v(0)))
        && zero.kind == let_(2, Rvalue::Use(num(0)))
        && gt.kind == op(3, BinOp::Gt, v(1), num(0))
        && *cond == v(3)
        && cap.kind == op(4, BinOp::Eq, v(2), num(width))
        && *full == v(4)
        && stop.kind == ret(num(width))
        && else_block.is_empty()
        && div.kind == op(5, BinOp::Div, v(1), num(2))
        && save.kind == store(1, 5)
        && load.kind == let_(6, Rvalue::Load(Place::local(LocalId(2))))
        && step.kind == op(7, BinOp::Add, v(6), num(1))
        && inc.kind == store(2, 7)
        && result.kind == ret(v(2))
}

pub(super) fn emit_c(code: &mut Code) {
    // clz has an undefined zero case. The fallback also handles a host
    // with an unsigned long long wider than the input carrier.
    code.line("#if (defined(__GNUC__) || defined(__clang__)) && ULLONG_MAX == UINT64_MAX");
    code.line("return v0 ? 64 - __builtin_clzll(v0) : 0;");
    code.line("#else");
    code.line("uint64_t count = 0;");
    code.line("while (v0) { v0 >>= 1; ++count; }");
    code.line("return count;");
    code.line("#endif");
}
