//! Exact unsigned saturation idioms for inline release libraries.
use makoto_core::{Operand::*, StmtKind::*, *};

fn local(id: u32) -> Operand {
    Copy(LocalId(id))
}

fn binding(s: &Stmt, id: u32, rv: Rvalue) -> bool {
    s.kind
        == Let {
            dst: LocalId(id),
            rv,
        }
}

fn cast(s: &Stmt, id: u32, arg: u32, to: IntTy) -> bool {
    binding(
        s,
        id,
        Rvalue::Cast {
            arg: local(arg),
            to,
            wrapping: false,
        },
    )
}

fn binary(s: &Stmt, id: u32, op: BinOp, lhs: Operand, rhs: Operand) -> bool {
    binding(s, id, Rvalue::Binary { op, lhs, rhs })
}

fn returns(s: &Stmt, value: Operand) -> bool {
    s.kind == Return { value: Some(value) }
}

fn clamp(s: &Stmt, cond_id: u32, max: Operand) -> bool {
    let If {
        cond,
        then_block,
        else_block,
    } = &s.kind
    else {
        return false;
    };
    let [ret] = then_block.as_slice() else {
        return false;
    };
    *cond == local(cond_id) && returns(ret, max) && else_block.is_empty()
}

pub(super) fn recognize(f: &Func, body: &[Stmt]) -> Option<&'static str> {
    let Ty::Int(ty) = f.ret else { return None };
    if ty.signed()
        || ty.is_wide()
        || f.params.len() != 2
        || f.params.iter().enumerate().any(|(i, p)| {
            p.mode != ParamMode::Value || p.local.index() != i || f.locals[i].ty != f.ret
        })
    {
        return None;
    }
    let max = |t| Const(ConstVal::int(ty.max(), t));
    match body {
        // a + b fits exactly when a <= MAX - b.
        [limit, check, exit, add, ret] if f.locals.len() == 5 => {
            (binary(limit, 2, BinOp::Sub, max(ty), local(1))
                && binary(check, 3, BinOp::Gt, local(0), local(2))
                && clamp(exit, 3, max(ty))
                && binary(add, 4, BinOp::Add, local(0), local(1))
                && returns(ret, local(4)))
            .then_some("saturating_add")
        }
        // The multiplication may wrap in Core only in name. Two N-bit
        // factors have a product strictly below 2^(2N). Require both
        // zero-extensions and the exact clamp before narrowing.
        [x, y, mul, check, exit, narrow, ret] if f.locals.len() == 7 => {
            let Ty::Int(wide) = f.locals[2].ty else {
                return None;
            };
            (!wide.signed()
                && wide.bits() >= 2 * ty.bits()
                && cast(x, 2, 0, wide)
                && cast(y, 3, 1, wide)
                && binary(mul, 4, BinOp::MulWrap, local(2), local(3))
                && binary(check, 5, BinOp::Gt, local(4), max(wide))
                && clamp(exit, 5, max(ty))
                && cast(narrow, 6, 4, ty)
                && returns(ret, local(6)))
            .then_some("saturating_mul")
        }
        _ => None,
    }
}
