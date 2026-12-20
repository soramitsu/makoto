//! A total checked addition expressed with two signed limit guards.
//! Match executable Core only. On a mismatch retain the original body.
use super::Code;
use makoto_core::{Operand::*, StmtKind::*, *};

fn binary(stmt: &Stmt, dst: u32, op: BinOp, lhs: Operand, rhs: Operand) -> bool {
    stmt.kind
        == Let {
            dst: LocalId(dst),
            rv: Rvalue::Binary { op, lhs, rhs },
        }
}

fn bind(stmt: &Stmt, dst: u32, op: Operand) -> bool {
    stmt.kind
        == Let {
            dst: LocalId(dst),
            rv: Rvalue::Use(op),
        }
}

fn status(stmt: &Stmt, n: i128) -> bool {
    stmt.kind
        == Return {
            value: Some(Const(ConstVal::int(n, IntTy::U32))),
        }
}

// For b > 0 the upper limit MAX - b is representable and the only
// possible overflow is above it. For b < 0 the lower limit MIN - b
// gives the symmetric test. The two short-circuit joins must not
// overwrite either operand or write the output before success.
fn guard(stmts: &[Stmt], base: u32, ty: IntTy, op: BinOp, bound: i128) -> bool {
    let [sign, test, exit] = stmts else {
        return false;
    };
    let If {
        cond,
        then_block,
        else_block,
    } = &test.kind
    else {
        return false;
    };
    let ([limit, cmp, yes], [no]) = (then_block.as_slice(), else_block.as_slice()) else {
        return false;
    };
    let If {
        cond: bad,
        then_block,
        else_block,
    } = &exit.kind
    else {
        return false;
    };
    let [fail] = then_block.as_slice() else {
        return false;
    };
    let local = |i| Copy(LocalId(i));
    binary(sign, base, op, local(1), Const(ConstVal::int(0, ty)))
        && *cond == local(base)
        && binary(
            limit,
            base + 2,
            BinOp::Sub,
            Const(ConstVal::int(bound, ty)),
            local(1),
        )
        && binary(cmp, base + 3, op, local(0), local(base + 2))
        && bind(yes, base + 1, local(base + 3))
        && bind(no, base + 1, Const(ConstVal::Bool(false)))
        && *bad == local(base + 1)
        && else_block.is_empty()
        && status(fail, 0)
}

pub(super) fn recognize(f: &Func, body: &[Stmt]) -> Option<IntTy> {
    // Require the canonical parameter and temporary numbering. This
    // makes the distinctness of every intermediate explicit.
    let [a, b, out] = f.params.as_slice() else {
        return None;
    };
    let Ty::Int(ty) = f.locals[0].ty else {
        return None;
    };
    if !ty.signed()
        || f.ret != Ty::Int(IntTy::U32)
        || !f.effects.is_empty()
        || [a.mode, b.mode, out.mode] != [ParamMode::Value, ParamMode::Value, ParamMode::RefMut]
        || [a.local.0, b.local.0, out.local.0] != [0, 1, 2]
        || f.locals.len() != 12
        || f.locals[..3].iter().any(|p| p.ty != Ty::Int(ty))
        || f.locals[3..].iter().any(|p| p.mutable || p.ghost)
    {
        return None;
    }
    let [_, _, _, _, _, _, sum, store, ok] = body else {
        return None;
    };
    (guard(&body[..3], 3, ty, BinOp::Gt, ty.max())
        && guard(&body[3..6], 7, ty, BinOp::Lt, ty.min())
        && binary(sum, 11, BinOp::Add, Copy(a.local), Copy(b.local))
        && store.kind
            == Assign {
                place: Place::local(out.local),
                src: Copy(LocalId(11)),
            }
        && status(ok, 1))
    .then_some(ty)
}

pub(super) fn emit_c(code: &mut Code, ty: IntTy) {
    // Unsigned addition is defined modulo the carrier width. Overflow
    // iff the sign of the sum differs from both input signs. Widen
    // narrow operands before addition to avoid signed C promotions.
    let width = ty.bits();
    let carrier = if ty.is_wide() { "mk_u128" } else { "uint64_t" };
    code.line(format!("{carrier} sum = ({carrier})v0 + ({carrier})v1;"));
    code.line(format!(
        "if ((((sum ^ v0) & (sum ^ v1)) >> {}) & 1U) return 0;",
        width - 1
    ));
    code.line("*v2 = sum;");
    code.line("return 1;");
}

pub(super) fn emit_rust(code: &mut Code) {
    code.begin("if let Some(sum) = v0.checked_add(v1)");
    code.line("*v2 = sum;");
    code.line("1");
    code.end();
    code.begin("else");
    code.line("0");
    code.end();
}
