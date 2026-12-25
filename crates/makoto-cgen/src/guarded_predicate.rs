//! Short-circuit predicates with a Boolean host flag and an unsigned word.
use super::bounded_product::branches;
use super::predicate::byte_result;
use super::saturating::{binding, local};
use super::Code;
use makoto_core::{IntTy::*, Operand::Const, *};

pub(super) enum Guarded {
    Prefix(IntTy, i128),
    Quotient(IntTy, i128),
    Range(IntTy, i128, i128),
}

fn literal(stmt: &Stmt, dst: u32, op: BinOp, arg: u32, ty: IntTy) -> Option<i128> {
    let StmtKind::Let {
        dst: id,
        rv:
            Rvalue::Binary {
                op: actual,
                lhs,
                rhs: Const(value),
            },
    } = &stmt.kind
    else {
        return None;
    };
    let (n, kind) = value.as_int()?;
    (*id == LocalId(dst) && *actual == op && *lhs == local(arg) && kind == ty).then_some(n)
}

// A short-circuit AND with one literal comparison as the entire right
// operand. Core stores its Boolean result or false in the same local.
fn and_literal(stmt: &Stmt, guard: u32, dst: u32, op: BinOp, arg: u32, ty: IntTy) -> Option<i128> {
    let ([test, save], [skip]) = branches(stmt, guard)? else {
        return None;
    };
    if !binding(save, dst, Rvalue::Use(local(dst + 1)))
        || !binding(skip, dst, Rvalue::Use(Const(ConstVal::Bool(false))))
    {
        return None;
    }
    literal(test, dst + 1, op, arg, ty)
}

pub(super) fn recognize(f: &Func, body: &[Stmt]) -> Option<Guarded> {
    if f.ret != Ty::Int(U8)
        || f.params
            .iter()
            .enumerate()
            .any(|(i, p)| p.mode != ParamMode::Value || p.local.index() != i)
    {
        return None;
    }
    let ty = |i: usize| &f.locals[i].ty;
    if let [lower, upper, flag, nonzero, select, ret] = body {
        // lo <= x <= hi && flag == 0 && y != 0
        let Ty::Int(word @ (U16 | U32 | U64)) = &f.locals.first()?.ty else {
            return None;
        };
        if f.params.len() != 3 || f.locals.len() != 11 || *ty(1) != Ty::Int(U8) || ty(0) != ty(2) {
            return None;
        }
        let lo = literal(lower, 3, BinOp::Ge, 0, *word)?;
        let hi = and_literal(upper, 3, 4, BinOp::Le, 0, *word)?;
        return (lo <= hi
            && and_literal(flag, 4, 6, BinOp::Eq, 1, U8)? == 0
            && and_literal(nonzero, 6, 8, BinOp::Ne, 2, *word)? == 0
            && byte_result(select, ret, 8, 10))
        .then_some(Guarded::Range(*word, lo, hi));
    }
    let [guard, short, select, ret] = body else {
        return None;
    };
    let Ty::Int(word @ (U16 | U32 | U64)) = &f.locals.get(1)?.ty else {
        return None;
    };
    match (f.params.len(), f.locals.len()) {
        (2, 6) if *ty(0) == Ty::Int(U8) => {
            // flag == 0 || word == K. Zero denotes an absent or short
            // word in the prefix entry, so it cannot also be the key.
            let ([skip], [compare, save]) = branches(short, 2)? else {
                return None;
            };
            let key = literal(compare, 4, BinOp::Eq, 1, *word)?;
            (key != 0
                && literal(guard, 2, BinOp::Eq, 0, U8)? == 0
                && binding(skip, 3, Rvalue::Use(Const(ConstVal::Bool(true))))
                && binding(save, 3, Rvalue::Use(local(4)))
                && byte_result(select, ret, 3, 5))
            .then_some(Guarded::Prefix(*word, key))
        }
        (3, 8) if ty(0) == ty(1) && *ty(2) == Ty::Int(U8) => {
            // flag == 1 && x <= y / K. Require the division and comparison
            // to be the entire taken arm and the other arm to store false.
            let ([divide, compare, save], [skip]) = branches(short, 3)? else {
                return None;
            };
            let divisor = literal(divide, 5, BinOp::Div, 1, *word)?;
            let le = Rvalue::Binary {
                op: BinOp::Le,
                lhs: local(0),
                rhs: local(5),
            };
            (divisor > 0
                && literal(guard, 3, BinOp::Eq, 2, U8)? == 1
                && binding(compare, 6, le)
                && binding(save, 4, Rvalue::Use(local(6)))
                && binding(skip, 4, Rvalue::Use(Const(ConstVal::Bool(false))))
                && byte_result(select, ret, 4, 7))
            .then_some(Guarded::Quotient(*word, divisor))
        }
        _ => None,
    }
}

impl Guarded {
    pub(super) fn emit(self, name: &str, code: &mut Code) {
        code.line("#[inline(always)]");
        code.line("#[allow(dead_code)]");
        match self {
            Self::Prefix(word, key) => {
                let width = word.bits() / 8;
                let ty = word.name();
                code.begin(&format!("pub fn prefix_{name}<'a>(v0: bool, v1: impl FnOnce() -> Option<&'a [u8]>) -> bool"));
                // Share one copy of the comparison across the callers that
                // leave it out of line. A loop testing many slices needs it
                // inline to keep the key in a register, so only hint.
                code.line("#[inline]");
                code.begin("fn matches(b: &[u8]) -> bool");
                code.line(format!(
                    "b.first_chunk::<{width}>().is_some_and(|h| *h == {key}{ty}.to_be_bytes())"
                ));
                code.end();
                code.line("!v0 || v1().is_some_and(matches)");
            }
            Self::Quotient(word, divisor) => {
                let ty = word.name();
                code.begin(&format!(
                    "pub fn predicate_{name}(v0: {ty}, v1: {ty}, v2: bool) -> bool"
                ));
                code.line(format!("v2 && v0 <= v1 / {divisor}{ty}"));
            }
            Self::Range(word, lo, hi) => {
                let ty = word.name();
                code.begin(&format!(
                    "pub fn predicate_{name}(v0: {ty}, v1: bool, v2: {ty}) -> bool"
                ));
                // The literal comparisons are pure and total, so the flag
                // can reject before the caller loads either word.
                code.line(format!(
                    "!v1 && ({lo}{ty}..={hi}{ty}).contains(&v0) && v2 != 0"
                ));
            }
        }
        code.end();
    }
}
