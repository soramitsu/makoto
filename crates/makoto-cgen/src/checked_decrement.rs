//! Optional results for total unsigned decrements. Match both exits and
//! the complete guard before eliding the conversion back from the scalar.
use super::bounded_product::branches;
use super::saturating::{binary, binding, clamp, local, returns};
use super::Code;
use makoto_core::{Operand::Const, *};

pub(super) enum Decrement {
    // An unsigned MAX fallback cannot collide with a positive decrement.
    Checked(IntTy, i128),
    // The input is returned unchanged if any guard fails.
    Reduced(IntTy),
}

pub(super) fn recognize(f: &Func, body: &[Stmt]) -> Option<Decrement> {
    let Ty::Int(word) = f.ret else { return None };
    if word.signed()
        || word.is_wide()
        || f.params.iter().enumerate().any(|(i, p)| {
            p.mode != ParamMode::Value || p.local.index() != i || f.locals[i].ty != f.ret
        })
    {
        return None;
    }
    let num = |n| Const(ConstVal::int(n, word));
    match body {
        [test, branch, sub, ret] if f.params.len() == 1 && f.locals.len() == 3 => {
            let StmtKind::Let {
                rv: Rvalue::Binary { rhs: Const(c), .. },
                ..
            } = &test.kind
            else {
                return None;
            };
            let (amount, _) = c.as_int()?;
            ((1..=word.max()).contains(&amount)
                && binary(test, 1, BinOp::Lt, local(0), num(amount))
                && clamp(branch, 1, num(word.max()))
                && binary(sub, 2, BinOp::Sub, local(0), num(amount))
                && returns(ret, local(2)))
            .then_some(Decrement::Checked(word, amount))
        }
        [test, first, second, branch, sub, ret] if f.params.len() == 3 && f.locals.len() == 9 => {
            // x == 0 || y != x || z == 0, including both short-circuit joins.
            let ([skip_y], [cmp_y, use_y]) = branches(first, 3)? else {
                return None;
            };
            let ([skip_z], [cmp_z, use_z]) = branches(second, 4)? else {
                return None;
            };
            let yes = || Rvalue::Use(Const(ConstVal::Bool(true)));
            (binary(test, 3, BinOp::Eq, local(0), num(0))
                && binding(skip_y, 4, yes())
                && binary(cmp_y, 5, BinOp::Ne, local(1), local(0))
                && binding(use_y, 4, Rvalue::Use(local(5)))
                && binding(skip_z, 6, yes())
                && binary(cmp_z, 7, BinOp::Eq, local(2), num(0))
                && binding(use_z, 6, Rvalue::Use(local(7)))
                && clamp(branch, 6, local(2))
                && binary(sub, 8, BinOp::Sub, local(2), num(1))
                && returns(ret, local(8)))
            .then_some(Decrement::Reduced(word))
        }
        _ => None,
    }
}

impl Decrement {
    pub(super) fn emit(self, code: &mut Code, name: &str) {
        code.line("#[inline(always)]");
        code.line("#[allow(dead_code)]");
        match self {
            Self::Checked(word, amount) => {
                let t = word.name();
                code.begin(&format!("pub fn checked_{name}(v0: {t}) -> Option<{t}>"));
                code.line(format!("v0.checked_sub({amount}{t})"));
            }
            Self::Reduced(word) => {
                let t = word.name();
                code.begin(&format!(
                    "pub fn reduced_{name}(v0: {t}, v1: {t}, v2: {t}) -> Option<{t}>"
                ));
                code.line("(v0 != 0 && v1 == v0 && v2 != 0).then_some(v2.wrapping_sub(1))");
            }
        }
        code.end();
    }
}
