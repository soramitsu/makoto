//! Preserve scalar choices as native operations through inlining.
use super::bounded_product::branches;
use super::saturating::{binary, binding, local, returns};
use super::Code;
use makoto_core::*;

pub(super) enum Selection {
    Minimum,
    Tags(u8),
}

pub(super) fn recognize(f: &Func, body: &[Stmt]) -> Option<Selection> {
    let Ty::Int(word) = f.ret else { return None };
    if word.is_wide()
        || f.params.len() != 2
        || f.params.iter().enumerate().any(|(i, p)| {
            p.mode != ParamMode::Value || p.local.index() != i || f.locals[i].ty != f.ret
        })
    {
        return None;
    }
    match body {
        [test, select, ret] if f.locals.len() == 4 => {
            let ([yes], [no]) = branches(select, 2)? else {
                return None;
            };
            // Expose the same minimum as a native caller. In particular a
            // selection between the two implementations can disappear.
            (binary(test, 2, BinOp::Lt, local(0), local(1))
                && binding(yes, 3, Rvalue::Use(local(0)))
                && binding(no, 3, Rvalue::Use(local(1)))
                && returns(ret, local(3)))
            .then_some(Selection::Minimum)
        }
        [first, guard, second, select, ret] if word == IntTy::U8 && f.locals.len() == 5 => {
            let ([early], []) = branches(guard, 2)? else {
                return None;
            };
            let ([yes], [no]) = branches(select, 3)? else {
                return None;
            };
            let byte = |n| Operand::Const(ConstVal::int(n, IntTy::U8));
            let StmtKind::Let {
                dst: LocalId(4),
                rv: Rvalue::Use(Operand::Const(base)),
            } = &no.kind
            else {
                return None;
            };
            let (base, IntTy::U8) = base.as_int()? else {
                return None;
            };
            // Adjacent descending tags are base - bool. Normalize *before*
            // subtraction so arbitrary nonzero bytes all choose the low tag.
            // For callers passing u8::from(bool) this conversion cancels.
            ((1..=255).contains(&base)
                && binary(first, 2, BinOp::Ne, local(0), byte(0))
                && returns(early, byte(0))
                && binary(second, 3, BinOp::Ne, local(1), byte(0))
                && binding(yes, 4, Rvalue::Use(byte(base - 1)))
                && returns(ret, local(4)))
            .then_some(Selection::Tags(base as u8))
        }
        _ => None,
    }
}

impl Selection {
    pub(super) fn emit(&self, output: &mut Code) {
        match self {
            Self::Minimum => output.line("v0.min(v1)"),
            Self::Tags(base) => output.line(format!(
                "if v0 != 0 {{ 0 }} else {{ {base} - u8::from(v1 != 0) }}"
            )),
        }
    }

    // Keep the two decisions visible when the caller branches on the result.
    // Each bool denotes the original byte's nonzero test.
    pub(super) fn emit_flags(&self, code: &mut Code, name: &str) {
        let Self::Tags(base) = self else { return };
        code.line("#[inline(always)]");
        code.line("#[allow(dead_code)]");
        code.begin(&format!("pub fn flags_{name}(v0: bool, v1: bool) -> u8"));
        code.line(format!(
            "if v0 {{ 0 }} else if v1 {{ {} }} else {{ {base} }}",
            base - 1
        ));
        code.end();
    }
}
