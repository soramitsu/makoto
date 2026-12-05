//! In addition to the large C operand/predicate matrix, pass boundary operations through
//! the public Core emitter. Make a mismatch observable in both generation modes.
use super::fixtures::*;
use makoto_core::*;

fn result(f: &mut Function, ty: IntTy, op: BinOp, a: i128, b: i128, expected: i128) {
    let rhs_ty = if op.is_shift() { IntTy::U32 } else { ty };
    let expr = binary(op, int(a, ty), int(b, rhs_ty));
    let (result_ty, value) = if op.is_comparison() {
        (Ty::Bool, Operand::Const(ConstVal::Bool(expected != 0)))
    } else {
        (Ty::Int(ty), int(expected, ty))
    };
    let slot = f.bind(result_ty, expr);
    f.eq(copy(slot), value);
}

pub(crate) fn all_integer_instructions() -> Program {
    use BinOp::*;
    let mut main = Function::new("main", Ty::Int(IntTy::U8));
    for ty in IntTy::ALL {
        let lo = ty.min();
        let hi = ty.max();
        let w = i128::from(ty.bits());
        for (op, a, b, want) in [
            (Add, hi - 1, 1, hi),
            (Sub, lo + 1, 1, lo),
            (Mul, hi / 2, 2, hi - 1),
            (AddWrap, hi, 1, lo),
            (SubWrap, lo, 1, hi),
            (MulWrap, hi, hi, 1),
            (
                Div,
                if ty.signed() { -7 } else { 7 },
                3,
                if ty.signed() { -2 } else { 2 },
            ),
            (
                Rem,
                if ty.signed() { -7 } else { 7 },
                3,
                if ty.signed() { -1 } else { 1 },
            ),
            (
                Shl,
                if ty.signed() { -1 } else { 1 },
                w - 1,
                if ty.signed() { lo } else { 1i128 << (w - 1) },
            ),
            (ShlWrap, hi, w - 1, ty.wrap(1i128 << (w - 1))),
            (
                Shr,
                if ty.signed() { lo } else { hi },
                w - 1,
                if ty.signed() { -1 } else { 1 },
            ),
            (BitAnd, hi, 0, 0),
            (BitOr, lo, hi, if ty.signed() { -1 } else { hi }),
            (BitXor, hi, hi - 1, 1),
            (Eq, lo, lo, 1),
            (Ne, lo, hi, 1),
            (Lt, lo, hi, 1),
            (Le, lo, lo, 1),
            (Gt, hi, lo, 1),
            (Ge, lo, hi, 0),
        ] {
            result(&mut main, ty, op, a, b, want);
        }
        for (op, a, expected) in [(UnOp::BitNot, hi, lo), (UnOp::Neg, lo + 1, hi)] {
            if op == UnOp::Neg && !ty.signed() {
                continue;
            }
            let actual = main.bind(
                Ty::Int(ty),
                Rvalue::Unary {
                    op,
                    arg: int(a, ty),
                },
            );
            main.eq(copy(actual), int(expected, ty));
        }

        for to in IntTy::ALL {
            for (wrapping, a) in [
                (true, lo),
                (true, hi),
                (false, lo.max(to.min())),
                (false, hi.min(to.max())),
            ] {
                let actual = main.bind(
                    Ty::Int(to),
                    Rvalue::Cast {
                        arg: int(a, ty),
                        to,
                        wrapping,
                    },
                );
                main.eq(copy(actual), int(to.wrap(a), to));
            }
        }
    }
    main.push(ret(Some(byte(173))));
    standalone(main.finish())
}
