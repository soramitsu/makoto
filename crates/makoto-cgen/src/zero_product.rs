//! A zero multiplier can make an early return redundant. The other factor
//! will now run on that path, so prove both that it is safe to evaluate
//! there and that the result must still be zero.
use super::{bit_width, saturating};
use makoto_core::{Operand::*, StmtKind::*, *};

pub(super) fn without_guard<'a>(program: &Program, f: &Func, body: &'a [Stmt]) -> &'a [Stmt] {
    if widened_product(f, body) || zero_path(program, f, body) == Some(0) {
        &body[2..]
    } else {
        body
    }
}

// The inline emitter uses wrapping_sub. For a positive input it gives
// the checked predecessor. At zero its result is the largest input word,
// but the other widened factor is zero, so the product and any valid
// constant right shift of it are both zero. This reasoning is specific
// to the Rust release emitter, not a rewrite of checked Core.
fn widened_product(f: &Func, body: &[Stmt]) -> bool {
    use saturating::{binary, cast, clamp, local, returns};
    let [test, exit, left, dec, right, mul, tail @ ..] = body else {
        return false;
    };
    let [param] = f.params.as_slice() else {
        return false;
    };
    let (Ty::Int(input), Ty::Int(wide)) = (&f.locals[0].ty, &f.ret) else {
        return false;
    };
    let (input, wide) = (*input, *wide);
    if param.mode != ParamMode::Value
        || param.local != LocalId(0)
        || input.signed()
        || wide.signed()
        || wide.bits() < 2 * input.bits()
        || !binary(test, 1, BinOp::Eq, local(0), Const(ConstVal::int(0, input)))
        || !clamp(exit, 1, Const(ConstVal::int(0, wide)))
        || !cast(left, 2, 0, wide)
        || !binary(dec, 3, BinOp::Sub, local(0), Const(ConstVal::int(1, input)))
        || !cast(right, 4, 3, wide)
        || !binary(mul, 5, BinOp::MulWrap, local(2), local(4))
    {
        return false;
    }
    match tail {
        [ret] => f.locals.len() == 6 && returns(ret, local(5)),
        [shift, ret] if f.locals.len() == 7 && returns(ret, local(6)) => {
            let Let {
                dst: LocalId(6),
                rv:
                    Rvalue::Binary {
                        op: BinOp::Shr,
                        lhs: Copy(LocalId(5)),
                        rhs: Const(k),
                    },
            } = &shift.kind
            else {
                return false;
            };
            matches!(k.as_int(), Some((n, IntTy::U32)) if (0..i128::from(wide.bits())).contains(&n))
        }
        _ => false,
    }
}

// On the guarded path x is zero, and all other unsigned values are in
// [0, upper]. Track only the upper endpoint through straight-line code.
// Refuse any unrecognized statement, including loads, stores and division.
fn zero_path(program: &Program, f: &Func, body: &[Stmt]) -> Option<i128> {
    let [test, branch, steps @ .., ret] = body else {
        return None;
    };
    let Ty::Int(ty) = f.ret else { return None };
    let Let {
        dst: flag,
        rv:
            Rvalue::Binary {
                op: BinOp::Eq,
                lhs: Copy(x),
                rhs,
            },
    } = &test.kind
    else {
        return None;
    };
    let If {
        cond,
        then_block,
        else_block,
    } = &branch.kind
    else {
        return None;
    };
    let [stop] = then_block.as_slice() else {
        return None;
    };
    if ty.signed()
        || ty.is_wide()
        || *rhs != Const(ConstVal::int(0, ty))
        || *cond != Copy(*flag)
        || stop.kind
            != (Return {
                value: Some(rhs.clone()),
            })
        || !else_block.is_empty()
        || flag.index() != f.params.len()
        || f.params.iter().enumerate().any(|(i, p)| {
            p.mode != ParamMode::Value || p.local.index() != i || f.locals[i].ty != f.ret
        })
    {
        return None;
    }
    let max = ty.max();
    let mut upper = vec![Some(max); f.params.len()];
    *upper.get_mut(x.index())? = Some(0);
    upper.push(None); // The removed test must not be read in the suffix.
    for step in steps {
        let bound = |op: &Operand| match op {
            Copy(id) => *upper.get(id.index())?,
            Const(c) => {
                let (n, t) = c.as_int()?;
                (t == ty && n >= 0).then_some(n)
            }
            _ => None,
        };
        let (dst, high) = match &step.kind {
            Let {
                dst,
                rv: Rvalue::Use(a),
            } => (dst, bound(a)?),
            Let {
                dst,
                rv: Rvalue::Binary { op, lhs, rhs },
            } => {
                let (a, b) = (bound(lhs)?, bound(rhs)?);
                let high = match op {
                    BinOp::Add => a.checked_add(b)?,
                    BinOp::Mul => a.checked_mul(b)?,
                    _ => return None,
                };
                (dst, high)
            }
            Call {
                dst: Some(dst),
                callee: Callee::Fn(id),
                args,
                ghost_args,
            } => {
                let callee = program.func(*id);
                if !ghost_args.is_empty()
                    || !callee.requires.is_empty()
                    || !callee.effects.is_empty()
                    || callee.partial
                    || callee.trait_contract.is_some()
                    || callee.ret != f.ret
                {
                    return None;
                }
                let code = callee.body.as_deref()?;
                let high = match args.as_slice() {
                    [Arg::Value(a)] if bit_width::recognize(callee, code) => {
                        bound(a)?;
                        i128::from(ty.bits())
                    }
                    [Arg::Value(a), Arg::Value(b)]
                        if saturating::recognize(callee, code) == Some("saturating_mul") =>
                    {
                        bound(a)?.saturating_mul(bound(b)?).min(max)
                    }
                    _ => return None,
                };
                (dst, high)
            }
            _ => return None,
        };
        if high > max || dst.index() != upper.len() || f.locals[dst.index()].ty != f.ret {
            return None;
        }
        upper.push(Some(high));
    }
    let Return {
        value: Some(Copy(result)),
    } = ret.kind
    else {
        return None;
    };
    *upper.get(result.index())?
}
