//! Preserve three-way comparisons and stable minimum selection as native
//! operations in inline Rust. Match executable Core, never names or proofs.
use super::Code;
use makoto_core::{Operand::*, StmtKind::*, *};

fn int(n: i128, ty: IntTy) -> Operand {
    Const(ConstVal::int(n, ty))
}

fn binary(stmt: &Stmt, op: BinOp, lhs: Operand, rhs: Operand) -> Option<LocalId> {
    let Let { dst, rv } = &stmt.kind else {
        return None;
    };
    (*rv == Rvalue::Binary { op, lhs, rhs }).then_some(*dst)
}

fn bind(stmt: &Stmt, dst: LocalId, value: Operand) -> bool {
    stmt.kind
        == Let {
            dst,
            rv: Rvalue::Use(value),
        }
}

fn arms(stmt: &Stmt, test: LocalId) -> Option<(&[Stmt], &[Stmt])> {
    let If {
        cond,
        then_block,
        else_block,
    } = &stmt.kind
    else {
        return None;
    };
    (*cond == Copy(test)).then_some((then_block, else_block))
}

fn returns(stmt: &Stmt, value: Operand) -> bool {
    stmt.kind == Return { value: Some(value) }
}

// Reverse only the low half of an unsigned range, leaving the high half
// unchanged. Check all destinations as well as the exact split and limit.
fn reversed_half(block: &[Stmt], input: LocalId, base: u32, ty: IntTy) -> Option<LocalId> {
    let [test, branch, save] = block else {
        return None;
    };
    let split = 1i128 << (ty.bits() - 1);
    let flag = binary(test, BinOp::Lt, Copy(input), int(split, ty))?;
    let ([sub], [pass]) = arms(branch, flag)? else {
        return None;
    };
    let key = binary(sub, BinOp::Sub, int(split - 1, ty), Copy(input))?;
    let dst = LocalId(base + 2);
    (flag == LocalId(base)
        && key == LocalId(base + 1)
        && bind(pass, key, Copy(input))
        && bind(save, dst, Copy(key)))
    .then_some(dst)
}

pub(super) struct Order {
    input: IntTy,
    result: IntTy,
    reverse_low: bool,
    equal: i128,
}

pub(super) fn recognize(f: &Func, body: &[Stmt]) -> Option<Order> {
    let [a, b] = f.params.as_slice() else {
        return None;
    };
    let (Ty::Int(input), Ty::Int(result)) = (&f.locals.first()?.ty, &f.ret) else {
        return None;
    };
    if a.local != LocalId(0)
        || b.local != LocalId(1)
        || a.mode != ParamMode::Value
        || b.mode != ParamMode::Value
        || f.locals[1].ty != Ty::Int(*input)
        || result.signed()
    {
        return None;
    }
    let (x, y, tail, base) = match body.len() {
        3 => (a.local, b.local, body, 2),
        9 if !input.signed() && !input.is_wide() => (
            reversed_half(&body[..3], a.local, 2, *input)?,
            reversed_half(&body[3..6], b.local, 5, *input)?,
            &body[6..],
            8,
        ),
        _ => return None,
    };
    // Both joins must produce consecutive unsigned ranks. Requiring the
    // canonical temporaries rules out overwriting an operand or the result.
    let [lt, choose, ret] = tail else { return None };
    let less = binary(lt, BinOp::Lt, Copy(x), Copy(y))?;
    let ([lo], [eq, branch, join]) = arms(choose, less)? else {
        return None;
    };
    let same = binary(eq, BinOp::Eq, Copy(x), Copy(y))?;
    let ([mid], [hi]) = arms(branch, same)? else {
        return None;
    };
    let outer = LocalId(base + 1);
    let inner = LocalId(base + 3);
    if f.locals.len() != base as usize + 4
        || less != LocalId(base)
        || same != LocalId(base + 2)
        || !bind(join, outer, Copy(inner))
        || !returns(ret, Copy(outer))
    {
        return None;
    }
    let equal = [1, 2].into_iter().find(|&n| {
        bind(lo, outer, int(n - 1, *result))
            && bind(mid, inner, int(n, *result))
            && bind(hi, inner, int(n + 1, *result))
    })?;
    Some(Order {
        input: *input,
        result: *result,
        reverse_low: base == 8,
        equal,
    })
}

impl Order {
    pub(super) fn emit(&self, code: &mut Code) {
        let cmp = if self.reverse_low {
            // In signed descending order the low half already sorts first
            // and in reverse. Flip only the nonsign bits in the high half
            // to restore their ascending order. An arithmetic shift gives
            // an all-ones mask precisely for that half.
            let bits = self.input.bits();
            let u = self.input.name();
            for v in ["v0", "v1"] {
                code.line(format!(
                    "let {v} = ({v} ^ ((({v} as i{bits} >> {}) as {u}) >> 1)) as i{bits};",
                    bits - 1
                ));
            }
            "v1.cmp(&v0)"
        } else {
            "v0.cmp(&v1)"
        };
        code.line(format!(
            "({cmp} as i8 + {}) as {}",
            self.equal,
            self.result.name()
        ));
    }
}

pub(super) struct Minimum {
    values: [LocalId; 3],
    out: LocalId,
    result: IntTy,
}

fn choice(block: &[Stmt], value: LocalId, rank: i128, ty: IntTy) -> Option<LocalId> {
    let [store, ret] = block else { return None };
    let Assign {
        place,
        src: Copy(id),
    } = &store.kind
    else {
        return None;
    };
    (place.proj.is_empty() && *id == value && returns(ret, int(rank, ty))).then_some(place.local)
}

// Match only the final selection. The original prefix computes all three
// values in source order, including any calls and checked arithmetic.
pub(super) fn minimum<'a>(f: &Func, body: &'a [Stmt]) -> Option<(&'a [Stmt], Minimum)> {
    let [prefix @ .., ab, both, first, bc, second, _, _] = body else {
        return None;
    };
    let Ty::Int(result) = f.ret else { return None };
    let Let {
        dst,
        rv:
            Rvalue::Binary {
                op: BinOp::Le,
                lhs: Copy(a),
                rhs: Copy(b),
            },
    } = ab.kind
    else {
        return None;
    };
    let ([ac, yes], [no]) = arms(both, dst)? else {
        return None;
    };
    let Let {
        dst: joined,
        rv: Rvalue::Use(Const(ConstVal::Bool(false))),
    } = no.kind
    else {
        return None;
    };
    let Let {
        rv: Rvalue::Binary { rhs: Copy(c), .. },
        ..
    } = ac.kind
    else {
        return None;
    };
    let test = binary(ac, BinOp::Le, Copy(a), Copy(c))?;
    let (left, []) = arms(first, joined)? else {
        return None;
    };
    let (middle, []) = arms(second, binary(bc, BinOp::Le, Copy(b), Copy(c))?)? else {
        return None;
    };
    let out = choice(left, a, 0, result)?;
    if !bind(yes, joined, Copy(test))
        || choice(middle, b, 1, result)? != out
        || choice(&body[body.len() - 2..], c, 2, result)? != out
        || !matches!(f.locals[out.index()].ty, Ty::Int(_))
        || !f
            .params
            .iter()
            .any(|p| p.local == out && p.mode == ParamMode::RefMut)
        || f.params
            .iter()
            .any(|p| p.mode != ParamMode::Value && [a, b, c].contains(&p.local))
    {
        return None;
    }
    Some((
        prefix,
        Minimum {
            values: [a, b, c],
            out,
            result,
        },
    ))
}

impl Minimum {
    pub(super) fn emit(&self, code: &mut Code) {
        let [a, b, c] = self.values.map(|v| v.0);
        let ty = self.result.name();
        // Strict improvements retain the earliest index on all ties.
        code.line(format!(
            "let best = if v{b} < v{a} {{ (1{ty}, v{b}) }} else {{ (0{ty}, v{a}) }};"
        ));
        code.line(format!(
            "let best = if v{c} < best.1 {{ (2{ty}, v{c}) }} else {{ best }};"
        ));
        code.line(format!("*v{} = best.1;", self.out.0));
        code.line("best.0");
    }
}
