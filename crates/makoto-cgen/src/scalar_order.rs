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

// Two records passed as (flag, keys..., flag, keys...). A bool supplies
// precisely 0 or 1 for a leading byte. Arbitrary bytes still use the
// original export, where 1 and 2 need not compare equal.
pub(super) struct Flagged(Vec<IntTy>);

pub(super) fn flagged(f: &Func, body: &[Stmt]) -> Option<Flagged> {
    let n = f.params.len();
    let width = n / 2;
    // Rust implements tuple ordering through arity twelve.
    if !(2..=12).contains(&width)
        || width * 2 != n
        || f.ret != Ty::Int(IntTy::U8)
        || body.len() != 2 * n + 1
        || f.locals.len() != body.len()
        || f.params
            .iter()
            .enumerate()
            .any(|(i, p)| p.local.index() != i || p.mode != ParamMode::Value)
    {
        return None;
    }
    let byte = |v| int(v, IntTy::U8);
    let result = LocalId((2 * n) as u32);
    let mut fields = Vec::with_capacity(width);
    for i in 0..width {
        let Ty::Int(t) = f.locals[i].ty else {
            return None;
        };
        if t.is_wide() || (i == 0 && t != IntTy::U8) || f.locals[width + i].ty != Ty::Int(t) {
            return None;
        }
        fields.push(t);
        let a = Copy(LocalId(i as u32));
        let b = Copy(LocalId((width + i) as u32));
        let [lt, low, gt, high] = &body[4 * i..4 * i + 4] else {
            return None;
        };
        let less = LocalId((n + 2 * i) as u32);
        let more = LocalId(less.0 + 1);
        let ([ret], []) = arms(low, less)? else {
            return None;
        };
        if binary(lt, BinOp::Lt, a.clone(), b.clone())? != less
            || !returns(ret, byte(0))
            || binary(gt, BinOp::Gt, a, b)? != more
        {
            return None;
        }
        match arms(high, more)? {
            ([hi], [eq])
                if i + 1 == width && bind(hi, result, byte(2)) && bind(eq, result, byte(1)) => {}
            ([hi], []) if i + 1 < width && returns(hi, byte(2)) => {}
            _ => return None,
        }
    }
    returns(body.last()?, Copy(result)).then_some(Flagged(fields))
}

impl Flagged {
    pub(super) fn emit(&self, code: &mut Code, name: &str) {
        let width = self.0.len();
        let args = self
            .0
            .iter()
            .cycle()
            .take(2 * width)
            .enumerate()
            .map(|(i, t)| {
                let ty = if i % width == 0 { "bool" } else { t.name() };
                format!("v{i}: {ty}")
            })
            .collect::<Vec<_>>()
            .join(", ");
        code.line("#[inline(always)]");
        code.line("#[allow(dead_code, clippy::too_many_arguments)]");
        code.begin(&format!(
            "pub fn flag_order_{name}({args}) -> ::core::cmp::Ordering"
        ));
        // Preserve the native tuple comparison, including the short path
        // for unequal leading flags. Independent comparisons can induce
        // eager payload loads even when the flags decide the result.
        let tuple = |start| {
            (start..start + width)
                .map(|i| format!("v{i}"))
                .collect::<Vec<_>>()
                .join(", ")
        };
        code.line(format!("({}).cmp(&({}))", tuple(0), tuple(width)));
        code.end();
    }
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

// An equality guard chooses which of two integer keys to rank. Match both
// complete arms, including the value arguments and the common result slot.
fn rank_call(block: &[Stmt], args: [LocalId; 2], dst: LocalId) -> Option<FnId> {
    let [call, save] = block else { return None };
    let Call {
        dst: Some(local),
        callee: Callee::Fn(id),
        args: actual,
        ghost_args,
    } = &call.kind
    else {
        return None;
    };
    (*local == dst
        && ghost_args.is_empty()
        && actual.as_slice() == args.map(|arg| Arg::Value(Copy(arg)))
        && bind(save, LocalId(5), Copy(dst)))
    .then_some(*id)
}

pub(super) fn pair(program: &Program, f: &Func, body: &[Stmt]) -> Option<Order> {
    let [eq, branch, ret] = body else { return None };
    if f.params.len() != 4
        || f.locals.len() != 8
        || f.params.iter().enumerate().any(|(i, p)| {
            p.local.index() != i || p.mode != ParamMode::Value || f.locals[i].ty != f.locals[0].ty
        })
        || binary(eq, BinOp::Eq, Copy(LocalId(0)), Copy(LocalId(2)))? != LocalId(4)
        || !returns(ret, Copy(LocalId(5)))
    {
        return None;
    }
    let (tie, different) = arms(branch, LocalId(4))?;
    let id = rank_call(tie, [LocalId(1), LocalId(3)], LocalId(6))?;
    if rank_call(different, [LocalId(0), LocalId(2)], LocalId(7))? != id {
        return None;
    }
    let cmp = program.fns.get(id.index())?;
    if cmp.partial
        || cmp.clear_registers
        || !cmp.effects.is_empty()
        || cmp.trait_contract.is_some()
        || !cmp.decreases.is_empty()
        || !cmp.requires.is_empty()
    {
        return None;
    }
    let order = recognize(cmp, cmp.body.as_deref()?)?;
    (!order.reverse_low && f.locals[0].ty == Ty::Int(order.input) && f.ret == cmp.ret)
        .then_some(order)
}

impl Order {
    // Provide the native order when the rank is a direct comparison of
    // the inputs. A transformed low half must keep its own key mapping.
    pub(super) fn emit_ordering(&self, code: &mut Code, name: &str) {
        if self.reverse_low {
            return;
        }
        let ty = self.input.name();
        code.line("#[inline(always)]");
        code.line("#[allow(dead_code)]");
        code.begin(&format!(
            "pub fn ordering_{name}(v0: {ty}, v1: {ty}) -> ::core::cmp::Ordering"
        ));
        code.line("v0.cmp(&v1)");
        code.end();
    }

    fn select_pair(&self, code: &mut Code) {
        // All four operands are already values. Select the decisive keys
        // before comparing, so a mixed tie pattern can use conditional moves.
        code.line("let tied = v0 == v2;");
        code.line("let left = if tied { v1 } else { v0 };");
        code.line("let right = if tied { v3 } else { v2 };");
    }

    // None represents repeating each first word as its own last word.
    // The order of (a,a) and (b,b) is exactly the order of a and b.
    pub(super) fn emit_optional_tail(&self, code: &mut Code, name: &str) {
        let t = self.input.name();
        code.line("#[inline(always)]");
        code.begin(&format!(
            "pub fn ordering_{name}(v0: {t}, v2: {t}, tails: Option<({t}, {t})>) -> ::core::cmp::Ordering"
        ));
        code.line("let Some((v1, v3)) = tails else { return v0.cmp(&v2); };");
        self.select_pair(code);
        code.line("left.cmp(&right)");
        code.end();
    }

    // The same order for a caller that has yet to read the last words. They
    // are arguments of the tie arm alone, so unequal first words decide the
    // order without them. The entry has no fault or effect of its own, and
    // `FnOnce` cannot run twice. Neither form is always the faster one. This
    // one saves a read and branches on the tie. The selection above reads
    // both words and has no such branch.
    pub(super) fn emit_lazy_tail(&self, code: &mut Code, name: &str) {
        let t = self.input.name();
        code.line("#[inline(always)]");
        code.line("#[allow(dead_code)]");
        code.begin(&format!(
            "pub fn lazy_ordering_{name}(v0: {t}, v2: {t}, tails: Option<impl FnOnce() -> ({t}, {t})>) -> ::core::cmp::Ordering"
        ));
        code.line("let order = v0.cmp(&v2);");
        code.line("let Some(tails) = tails else { return order; };");
        code.line("if order.is_ne() { return order; }");
        code.line("let (v1, v3) = tails();");
        code.line("v1.cmp(&v3)");
        code.end();
    }

    pub(super) fn emit_pair(&self, code: &mut Code) {
        self.select_pair(code);
        code.line(format!(
            "(left.cmp(&right) as i8 + {}) as {}",
            self.equal,
            self.result.name()
        ));
    }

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
