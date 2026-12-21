//! Whole-slice lexicographic order, encoded as less = 0, equal = 1, greater = 2.
//! Match the entire executable definition, including the short-circuit guard
//! and both prefix cases. Neither the function name nor its contracts are used.
use super::Code;
use makoto_core::{Operand::*, StmtKind::*, *};
use std::collections::BTreeSet;

fn binding(stmt: &Stmt, expected: Rvalue) -> Option<LocalId> {
    let Let { dst, rv } = &stmt.kind else {
        return None;
    };
    (*rv == expected).then_some(*dst)
}

fn binary(stmt: &Stmt, op: BinOp, x: LocalId, y: LocalId) -> Option<LocalId> {
    binding(
        stmt,
        Rvalue::Binary {
            op,
            lhs: Copy(x),
            rhs: Copy(y),
        },
    )
}

fn in_bounds(len: &Stmt, test: &Stmt, i: LocalId, slice: LocalId) -> Option<LocalId> {
    let end = binding(len, Rvalue::Len(Place::local(slice)))?;
    binary(test, BinOp::Lt, i, end)
}

fn byte(check: &Stmt, load: &Stmt, i: LocalId, slice: LocalId) -> Option<LocalId> {
    let BoundsCheck { dst, index, place } = &check.kind else {
        return None;
    };
    if *index != Copy(i) || *place != Place::local(slice) {
        return None;
    }
    binding(
        load,
        Rvalue::Load(Place {
            local: slice,
            proj: vec![Proj::Index(*dst)],
        }),
    )
}

fn returns(stmt: &Stmt, value: i128) -> bool {
    stmt.kind
        == Return {
            value: Some(Const(ConstVal::int(value, IntTy::U8))),
        }
}

fn exit(stmt: &Stmt, test: LocalId, value: i128) -> Option<()> {
    let If {
        cond,
        then_block,
        else_block,
    } = &stmt.kind
    else {
        return None;
    };
    let [ret] = then_block.as_slice() else {
        return None;
    };
    (*cond == Copy(test) && else_block.is_empty() && returns(ret, value)).then_some(())
}

struct Scan<'a> {
    slices: [LocalId; 2],
    cursor: LocalId,
    tests: &'a [Stmt],
    tail: &'a [Stmt],
}

fn scan<'a>(f: &Func, stmts: &'a [Stmt], result: IntTy) -> Option<Scan<'a>> {
    let [left, right] = f.params.as_slice() else {
        return None;
    };
    let (a, b) = (left.local, right.local);
    let bytes = Ty::Slice(Box::new(Ty::Int(IntTy::U8)));
    if !f.effects.is_empty()
        || f.ret != Ty::Int(result)
        || a == b
        || f.params
            .iter()
            .any(|p| p.mode != ParamMode::Ref || f.locals[p.local.index()].ty != bytes)
    {
        return None;
    }
    let [init, scan, tail @ ..] = stmts else {
        return None;
    };
    let i = binding(init, Rvalue::Use(Const(ConstVal::int(0, IntTy::Usize))))?;
    if f.locals[i.index()].ty != Ty::Int(IntTy::Usize) || !f.locals[i.index()].mutable {
        return None;
    }
    let While {
        head, cond, body, ..
    } = &scan.kind
    else {
        return None;
    };
    let [la, lt, branch] = head.as_slice() else {
        return None;
    };
    let If {
        cond: first,
        then_block,
        else_block,
    } = &branch.kind
    else {
        return None;
    };
    let [lb, rt, yes] = then_block.as_slice() else {
        return None;
    };
    let [no] = else_block.as_slice() else {
        return None;
    };
    let second = in_bounds(lb, rt, i, b)?;
    let active = binding(yes, Rvalue::Use(Copy(second)))?;
    if *first != Copy(in_bounds(la, lt, i, a)?)
        || *cond != Copy(active)
        || binding(no, Rvalue::Use(Const(ConstVal::Bool(false))))? != active
    {
        return None;
    }

    // The only joined definition is 'active' above. In particular a temporary
    // cannot overwrite the cursor, either descriptor or a pending comparison.
    let mut seen = BTreeSet::from([a, b, i]);
    for stmt in head.iter().chain(then_block).chain(body).chain(tail) {
        let (Let { dst, .. } | BoundsCheck { dst, .. }) = stmt.kind else {
            continue;
        };
        if f.locals[dst.index()].mutable || !seen.insert(dst) {
            return None;
        }
    }

    // The two guards imply that every access and the unit step are in range.
    let step = Const(ConstVal::int(1, IntTy::Usize));
    let tests = crate::parallel_loops::before_increment(body, i, &step)?;
    Some(Scan {
        slices: [a, b],
        cursor: i,
        tests,
        tail,
    })
}

// The cursor stops at the first differing byte or the end of either slice.
pub(super) fn common_prefix(f: &Func, stmts: &[Stmt]) -> Option<[LocalId; 2]> {
    let Scan {
        slices: [a, b],
        cursor: i,
        tests,
        tail,
    } = scan(f, stmts, IntTy::Usize)?;
    let ([ca, ra, cb, rb, cmp, stop], [end]) = (tests, tail) else {
        return None;
    };
    let x = byte(ca, ra, i, a)?;
    let y = byte(cb, rb, i, b)?;
    let If {
        cond,
        then_block,
        else_block,
    } = &stop.kind
    else {
        return None;
    };
    let [ret] = then_block.as_slice() else {
        return None;
    };
    let cursor = Return {
        value: Some(Copy(i)),
    };
    (*cond == Copy(binary(cmp, BinOp::Ne, x, y)?)
        && else_block.is_empty()
        && ret.kind == cursor
        && end.kind == cursor)
        .then_some([a, b])
}

pub(super) fn recognize(f: &Func, stmts: &[Stmt]) -> Option<[LocalId; 2]> {
    let Scan {
        slices: [a, b],
        cursor: i,
        mut tests,
        tail,
    } = scan(f, stmts, IntTy::U8)?;
    for (op, result) in [(BinOp::Lt, 0), (BinOp::Gt, 2)] {
        let [ca, ra, cb, rb, cmp, stop, rest @ ..] = tests else {
            return None;
        };
        let x = byte(ca, ra, i, a)?;
        let y = byte(cb, rb, i, b)?;
        exit(stop, binary(cmp, op, x, y)?, result)?;
        tests = rest;
    }
    let [la, lt, longer, lb, rt, shorter, equal] = tail else {
        return None;
    };
    exit(longer, in_bounds(la, lt, i, a)?, 2)?;
    exit(shorter, in_bounds(lb, rt, i, b)?, 0)?;
    (tests.is_empty() && returns(equal, 1)).then_some([a, b])
}

pub(super) fn emit(code: &mut Code, f: &Func, body: &[Stmt]) -> bool {
    let Some([a, b]) = recognize(f, body) else {
        return false;
    };
    code.line(format!("uint64_t na = v{}->len, nb = v{}->len;", a.0, b.0));
    code.line("size_t n = na < nb ? na : nb;");
    code.line(format!(
        "const uint8_t *a = v{}->data, *b = v{}->data;",
        a.0, b.0
    ));
    code.line("int order = 0;");
    code.begin("if (n > 16)");
    code.line("order = memcmp(a, b, n);");
    code.end();
    // Constant lengths let the host compiler use unaligned word loads. The
    // second block may overlap the first, but only after it compared equal.
    for width in [8, 4] {
        code.begin(&format!("else if (n >= {width})"));
        code.line(format!("order = memcmp(a, b, {width});"));
        code.line(format!(
            "if (!order) order = memcmp(a + (n - {width}), b + (n - {width}), {width});"
        ));
        code.end();
    }
    code.begin("else if (n >= 2)");
    code.line("order = memcmp(a, b, 2);");
    code.line("if (!order) order = (int)a[n - 1] - (int)b[n - 1];");
    code.end();
    code.line("else if (n) order = (int)a[0] - (int)b[0];");
    // C specifies only the sign of memcmp, including for the minimum int.
    code.line("int sign = order ? (order > 0) - (order < 0) : (na > nb) - (na < nb);");
    code.line("return (uint8_t)(1 + sign);");
    true
}
