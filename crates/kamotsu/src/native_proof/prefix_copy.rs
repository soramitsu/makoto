//! Reduce prefix-copy and Euclidean successor equalities to sufficient facts.
//! Every new conjunct is a goal, including bounds for the updated slot.
use ukehi::term::{app, conj, eq, infix, int, le, lt, seq_get, seq_len, Carrier, Op, Term};
use ukehi::Goal;

fn args<'a>(t: &'a Term, name: &'static str) -> Option<&'a [Term]> {
    match t {
        Term::App(f, xs) if f.as_ref() == &Term::Const(name) => Some(xs),
        _ => None,
    }
}
fn prefix(t: &Term) -> Option<(&Term, &Term)> {
    let [s, zero, end] = args(t, "Makoto.Seq.subrange")? else {
        return None;
    };
    (*zero == int(0)).then_some((s, end))
}
fn subrange(s: Term, end: Term) -> Term {
    app(Term::Const("Makoto.Seq.subrange"), vec![s, int(0), end])
}
fn simple(t: &Term, g: &Goal) -> bool {
    matches!(t,Term::Var(i) if g.binders.iter().any(|v|v.bv.id==*i && matches!(&v.carrier,Carrier::List(c) if **c==Carrier::Int)))
}
pub(super) fn bounded(t: &Term, left: &mut usize) -> bool {
    if *left == 0 {
        return false;
    }
    *left -= 1;
    match t {
        Term::Var(_)
        | Term::Int(_)
        | Term::Nat(_)
        | Term::Const(_)
        | Term::SpecFn { .. }
        | Term::BFalse
        | Term::BTrue => true,
        Term::Infix(_, a, b) => bounded(a, left) && bounded(b, left),
        Term::App(f, xs) => bounded(f, left) && xs.iter().all(|x| bounded(x, left)),
        Term::Proj(a, _) | Term::Neg(a) => bounded(a, left),
        _ => false,
    }
}
fn after(t: &Term) -> Option<&Term> {
    let Term::Infix(Op::Add, x, k) = t else {
        return None;
    };
    (*k.as_ref() == int(1)).then_some(x)
}

fn tail_range(old: &Term, new: &Term) -> Option<Term> {
    fn range(t: &Term) -> Option<(ukehi::term::Bid, &Term, &Term, &Term)> {
        let Term::Forall(v, Carrier::Int, p) = t else {
            return None;
        };
        let Term::Infix(Op::Imp, guard, body) = p.as_ref() else {
            return None;
        };
        let Term::Infix(Op::And, lower, upper) = guard.as_ref() else {
            return None;
        };
        let (Term::Infix(Op::Le, start, a), Term::Infix(Op::Lt, b, end)) =
            (lower.as_ref(), upper.as_ref())
        else {
            return None;
        };
        if a.as_ref() != &v.var()
            || b.as_ref() != &v.var()
            || ![start, end, body].into_iter().all(|p| bounded(p, &mut 96))
            || at(start, v.id, &int(0)).1
            || at(end, v.id, &int(0)).1
        {
            return None;
        }
        Some((v.id, start, end, body))
    }
    let (i, lo, hi, p) = range(old)?;
    let (j, next, end, q) = range(new)?;
    if after(next)? != lo || end != hi {
        return None;
    }
    let probe = ukehi::term::Bv::new("range_probe").var();
    if at(p, i, &probe).0 != at(q, j, &probe).0 {
        return None;
    }
    Some(at(p, i, lo).0)
}
// If P(lo) already holds then the universals on [lo,hi) and [lo+1,hi)
// coincide, including when both ranges are empty. Only one subtree may differ.
fn tail_fact(old: &Term, new: &Term, d: usize) -> Option<Term> {
    if d > 8 {
        return None;
    }
    if matches!(old, Term::Forall(..)) {
        return tail_range(old, new);
    }
    let (Term::Infix(a, l, r), Term::Infix(b, x, y)) = (old, new) else {
        return None;
    };
    if a != b || !matches!(a, Op::Iff | Op::And | Op::Or | Op::Imp | Op::Eq) {
        return None;
    }
    if l == x {
        tail_fact(r, y, d + 1)
    } else if r == y {
        tail_fact(l, x, d + 1)
    } else {
        None
    }
}

/// For the same observed output-byte function, agreement of its two outer
/// arguments and containment of the index range suffice for the new forall.
fn byte_function(t: &Term) -> Option<(&Term, &Term, &Term, &Term)> {
    let Term::Forall(b, Carrier::Int, body) = t else {
        return None;
    };
    let Term::Infix(Op::Imp, range, body) = body.as_ref() else {
        return None;
    };
    let Term::Infix(Op::And, lo, hi) = range.as_ref() else {
        return None;
    };
    let Term::Infix(Op::Lt, i, end) = hi.as_ref() else {
        return None;
    };
    if lo.as_ref() != &le(int(0), b.var()) || i.as_ref() != &b.var() {
        return None;
    }
    let Term::Infix(Op::Eq, reading, value) = body.as_ref() else {
        return None;
    };
    let [s, i] = args(reading, "Makoto.Seq.get")? else {
        return None;
    };
    let Term::App(f, xs) = value.as_ref() else {
        return None;
    };
    let [x, j] = xs.as_slice() else {
        return None;
    };
    if i != &b.var() || j != &b.var() || !matches!(f.as_ref(), Term::SpecFn { .. }) {
        return None;
    }
    // The bound, list and function parameter must live outside this binder.
    if ![end.as_ref(), s, x]
        .into_iter()
        .all(|v| bounded(v, &mut 96) && !at(v, b.id, &int(0)).1)
    {
        return None;
    }
    Some((s, end, f, x))
}
pub(super) fn function_ranges(g: &mut Goal) {
    fn replace(t: &mut Term, hyps: &[ukehi::Hyp], depth: usize) {
        if depth > 32 {
            return;
        }
        if let Term::Infix(Op::And, a, b) = t {
            replace(a, hyps, depth + 1);
            replace(b, hyps, depth + 1);
            return;
        }
        let Some((s, end, f, words)) = byte_function(t) else {
            return;
        };
        for h in hyps {
            let Some((other, available, func, actual)) = byte_function(&h.term) else {
                continue;
            };
            if s == other && f == func {
                *t = conj(vec![
                    le(end.clone(), available.clone()),
                    eq(actual.clone(), words.clone()),
                ]);
                return;
            }
        }
    }
    if g.hyps.len() <= 384 {
        replace(&mut g.claim, &g.hyps, 0);
    }
}
fn copy(dst: &Term, src: &Term, g: &Goal) -> Option<Term> {
    let (b, end) = prefix(src)?;
    if let Some((updated, hi)) = prefix(dst) {
        let [a, i, v] = args(updated, "Makoto.Seq.update")? else {
            return None;
        };
        if !simple(a, g) || !simple(b, g) || hi != end || after(hi)? != i {
            return None;
        }
        // The old prefixes cover exactly the cells below i. At i the
        // in-bounds assignment supplies the source cell.
        return Some(conj(vec![
            le(int(0), i.clone()),
            lt(i.clone(), seq_len(a.clone())),
            lt(i.clone(), seq_len(b.clone())),
            eq(
                subrange(a.clone(), i.clone()),
                subrange(b.clone(), i.clone()),
            ),
            eq(v.clone(), seq_get(b.clone(), i.clone())),
        ]));
    }
    if !simple(dst, g) {
        return None;
    }
    // take(length(dst), dst) = dst. Look for the actual prefix index,
    // which may still have an SSA spelling distinct from the return count.
    for h in &g.hyps {
        let Term::Infix(Op::Eq, l, r) = &h.term else {
            continue;
        };
        for (lhs, rhs) in [(l, r), (r, l)] {
            let Some((before, n)) = prefix(lhs) else {
                continue;
            };
            let Some((other, m)) = prefix(rhs) else {
                continue;
            };
            if before == dst && m == n && bounded(&h.term, &mut 128) {
                return Some(conj(vec![
                    eq(seq_len(dst.clone()), n.clone()),
                    eq(n.clone(), end.clone()),
                    eq(other.clone(), b.clone()),
                ]));
            }
        }
    }
    None
}
// (n+1) % d either wraps or increments the Euclidean remainder. d is
// strictly positive; n can be negative. Never recognizes truncating tmod.
fn successor(t: &Term) -> Option<Term> {
    let Term::Infix(Op::Mod, n, d) = t else {
        return None;
    };
    let Term::Int(lit) = d.as_ref() else {
        return None;
    };
    let divisor = i128::try_from(lit).ok()?;
    if !(2..=256).contains(&divisor) {
        return None;
    }
    let base = if let Some(b) = after(n) {
        b.clone()
    } else {
        let Term::Infix(Op::Add, a, b) = n.as_ref() else {
            return None;
        };
        infix(Op::Add, *a.clone(), after(b)?.clone())
    };
    let rem = infix(Op::Mod, base, int(divisor));
    let bumped = infix(Op::Add, rem, int(1));
    Some(Term::Ite(
        Box::new(eq(bumped.clone(), int(divisor))),
        Box::new(int(0)),
        Box::new(bumped),
    ))
}
pub(super) fn sufficient(g: &Goal) -> Option<Goal> {
    if g.hyps.len() > 256 || g.binders.len() > 4096 {
        return None;
    }
    if let Some(claim) = pointwise(g) {
        let mut out = g.clone();
        out.claim = claim;
        return Some(out);
    }
    if matches!(&g.claim,Term::Infix(Op::Iff,_,r) if matches!(r.as_ref(),Term::Infix(Op::And,_,_)))
    {
        for h in g.hyps.iter().rev() {
            if let Some(claim) = tail_fact(&h.term, &g.claim, 0) {
                let mut out = g.clone();
                out.claim = claim;
                return Some(out);
            }
        }
    }
    if !bounded(&g.claim, &mut 128) {
        return None;
    }
    if let Term::Infix(Op::Lt, quot, bound) = &g.claim {
        if let Term::Infix(Op::Div, n, d) = quot.as_ref() {
            if let Term::Int(divisor) = d.as_ref() {
                let divisor = i128::try_from(divisor).ok()?;
                if divisor > 0 && args(bound, "Makoto.Seq.len").is_some() {
                    for h in &g.hyps {
                        let Term::Infix(Op::Eq, a, b) = &h.term else {
                            continue;
                        };
                        for (value, number) in [(a, b), (b, a)] {
                            if value != bound {
                                continue;
                            }
                            let Term::Int(limit) = number.as_ref() else {
                                continue;
                            };
                            let product = i128::try_from(limit).ok()?.checked_mul(divisor)?;
                            let mut out = g.clone();
                            out.claim = conj(vec![h.term.clone(), lt(*n.clone(), int(product))]);
                            return Some(out);
                        }
                    }
                }
            }
        }
    }
    let Term::Infix(Op::Eq, l, r) = &g.claim else {
        return None;
    };
    let claim = copy(l, r, g)
        .or_else(|| copy(r, l, g))
        .or_else(|| successor(r).map(|rhs| eq(*l.clone(), rhs)))
        .or_else(|| successor(l).map(|lhs| eq(lhs, *r.clone())))?;
    let mut out = g.clone();
    out.claim = claim;
    Some(out)
}

fn at(t: &Term, local: ukehi::term::Bid, index: &Term) -> (Term, bool) {
    // Called only after the small binder-free term has passed bounded().
    let mut out = t.clone();
    fn visit(t: &mut Term, local: ukehi::term::Bid, index: &Term) -> bool {
        match t {
            Term::Var(id) if *id == local => {
                *t = index.clone();
                true
            }
            Term::App(f, xs) => {
                let mut used = visit(f, local, index);
                for x in xs {
                    used |= visit(x, local, index);
                }
                used
            }
            Term::Infix(_, a, b) => visit(a, local, index) | visit(b, local, index),
            Term::Proj(a, _) | Term::Neg(a) => visit(a, local, index),
            _ => false,
        }
    }
    let used = visit(&mut out, local, index);
    (out, used)
}
fn pointwise(g: &Goal) -> Option<Term> {
    let Term::Forall(j, Carrier::Int, p) = &g.claim else {
        return None;
    };
    if !bounded(p, &mut 128) {
        return None;
    }
    let Term::Infix(Op::Imp, range, body) = p.as_ref() else {
        return None;
    };
    let Term::Infix(Op::And, low, high) = range.as_ref() else {
        return None;
    };
    let Term::Infix(Op::Lt, index, end) = high.as_ref() else {
        return None;
    };
    let i = after(end)?;
    if *low.as_ref() != le(int(0), j.var())
        || **index != j.var()
        || !matches!(i,Term::Var(id) if *id!=j.id && g.binders.iter().any(|b|b.bv.id==*id&&b.carrier==Carrier::Int))
    {
        return None;
    }
    let Term::Infix(Op::Eq, read, rhs) = body.as_ref() else {
        return None;
    };
    let [list, k] = args(read, "Makoto.Seq.get")? else {
        return None;
    };
    let [base, where_, v] = args(list, "Makoto.Seq.update")? else {
        return None;
    };
    if *k != j.var() || where_ != i || !simple(base, g) || at(v, j.id, i).1 {
        return None;
    }
    let old = Term::Forall(
        j.clone(),
        Carrier::Int,
        Box::new(ukehi::term::imp(
            ukehi::term::and(*low.clone(), lt(j.var(), i.clone())),
            eq(seq_get(base.clone(), j.var()), *rhs.clone()),
        )),
    );
    Some(conj(vec![
        old,
        le(int(0), i.clone()),
        lt(i.clone(), seq_len(base.clone())),
        eq(v.clone(), at(rhs, j.id, i).0),
    ]))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;
    use ukehi::term::{Bid, Bv};
    use ukehi::{GoalBinder, Hyp};

    fn binder(v: &Bv, c: Carrier) -> GoalBinder {
        GoalBinder {
            bv: v.clone(),
            carrier: c,
            source: "test".into(),
        }
    }
    #[derive(PartialEq, Debug, Clone)]
    enum Value {
        N(i128),
        List(Vec<i128>),
        P(bool),
    }
    fn eval(t: &Term, env: &BTreeMap<Bid, Value>) -> Value {
        use Value::*;
        let n = |t: &Term| match eval(t, env) {
            N(x) => x,
            _ => panic!(),
        };
        let b = |t: &Term| match eval(t, env) {
            P(x) => x,
            _ => panic!(),
        };
        let l = |t: &Term| match eval(t, env) {
            List(x) => x,
            _ => panic!(),
        };
        match t {
            Term::Var(id) => env[id].clone(),
            Term::Int(v) => N(v.try_into().unwrap()),
            Term::True => P(true),
            Term::Infix(op, x, y) => match op {
                Op::Eq => P(eval(x, env) == eval(y, env)),
                Op::Le => P(n(x) <= n(y)),
                Op::Lt => P(n(x) < n(y)),
                Op::And => P(b(x) && b(y)),
                Op::Add => N(n(x) + n(y)),
                Op::Mod => N(n(x).rem_euclid(n(y))),
                _ => panic!(),
            },
            Term::Ite(c, x, y) => {
                if b(c) {
                    eval(x, env)
                } else {
                    eval(y, env)
                }
            }
            Term::App(f, xs) => match (f.as_ref(), xs.as_slice()) {
                (Term::Const("Makoto.Seq.len"), [s]) => N(l(s).len() as i128),
                (Term::Const("Makoto.Seq.get"), [s, i]) => N(usize::try_from(n(i))
                    .ok()
                    .and_then(|i| l(s).get(i).copied())
                    .unwrap_or(0)),
                (Term::Const("Makoto.Seq.update"), [s, i, x]) => {
                    let mut a = l(s);
                    if let Some(cell) = usize::try_from(n(i)).ok().and_then(|i| a.get_mut(i)) {
                        *cell = n(x);
                    }
                    List(a)
                }
                (Term::Const("Makoto.Seq.subrange"), [s, _, end]) => {
                    List(l(s).into_iter().take(n(end).max(0) as usize).collect())
                }
                _ => panic!(),
            },
            _ => panic!(),
        }
    }

    #[test]
    fn copying_the_first_new_cell_needs_equal_prefixes_and_in_range_indices() {
        let (dst, src, i, v) = (Bv::new("dst"), Bv::new("src"), Bv::new("i"), Bv::new("v"));
        let list = Carrier::List(Box::new(Carrier::Int));
        let after = infix(Op::Add, i.var(), int(1));
        let updated = app(
            Term::Const("Makoto.Seq.update"),
            vec![dst.var(), i.var(), v.var()],
        );
        let mut g = Goal {
            binders: vec![
                binder(&dst, list.clone()),
                binder(&src, list),
                binder(&i, Carrier::Int),
                binder(&v, Carrier::Int),
            ],
            hyps: vec![],
            claim: eq(subrange(updated, after.clone()), subrange(src.var(), after)),
        };
        let stronger = sufficient(&g).unwrap();
        let values = [vec![], vec![3], vec![3, 5], vec![5, 3]];
        for a in &values {
            for b in &values {
                for k in -1..=3 {
                    for val in [3, 5] {
                        let env = BTreeMap::from([
                            (dst.id, Value::List(a.clone())),
                            (src.id, Value::List(b.clone())),
                            (i.id, Value::N(k)),
                            (v.id, Value::N(val)),
                        ]);
                        if eval(&stronger.claim, &env) == Value::P(true) {
                            assert_eq!(eval(&g.claim, &env), Value::P(true));
                        }
                    }
                }
            }
        }
        g.claim = eq(dst.var(), subrange(src.var(), int(2)));
        let premise = eq(subrange(dst.var(), i.var()), subrange(src.var(), i.var()));
        assert!(sufficient(&g).is_none());
        g.hyps.push(Hyp {
            term: premise.clone(),
            origin: "test".into(),
        });
        let check = sufficient(&g).unwrap();
        for a in &values {
            for b in &values {
                for k in -1..=3 {
                    let env = BTreeMap::from([
                        (dst.id, Value::List(a.clone())),
                        (src.id, Value::List(b.clone())),
                        (i.id, Value::N(k)),
                    ]);
                    if eval(&premise, &env) == Value::P(true)
                        && eval(&check.claim, &env) == Value::P(true)
                    {
                        assert_eq!(eval(&g.claim, &env), Value::P(true));
                    }
                }
            }
        }
    }

    #[test]
    fn modular_successors_match_euclidean_remainders_on_both_sides_of_zero() {
        let (x, y) = (Bv::new("x"), Bv::new("y"));
        for d in [2, 3, 64, 256] {
            for base in [
                infix(Op::Add, x.var(), int(1)),
                infix(Op::Add, x.var(), infix(Op::Add, y.var(), int(1))),
            ] {
                let original = infix(Op::Mod, base, int(d));
                let next = successor(&original).unwrap();
                for a in [-513, -257, -65, -1, 0, 1, 63, 127, 511] {
                    for b in [-2, 0, 1, 3] {
                        let env = BTreeMap::from([(x.id, Value::N(a)), (y.id, Value::N(b))]);
                        assert_eq!(eval(&original, &env), eval(&next, &env));
                    }
                }
            }
        }
        for d in [-2, 0, 1] {
            assert!(successor(&infix(Op::Mod, infix(Op::Add, x.var(), int(1)), int(d))).is_none());
        }
        assert!(successor(&app(
            Term::Const("Int.tmod"),
            vec![infix(Op::Add, x.var(), int(1)), int(64)]
        ))
        .is_none());
    }

    #[test]
    fn a_pointwise_copy_cannot_move_a_cell_depending_on_the_quantified_index() {
        let (a, i, j) = (Bv::new("a"), Bv::new("i"), Bv::new("j"));
        let claim = |v, end| {
            Term::Forall(
                j.clone(),
                Carrier::Int,
                Box::new(ukehi::term::imp(
                    ukehi::term::and(le(int(0), j.var()), lt(j.var(), end)),
                    eq(
                        seq_get(
                            app(Term::Const("Makoto.Seq.update"), vec![a.var(), i.var(), v]),
                            j.var(),
                        ),
                        j.var(),
                    ),
                )),
            )
        };
        let next = infix(Op::Add, i.var(), int(1));
        let mut g = Goal {
            binders: vec![
                binder(&a, Carrier::List(Box::new(Carrier::Int))),
                binder(&i, Carrier::Int),
            ],
            hyps: vec![],
            claim: claim(i.var(), next.clone()),
        };
        let out = pointwise(&g).unwrap();
        assert!(
            matches!(out,Term::Infix(Op::And,old,_) if matches!(old.as_ref(),Term::Forall(v,Carrier::Int,_) if v.id==j.id))
        );
        g.claim = claim(j.var(), next);
        assert!(pointwise(&g).is_none());
        g.claim = claim(i.var(), infix(Op::Add, i.var(), int(2)));
        assert!(pointwise(&g).is_none());
    }

    #[test]
    fn output_function_requires_the_same_list_function_index_and_argument_equality() {
        let (dst, src, old, new, j, k) = (
            Bv::new("dst"),
            Bv::new("src"),
            Bv::new("old"),
            Bv::new("new"),
            Bv::new("j"),
            Bv::new("k"),
        );
        let universal = |v: &Bv, seq: Term, n, x: Term, f: &str, i: Term| {
            Term::Forall(
                v.clone(),
                Carrier::Int,
                Box::new(ukehi::term::imp(
                    ukehi::term::and(le(int(0), v.var()), lt(v.var(), n)),
                    eq(
                        seq_get(seq, v.var()),
                        app(
                            Term::SpecFn {
                                module: "bytes".into(),
                                name: f.into(),
                            },
                            vec![x, i],
                        ),
                    ),
                )),
            )
        };
        let premise = universal(&j, dst.var(), int(8), old.var(), "byte", j.var());
        let mut g = Goal {
            binders: vec![],
            hyps: vec![Hyp {
                term: premise,
                origin: "invariant".into(),
            }],
            claim: universal(&k, dst.var(), int(10), new.var(), "byte", k.var()),
        };
        function_ranges(&mut g);
        assert_eq!(
            g.claim,
            conj(vec![le(int(10), int(8)), eq(old.var(), new.var())])
        );
        for bad in [
            universal(&k, src.var(), int(8), new.var(), "byte", k.var()),
            universal(&k, dst.var(), int(8), new.var(), "different", k.var()),
            universal(&k, dst.var(), int(8), new.var(), "byte", int(0)),
            universal(&k, dst.var(), int(8), k.var(), "byte", k.var()),
        ] {
            g.claim = bad.clone();
            function_ranges(&mut g);
            assert_eq!(g.claim, bad);
        }
    }

    #[test]
    fn advancing_a_universal_requires_its_old_first_cell_and_the_same_predicate() {
        let (i, j, lo, hi, s) = (
            Bv::new("i"),
            Bv::new("j"),
            Bv::new("lo"),
            Bv::new("hi"),
            Bv::new("s"),
        );
        let bound = |b: &Bv, start, end, body| {
            Term::Forall(
                b.clone(),
                Carrier::Int,
                Box::new(ukehi::term::imp(
                    ukehi::term::and(le(start, b.var()), lt(b.var(), end)),
                    body,
                )),
            )
        };
        let p = |v| le(int(128), seq_get(s.var(), v));
        let original = bound(&i, lo.var(), hi.var(), p(i.var()));
        let next = infix(Op::Add, lo.var(), int(1));
        let good = bound(&j, next.clone(), hi.var(), p(j.var()));
        assert_eq!(tail_range(&original, &good), Some(p(lo.var())));
        for bad in [
            bound(&j, next.clone(), hi.var(), p(lo.var())),
            bound(&j, next.clone(), lo.var(), p(j.var())),
            bound(&j, infix(Op::Add, lo.var(), int(2)), hi.var(), p(j.var())),
        ] {
            assert!(tail_range(&original, &bad).is_none());
        }
    }
}
