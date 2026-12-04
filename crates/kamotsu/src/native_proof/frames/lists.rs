//! Sufficient bounded pointwise proof obligations for a pair of integer lists.
use super::app;
use ukehi::{
    term::{Carrier, Op, Term},
    Goal,
};

pub(super) fn int_list(t: &Term, g: &Goal, depth: usize) -> bool {
    if depth > 32 {
        return false;
    }
    match t {
        Term::Var(i) => g
            .binders
            .iter()
            .any(|v| v.bv.id == *i && matches!(&v.carrier,Carrier::List(c) if **c==Carrier::Int)),
        Term::ListLit(Carrier::Int, _) => true,
        Term::App(f, xs) => match (f.as_ref(), xs.as_slice()) {
            (Term::Const("Makoto.Seq.update" | "Makoto.Seq.subrange"), [s, _, _])
            | (Term::Const("Makoto.Seq.push"), [s, _]) => int_list(s, g, depth + 1),
            (Term::Const("Makoto.Seq.concat"), [a, b]) => {
                int_list(a, g, depth + 1) && int_list(b, g, depth + 1)
            }
            _ => false,
        },
        _ => false,
    }
}

// Sufficient component obligations for comparing unclipped subranges. The
// endpoint premises are separately proved. This leaves exactly the source
// read relation available to a preceding loop invariant.
pub(super) fn subrange_parts(a: &Term, b: &Term) -> Option<Vec<Term>> {
    use ukehi::term::{and, eq, imp, infix, int, le, lt, seq_get, seq_len, Bv};
    let (s, lo, hi, other) = if let Some([s, lo, hi]) = app(a, "Makoto.Seq.subrange") {
        (s, lo, hi, b)
    } else if let Some([s, lo, hi]) = app(b, "Makoto.Seq.subrange") {
        (s, lo, hi, a)
    } else {
        return None;
    };
    let q = Bv::new("pointwise");
    let mut checks = vec![
        le(int(0), lo.clone()),
        le(lo.clone(), hi.clone()),
        le(hi.clone(), seq_len(s.clone())),
    ];
    let width = infix(Op::Sub, hi.clone(), lo.clone());
    let add = |low: &Term, x: Term| {
        if *low == int(0) {
            x
        } else {
            infix(Op::Add, low.clone(), x)
        }
    };
    let (guard, observation) = if let Some([t, start, end]) = app(other, "Makoto.Seq.subrange") {
        checks.push(le(int(0), start.clone()));
        checks.push(le(start.clone(), end.clone()));
        checks.push(le(end.clone(), seq_len(t.clone())));
        checks.push(eq(width, infix(Op::Sub, end.clone(), start.clone())));
        if start == lo {
            (
                and(le(lo.clone(), q.var()), lt(q.var(), hi.clone())),
                eq(seq_get(s.clone(), q.var()), seq_get(t.clone(), q.var())),
            )
        } else {
            (
                and(
                    le(int(0), q.var()),
                    lt(q.var(), infix(Op::Sub, hi.clone(), lo.clone())),
                ),
                eq(
                    seq_get(s.clone(), add(lo, q.var())),
                    seq_get(t.clone(), add(start, q.var())),
                ),
            )
        }
    } else {
        checks.push(eq(width, seq_len(other.clone())));
        (
            and(le(int(0), q.var()), lt(q.var(), seq_len(other.clone()))),
            eq(
                seq_get(s.clone(), add(lo, q.var())),
                seq_get(other.clone(), q.var()),
            ),
        )
    };
    checks.push(Term::Forall(
        q,
        Carrier::Int,
        Box::new(imp(guard, observation)),
    ));
    Some(checks)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ukehi::term::{app, int};
    fn permits(a: Term, b: Term) -> bool {
        subrange_parts(&a, &b).unwrap().into_iter().all(|part| {
            let mut g = Goal {
                binders: vec![],
                hyps: vec![],
                claim: part,
            };
            crate::native_proof::closed::simplify(&mut g).unwrap();
            g.claim == Term::True
        })
    }
    #[test]
    fn pointwise_slice_equality_checks_source_offsets_and_every_endpoint() {
        let list = Term::ListLit(Carrier::Int, vec![int(2), int(3), int(5)]);
        let slice = |a, b| {
            app(
                Term::Const("Makoto.Seq.subrange"),
                vec![list.clone(), int(a), int(b)],
            )
        };
        assert!(permits(
            slice(1, 3),
            Term::ListLit(Carrier::Int, vec![int(3), int(5)])
        ));
        assert!(!permits(slice(1, 3), slice(0, 2)));
        assert!(!permits(
            slice(-1, 1),
            Term::ListLit(Carrier::Int, vec![int(2)])
        ));
        assert!(!permits(
            slice(1, 4),
            Term::ListLit(Carrier::Int, vec![int(3), int(5), int(0)])
        ));
    }
}
