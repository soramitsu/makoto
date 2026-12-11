//! [0.2] Lists (A3 §5) over the write-back helpers of A1 §11.2:
//!
//! - `list_set l i x` is `List.set` at `i.toNat` when `0 ≤ i < len l`, else `l`. The prelude's
//!   `Makoto.Seq.update l i x` is `l.set i.toNat x` when `0 ≤ i`, else `l`, and `List.set` at
//!   an index past the end is the identity. The two agree for every `l`, `i` and `x`, so the
//!   first is rewritten into the second, whose length and read rules (the case split on
//!   `j = i`) version 3 already has.
//! - `list_slice l lo hi` is `(l.drop lo.toNat).take (hi - lo).toNat`. Under
//!   `0 ≤ lo ≤ hi ≤ len l` its length is `hi - lo` and its element `j` with
//!   `0 ≤ j < hi - lo` is `get l (lo + j)`.
//! - `list_splice l lo hi m` is `l.take lo.toNat ++ m ++ l.drop hi.toNat`. Under
//!   `0 ≤ lo ≤ hi ≤ len l` and `len m = hi - lo` its length is `len l`, and its element `j` is
//!   `get l j` below `lo`, `get m (j - lo)` in `[lo, hi)` and `get l j` from `hi` (outside
//!   `0 ≤ j < len l` both sides are the default).
//!
//! A closed slice or splice is named by a fresh list binder, shared by its occurrences; its
//! facts are stated as guarded implications for that binder and for every outer list binder
//! equal to it by an unconditional premise, at each closed read index in the goal.
use super::{applied, conjuncts, subterms, Prep, R};
use ukehi::term::{and, app, eq, imp, infix, int, le, lt, seq_get, seq_len, Op, Term};

const SET: &str = "Makoto.V2.list_set";
const SLICE: &str = "Makoto.V2.list_slice";
const SPLICE: &str = "Makoto.V2.list_splice";

pub(super) fn prepare(p: &mut Prep) -> R<()> {
    p.rewrite(&mut |_, t| {
        Ok(applied(t, SET)
            .filter(|args| args.len() == 3)
            .map(|args| app(Term::Const("Makoto.Seq.update"), args.to_vec())))
    })?;
    let mut named: Vec<(Term, Term)> = Vec::new();
    p.rewrite(&mut |p, t| {
        let args = match (applied(t, SLICE), applied(t, SPLICE)) {
            (Some(args), _) if args.len() == 3 => args,
            (_, Some(args)) if args.len() == 4 => args,
            _ => return Ok(None),
        };
        if let Some((_, v)) = named.iter().find(|(s, _)| s == t) {
            return Ok(Some(v.clone()));
        }
        if !p.closed(t) {
            return Ok(None);
        }
        let Some(carrier) = p.list_carrier(&args[0]) else {
            return Ok(None);
        };
        let v = p.fresh("l4_w", carrier, "list write-back")?;
        named.push((t.clone(), v.clone()));
        Ok(Some(v))
    })?;
    for (write, v) in named {
        let names = names(p, &v);
        let reads = reads(p, &names);
        let Term::App(_, args) = &write else { unreachable!() };
        let (l, lo, hi) = (&args[0], &args[1], &args[2]);
        let mut guard = vec![le(int(0), lo.clone()), le(lo.clone(), hi.clone()), le(hi.clone(), seq_len(l.clone()))];
        if let Some(m) = args.get(3) {
            guard.push(eq(seq_len(m.clone()), infix(Op::Sub, hi.clone(), lo.clone())));
            let guard = ukehi::term::conj_keep(guard);
            for n in &names {
                p.fact(imp(guard.clone(), eq(seq_len(n.clone()), seq_len(l.clone()))), "splice length")?;
            }
            for (n, j) in reads {
                let read = seq_get(n, j.clone());
                let cases = ukehi::term::conj_keep(vec![
                    imp(lt(j.clone(), lo.clone()), eq(read.clone(), seq_get(l.clone(), j.clone()))),
                    imp(
                        and(le(lo.clone(), j.clone()), lt(j.clone(), hi.clone())),
                        eq(read.clone(), seq_get(m.clone(), infix(Op::Sub, j.clone(), lo.clone()))),
                    ),
                    imp(le(hi.clone(), j.clone()), eq(read, seq_get(l.clone(), j))),
                ]);
                p.fact(imp(guard.clone(), cases), "splice read")?;
            }
        } else {
            let guard = ukehi::term::conj_keep(guard);
            let width = infix(Op::Sub, hi.clone(), lo.clone());
            for n in &names {
                p.fact(imp(guard.clone(), eq(seq_len(n.clone()), width.clone())), "slice length")?;
            }
            for (n, j) in reads {
                let inside = and(le(int(0), j.clone()), lt(j.clone(), width.clone()));
                let value = eq(seq_get(n, j.clone()), seq_get(l.clone(), infix(Op::Add, lo.clone(), j)));
                p.fact(imp(guard.clone(), imp(inside, value)), "slice read")?;
            }
        }
    }
    Ok(())
}

/// The binder and every outer variable equal to it by a top-level premise conjunct.
fn names(p: &Prep, v: &Term) -> Vec<Term> {
    let mut out = vec![v.clone()];
    for c in conjuncts(&p.goal) {
        if let Term::Infix(Op::Eq, a, b) = c {
            let other = if a.as_ref() == v { b.as_ref() } else if b.as_ref() == v { a.as_ref() } else { continue };
            if matches!(other, Term::Var(_)) && p.list_carrier(other).is_some() && !out.contains(other) {
                out.push(other.clone());
            }
        }
    }
    out
}

/// The distinct reads `get n j` of the goal with `n` among `names` and a closed index `j`.
fn reads(p: &Prep, names: &[Term]) -> Vec<(Term, Term)> {
    let mut all = Vec::new();
    for h in &p.goal.hyps {
        subterms(&h.term, &mut all);
    }
    subterms(&p.goal.claim, &mut all);
    let mut out: Vec<(Term, Term)> = Vec::new();
    for t in all {
        if let Some([n, j]) = applied(t, "Makoto.Seq.get") {
            let read = (n.clone(), j.clone());
            if names.contains(n) && p.closed(j) && !out.contains(&read) {
                out.push(read);
            }
        }
    }
    out
}
