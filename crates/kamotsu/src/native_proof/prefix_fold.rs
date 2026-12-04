//! Compare one canonical recursive result on a zero-based prefix with the
//! preceding fold state. Prefix lengths and reads retain their clipping guards.
use crate::native_proof::{congruence, instances, Branches};
use ukehi::term::{and, app, eq, imp, infix, int, le, lt, seq_get, seq_len, Bv, Carrier, Op, Term};
use ukehi::{DefinitionBodies, Goal, Hyp};

fn prefix(xs: Term, end: Term) -> Term {
    app(Term::Const("Makoto.Seq.subrange"), vec![xs, int(0), end])
}

fn laws(g: &mut Goal, xs: &Term, end: &Term) {
    let now = prefix(xs.clone(), end.clone());
    let last = infix(Op::Sub, end.clone(), int(1));
    let in_range = and(
        le(int(0), end.clone()),
        le(end.clone(), seq_len(xs.clone())),
    );
    let nonempty = and(
        lt(int(0), end.clone()),
        le(end.clone(), seq_len(xs.clone())),
    );
    let mut facts = vec![
        imp(in_range, eq(seq_len(now.clone()), end.clone())),
        imp(
            nonempty.clone(),
            eq(
                seq_get(now.clone(), last.clone()),
                seq_get(xs.clone(), last.clone()),
            ),
        ),
        imp(
            nonempty,
            eq(prefix(now.clone(), last.clone()), prefix(xs.clone(), last)),
        ),
    ];
    // Taking a prefix copies only in-range cells from the original list.
    // This preservation also holds when the requested end is clipped.
    for h in g.hyps.iter().take(384) {
        let Term::Forall(b, Carrier::Int, body) = &h.term else {
            continue;
        };
        let Some((s, until, min, max)) = instances::cell_interval(b, body) else {
            continue;
        };
        if s != xs || until != &seq_len(xs.clone()) {
            continue;
        }
        let i = Bv::new("i");
        let get = seq_get(now.clone(), i.var());
        facts.push(Term::Forall(
            i.clone(),
            Carrier::Int,
            Box::new(imp(
                le(int(0), i.var()),
                imp(
                    lt(i.var(), seq_len(now.clone())),
                    and(le(int(min), get.clone()), le(get, int(max))),
                ),
            )),
        ));
        break;
    }
    g.hyps.extend(facts.into_iter().map(|term| Hyp {
        term,
        origin: "zero-based prefix law".into(),
    }));
}

pub(super) fn matrices(input: &Goal, defs: &DefinitionBodies) -> Option<Branches> {
    let Term::Infix(Op::Eq, l, r) = &input.claim else {
        return None;
    };
    if input.binders.len() > 4096 || input.hyps.len() > 384 {
        return None;
    }
    for (call, other) in [(r, l), (l, r)] {
        let Term::App(f, args) = call.as_ref() else {
            continue;
        };
        let [seq] = args.as_slice() else { continue };
        let Term::SpecFn { module, name } = f.as_ref() else {
            continue;
        };
        if defs.recursive_refusal(module, name).is_some() {
            continue;
        }
        let Term::App(f, args) = seq else { continue };
        let [xs, zero, end] = args.as_slice() else {
            continue;
        };
        if f.as_ref() != &Term::Const("Makoto.Seq.subrange") || zero != &int(0) {
            continue;
        }
        if !defs
            .datatypes()
            .signature(module, name)
            .is_some_and(|(args, _)| matches!(args,[Carrier::List(t)] if t.as_ref()==&Carrier::Int))
        {
            continue;
        }
        let outer = input.binders.iter().map(|b| b.bv.id).collect();
        let body = defs.observed_body(call, &outer)?;
        let mut g = input.clone();
        g.claim = eq(*other.clone(), body);
        laws(&mut g, xs, end);
        if congruence::ordered(&g) {
            return Some(vec![vec![vec![-1]]]);
        }
        if let Ok((rows, _)) = congruence::arithmetic::matrices(&g, defs) {
            return Some(rows);
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn clipping_guards_cover_empty_short_and_past_end_prefixes() {
        let defs = DefinitionBodies::default();
        let list = Term::ListLit(Carrier::Int, vec![int(4), int(9)]);
        for n in -2..=4 {
            let mut g = Goal {
                binders: vec![],
                hyps: vec![],
                claim: Term::True,
            };
            laws(&mut g, &list, &int(n));
            assert_eq!(g.hyps.len(), 3);
            let facts = std::mem::take(&mut g.hyps);
            for fact in facts {
                g.claim = fact.term;
                defs.compute(&mut g);
                assert!(
                    g.claim.is_true() || congruence::ordered(&g),
                    "{n}: {:?}",
                    g.claim
                );
            }
        }
        let mut bad = Goal {
            binders: vec![],
            hyps: vec![],
            claim: eq(seq_len(prefix(list.clone(), int(3))), int(3)),
        };
        defs.compute(&mut bad);
        assert!(!congruence::ordered(&bad));
        bad.claim = eq(
            seq_get(prefix(list.clone(), int(1)), int(1)),
            seq_get(list, int(1)),
        );
        defs.compute(&mut bad);
        assert!(!congruence::ordered(&bad));
    }
}
