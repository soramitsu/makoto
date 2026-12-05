use super::{cases, conjuncts, instantiate, Goal, Hyp};
use std::collections::BTreeSet;
use ukehi::term::{and, eq, imp, infix, int, le, lt, seq_get, seq_len, Carrier, Op, Term};

// Preserve the successful callee's complete outside-write contract at the
// physical array index of this read. A loop's logical element number may
// be different from the physical position it occupies.
pub(super) fn at_claim_indices(g: &mut Goal) -> Result<(), String> {
    let ints: BTreeSet<_> = g
        .binders
        .iter()
        .filter(|b| b.carrier == Carrier::Int)
        .map(|b| b.bv.id)
        .collect();
    let outer = g.binders.iter().map(|b| b.bv.id).collect();
    let mut nodes = vec![&g.claim];
    let mut budget = 2048usize;
    let mut positions = Vec::new();
    let mut facts = vec![];
    while let Some(t) = nodes.pop() {
        if budget == 0 || positions.len() >= 12 {
            break;
        }
        budget -= 1;
        nodes.extend(cases::children(t));
        let Term::App(f, args) = t else { continue };
        let (Term::Const("Makoto.Seq.get"), [s, i]) = (f.as_ref(), args.as_slice()) else {
            continue;
        };
        if !instantiate::integer_index(i, &ints) {
            continue;
        }
        if !positions.contains(&i) {
            positions.push(i);
        }
        if let Term::App(update, args) = s {
            if let (Term::Const("Makoto.Seq.update"), [base, at, v]) =
                (update.as_ref(), args.as_slice())
            {
                if !cases::closed_outer(s, &outer, None, &mut 256) {
                    continue;
                }
                let hit = and(
                    eq(i.clone(), at.clone()),
                    and(le(int(0), i.clone()), lt(i.clone(), seq_len(base.clone()))),
                );
                facts.push(imp(hit, eq(t.clone(), v.clone())));
                facts.push(imp(
                    infix(Op::Ne, i.clone(), at.clone()),
                    eq(t.clone(), seq_get(base.clone(), i.clone())),
                ));
                facts.push(eq(seq_len(s.clone()), seq_len(base.clone())));
            }
        }
    }
    if positions.is_empty() {
        return Ok(());
    }
    let mut budget = 16_384;
    for h in &g.hyps {
        let mut parts = vec![];
        conjuncts(&h.term, &mut parts, 0);
        for t in parts {
            let Term::Forall(b, Carrier::Int, body) = t else {
                continue;
            };
            let mut result = body.as_ref();
            while let Term::Infix(Op::Imp, _, v) = result {
                result = v;
            }
            if !matches!(result, Term::Infix(Op::Eq, ..)) || outer.contains(&b.id) {
                continue;
            }
            for i in &positions {
                if budget < 256 || facts.len() >= 48 {
                    break;
                }
                if let Some(term) =
                    instantiate::instance(body, &[(b.id, *i)], &outer, 0, &mut budget)?
                {
                    facts.push(term);
                }
            }
        }
    }
    g.hyps.extend(facts.into_iter().map(|term| Hyp {
        term,
        origin: "read at an observed physical index".into(),
    }));
    Ok(())
}
