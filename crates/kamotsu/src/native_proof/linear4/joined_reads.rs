//! Retain a read through a conditional slice write. The two arms must
//! cover the current context. Only the write arm may supply the endpoint
//! equalities and the width of the reply. Never substitute those equations
//! into the other arm, or use the claim as a premise.
use super::{applied, conjuncts, Prep, LIMIT, MAX_FACTS, R};
use ukehi::term::{eq, infix, int, le, seq_get, seq_len, Op, Term};

pub(super) fn assignment(t: &Term) -> Option<(&Term, &Term)> {
    let Term::Infix(Op::Eq, name, rhs) = t else {
        return None;
    };
    matches!(**name, Term::Var(_)).then_some((name, rhs))
}

// Split conjunctions only under the selected guard. No descent under
// nested conditions, negation or a binder.
pub(super) fn collect<'a>(t: &'a Term, facts: &mut Vec<&'a Term>) -> R<()> {
    if facts.len() >= MAX_FACTS * 3 {
        return Err(LIMIT.into());
    }
    if let Term::Infix(Op::And, a, b) = t {
        collect(a, facts)?;
        collect(b, facts)
    } else {
        facts.push(t);
        Ok(())
    }
}

fn arm<'a>(hyps: &[&'a Term], guard: &Term) -> R<Vec<&'a Term>> {
    let mut facts = Vec::new();
    for &h in hyps {
        match h {
            Term::Infix(Op::Imp, g, body) if g.as_ref() == guard => collect(body, &mut facts)?,
            Term::Infix(Op::Imp, ..) => (),
            _ => collect(h, &mut facts)?,
        }
    }
    Ok(facts)
}

// Resolve only equality chains ending in an addition to the same base.
// A cycle or an unrelated definition loses a candidate.
fn offset<'a>(
    facts: &[&'a Term],
    mut term: &'a Term,
) -> Option<(&'a Term, &'a num_bigint::BigInt)> {
    for _ in 0..8 {
        if let Term::Infix(Op::Add, base, n) = term {
            if let Term::Int(n) = n.as_ref() {
                return Some((base, n));
            }
        }
        term = facts
            .iter()
            .filter_map(|f| assignment(f))
            .find(|(v, _)| *v == term)?
            .1;
    }
    None
}

pub(super) fn framed(facts: &[&Term], old: &Term, lo: &Term, hi: &Term, reply: &Term, index: &Term) -> bool {
    let Some((base, j)) = offset(facts, index) else {
        return false;
    };
    let outside = offset(facts, lo).is_some_and(|(x, n)| x == base && j < n)
        || offset(facts, hi).is_some_and(|(x, n)| x == base && n <= j);
    outside && splice_ok(facts, old, lo, hi, reply)
}

pub(super) fn splice_ok(facts: &[&Term], old: &Term, lo: &Term, hi: &Term, reply: &Term) -> bool {
    facts.contains(&&le(int(0), lo.clone()))
        && facts.contains(&&le(lo.clone(), hi.clone()))
        && facts.contains(&&le(hi.clone(), seq_len(old.clone())))
        && facts.contains(&&eq(
            seq_len(reply.clone()),
            infix(Op::Sub, hi.clone(), lo.clone()),
        ))
}

pub(super) fn normalize(p: &mut Prep) -> R<()> {
    let hyps = conjuncts(&p.goal);
    if hyps.len() > MAX_FACTS * 2 {
        return Err(LIMIT.into());
    }
    if !hyps.iter().any(|h| matches!(h, Term::Infix(Op::Imp,_,rhs)
        if assignment(rhs).is_some_and(|(_,value)| applied(value,"Makoto.V2.list_splice").is_some()))) {
        return Err("no guarded splice".into());
    }
    let reads: Vec<_> = hyps
        .iter()
        .filter_map(|h| {
            let (_, term) = assignment(h)?;
            let [new, j] = applied(term, "Makoto.Seq.get")? else {
                return None;
            };
            p.closed(term).then_some((new, j))
        })
        .collect();
    if reads.is_empty() {
        return Err(LIMIT.into());
    }
    let mut derived = Vec::new();
    let mut budget = MAX_FACTS * 8;
    for h in &hyps {
        let Term::Infix(Op::Or, yes, no) = h else {
            continue;
        };
        let grant = arm(&hyps, yes)?;
        let refuse = arm(&hyps, no)?;
        for (written, term) in grant.iter().filter_map(|f| assignment(f)) {
            let Some([old, lo, hi, reply]) = applied(term, "Makoto.V2.list_splice") else {
                continue;
            };
            if !matches!(old, Term::Var(_)) || !p.closed(term) {
                continue;
            }
            for &(new, j) in &reads {
                budget = budget.checked_sub(1).ok_or(LIMIT)?;
                if grant.contains(&&eq(new.clone(), written.clone()))
                    && refuse.contains(&&eq(new.clone(), old.clone()))
                    && framed(&grant, old, lo, hi, reply, j)
                {
                    let fact = eq(
                        seq_get(new.clone(), j.clone()),
                        seq_get(old.clone(), j.clone()),
                    );
                    if !derived.contains(&fact) {
                        if derived.len() >= MAX_FACTS {
                            return Err(LIMIT.into());
                        }
                        derived.push(fact);
                    }
                }
            }
        }
    }
    if derived.is_empty() {
        return Err("no disjoint read through a joined splice".into());
    }
    for h in derived {
        p.fact(h, "joined slice read")?;
    }
    Ok(())
}
