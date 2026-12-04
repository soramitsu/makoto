//! A rejected buffer can expose a cell that violates a necessary universal
//! in the rejected predicate's actual definition. Keep every witness guard.
use super::{
    app, bounded, case, context, guards, lengths, negative_return, remove_decide, walk, R,
};
use crate::native_proof::{cases, instantiate::instance, Branches};
use std::collections::{BTreeSet, HashSet};
use ukehi::term::{not, Bid, Carrier, Op, Term};
use ukehi::{DefinitionBodies, Goal, Hyp};

const NO: &str = "no witnessed contradiction in the rejected predicate";
fn fact(p: Term) -> Hyp {
    Hyp {
        term: p,
        origin: "necessary condition of the hypothesized predicate".into(),
    }
}
fn enrich(g: &mut Goal, defs: &DefinitionBodies) -> R<()> {
    let mut known = g
        .hyps
        .iter()
        .map(|h| h.term.clone())
        .collect::<HashSet<_>>();
    let mut at = 0;
    let mut remaining = 48;
    for _ in 0..12 {
        let end = g.hyps.len();
        let mut add = Vec::new();
        for h in &g.hyps[at..end] {
            match &h.term {
                Term::Infix(Op::And, ..) => flatten(h.term.clone(), &mut add),
                Term::Infix(Op::Imp, a, b) if **b == Term::False => add.push(not((**a).clone())),
                Term::Ite(c, a, b) | Term::CIte(Carrier::Prop, c, a, b) if **a == Term::False => {
                    add.push(not((**c).clone()));
                    add.push((**b).clone());
                }
                Term::Ite(c, a, b) | Term::CIte(Carrier::Prop, c, a, b) if **b == Term::False => {
                    add.push((**c).clone());
                    add.push((**a).clone());
                }
                Term::App(f, _) if remaining > 0 && matches!(f.as_ref(), Term::SpecFn { .. }) => {
                    if let Some(body) = defs.unfold_head(&h.term)? {
                        remaining -= 1;
                        add.push(body);
                    }
                }
                _ => {}
            }
            if let Some(p) = remove_decide(&h.term) {
                add.push(p);
            }
        }
        at = end;
        for x in add {
            if known.insert(x.clone()) {
                g.hyps.push(fact(x));
            }
        }
        // Revisit earlier antecedents after learning new branch facts.
        // No implication licenses its consequent until that antecedent is known.
        let mut consequences = Vec::new();
        for h in &g.hyps {
            if let Term::Infix(Op::Imp, a, b) = &h.term {
                if known.contains(a.as_ref()) && known.insert((**b).clone()) {
                    consequences.push(fact((**b).clone()));
                }
            }
        }
        g.hyps.extend(consequences);
        if g.hyps.len() > 768 {
            return Err(NO.into());
        }
        if g.hyps.len() == end {
            break;
        }
    }
    Ok(())
}
fn flatten(t: Term, out: &mut Vec<Term>) {
    if let Term::Infix(Op::And, a, b) = t {
        flatten(*a, out);
        flatten(*b, out);
    } else if !out.contains(&t) {
        out.push(t);
    }
}
fn guard_rows(g: &Goal, conditions: Vec<Term>, defs: &DefinitionBodies) -> R<Branches> {
    let mut scalar = g.clone();
    scalar.hyps.retain(|h| {
        matches!(
            h.term,
            Term::Infix(Op::Eq | Op::Lt | Op::Le | Op::Gt | Op::Ge | Op::Ne, _, _)
        )
    });
    let mut out = Vec::new();
    for c in conditions {
        scalar.claim = c;
        if scalar.claim == Term::True
            || scalar.hyps.iter().any(|h| h.term == scalar.claim)
            || crate::native_proof::congruence::establish(&scalar)
        {
            out.push(vec![vec![-1]]);
        } else {
            out.extend(case(&scalar, defs)?.0);
        }
    }
    if out.is_empty() {
        out.push(vec![vec![-1]]);
    }
    Ok(out)
}
fn match_cell(
    h: &Term,
    left: &Term,
    right: &Term,
    outer: &BTreeSet<Bid>,
    indices: &[Term],
    fuel: &mut usize,
) -> R<Option<Vec<Term>>> {
    let Term::Forall(b, Carrier::Int, body) = h else {
        return Ok(None);
    };
    if outer.contains(&b.id) {
        return Ok(None);
    }
    let mut t = body.as_ref();
    let mut pre = Vec::new();
    while let Term::Infix(Op::Imp, a, c) = t {
        if pre.len() >= 6 {
            return Ok(None);
        }
        pre.push(a.as_ref());
        t = c;
    }
    let Term::Infix(Op::Eq, a, c) = t else {
        return Ok(None);
    };
    if app(a, "Makoto.Seq.get").is_none() && app(c, "Makoto.Seq.get").is_none() {
        return Ok(None);
    }
    for index in indices {
        let mut sub = |p: &Term| instance(p, &[(b.id, index)], outer, 0, fuel);
        let (Some(mut aa), Some(mut cc)) = (sub(a)?, sub(c)?) else {
            continue;
        };
        lengths(&mut aa, &mut 1024, 0)?;
        lengths(&mut cc, &mut 1024, 0)?;
        if !((&aa == left && &cc == right) || (&aa == right && &cc == left)) {
            continue;
        }
        let mut guards = Vec::new();
        let mut complete = true;
        for p in &pre {
            if let Some(p) = sub(p)? {
                flatten(p, &mut guards);
            } else {
                complete = false;
                break;
            }
        }
        if complete
            && !guards.iter().any(|p| {
                matches!(p, Term::False)
                    || matches!(p,Term::Infix(Op::Lt | Op::Gt | Op::Ne,x,y) if x==y)
            })
        {
            return Ok(Some(guards));
        }
    }
    Ok(None)
}
pub(in crate::native_proof) fn matrices(
    goal: &Goal,
    defs: &DefinitionBodies,
) -> R<(Branches, Option<String>)> {
    let mut fuel = 131072;
    if goal.hyps.len() > 384
        || goal.binders.len() > 256
        || !matches!(goal.claim, Term::Not(_) | Term::Match(..))
        || !bounded(&goal.claim, &mut fuel, 0)
        || !goal.hyps.iter().all(|h| bounded(&h.term, &mut fuel, 0))
    {
        return Err(NO.into());
    }
    let mut g = goal.clone();
    guards::simplify(&mut g);
    for _ in 0..2 {
        context::apply_implications(&mut g);
        cases::propagate_constructors(&mut g)?;
        context::simplify(&mut g)?;
    }
    if negative_return(&mut g, defs)?.is_none() {
        return Err(NO.into());
    }
    enrich(&mut g, defs)?;
    let outer = g.binders.iter().map(|b| b.bv.id).collect();
    let mut remaining = 32768;
    for h in g.hyps.iter().rev() {
        let (aa, bb) = match &h.term {
            Term::Infix(Op::Ne, a, b) => (a, b),
            Term::Not(t) => {
                let Term::Infix(Op::Eq, a, b) = t.as_ref() else {
                    continue;
                };
                (a, b)
            }
            _ => continue,
        };
        if app(aa, "Makoto.Seq.get").is_none() && app(bb, "Makoto.Seq.get").is_none() {
            continue;
        }
        let (mut left, mut right) = ((**aa).clone(), (**bb).clone());
        lengths(&mut left, &mut 2048, 0)?;
        lengths(&mut right, &mut 2048, 0)?;
        let mut idx = Vec::new();
        for side in [&left, &right] {
            if let Some([_, i]) = app(side, "Makoto.Seq.get") {
                walk(
                    i,
                    |x| {
                        if idx.len() < 12
                            && cases::closed_outer(x, &outer, None, &mut 64)
                            && !idx.contains(x)
                        {
                            idx.push(x.clone());
                        }
                    },
                    48,
                );
            }
        }
        for u in g.hyps.iter().rev() {
            if let Some(guards) = match_cell(&u.term, &left, &right, &outer, &idx, &mut remaining)?
            {
                return guard_rows(&g, guards, defs).map(|r| (r, None));
            }
        }
    }
    Err(NO.into())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native_proof::{kernel, search};
    use ukehi::term::{app as apply, infix, int, le, lt, seq_get, Bv};
    use ukehi::GoalBinder;

    #[test]
    fn a_mismatching_cell_refutes_only_its_own_guarded_universal() {
        let src = b"spec fn zeroes(s:Seq<u8>, limit:int)->bool { forall |j in 0..limit| s[j]==0 }";
        let prog = makoto_front::check_package(
            &[
                ("src/main.mkt", b"fn main() {}"),
                ("src/main.spec.mkt", src),
            ],
            &makoto_front::Options {
                package: "cells".into(),
                granted: None,
            },
        )
        .unwrap();
        let defs = DefinitionBodies::from_program(&prog.program).unwrap();
        let s = Bv::new("data");
        let other = Bv::new("other");
        let i = Bv::new("index");
        let end = Bv::new("end");
        let var = |b: &Bv, c| GoalBinder {
            bv: b.clone(),
            carrier: c,
            source: String::new(),
        };
        let list = Carrier::List(Box::new(Carrier::Int));
        for (in_range, same_list, mismatch) in [
            (true, true, true),
            (false, true, true),
            (true, false, true),
            (true, true, false),
        ] {
            let read = seq_get(if same_list { s.var() } else { other.var() }, i.var());
            let scope = if in_range {
                lt(i.var(), end.var())
            } else {
                le(end.var(), i.var())
            };
            let goal = Goal {
                binders: vec![
                    var(&s, list.clone()),
                    var(&other, list.clone()),
                    var(&i, Carrier::Int),
                    var(&end, Carrier::Int),
                ],
                hyps: vec![
                    fact(le(int(0), i.var())),
                    fact(scope),
                    fact(infix(if mismatch { Op::Ne } else { Op::Eq }, read, int(0))),
                ],
                claim: not(apply(
                    Term::SpecFn {
                        module: "main".into(),
                        name: "zeroes".into(),
                    },
                    vec![s.var(), end.var()],
                )),
            };
            let actual = matrices(&goal, &defs);
            let accepts = actual.as_ref().is_ok_and(|(rows, _)| {
                rows.iter()
                    .all(|r| search::refute(r).is_some_and(|w| kernel::check(r, &w).unwrap()))
            });
            assert_eq!(accepts, in_range && same_list && mismatch, "{actual:?}");
        }
    }
}
