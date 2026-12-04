//! Extra canonical scalar equations at a bounded number of observed helper calls.
use super::{small, Carrier, Context, DefinitionBodies, Goal, Hyp, Op, Substitute, Term, R};
use crate::term::infix;
use std::collections::BTreeSet;
pub(super) fn apply(
    defs: &DefinitionBodies,
    goal: &Goal,
    mut out: Goal,
    generated: &BTreeSet<(String, String)>,
) -> R<Goal> {
    let observed_computation = goal.hyps.iter().take(256).any(|h| {
        let Term::Infix(Op::Iff, l, r) = &h.term else {
            return false;
        };
        [l, r].iter().any(|side| {
            matches!(side.as_ref(),Term::App(f,xs) if matches!(f.as_ref(),Term::SpecFn{..})&&
        xs.iter().any(|x|matches!(x,Term::App(head,_) if matches!(head.as_ref(),Term::Const(_)))))
        })
    });
    let range_invariant = matches!(&goal.claim,Term::Infix(Op::Iff,_,r) if matches!(r.as_ref(),Term::Infix(Op::And,q,_) if matches!(q.as_ref(),Term::Forall(..))));
    if matches!(out.claim, Term::Infix(Op::Iff, ..))
        && (observed_computation
            || range_invariant
            || matches!(&goal.claim,Term::Infix(Op::Iff,l,r) if
        matches!((l.as_ref(),r.as_ref()),(Term::App(f,_),Term::App(g,_)) if
            f==g && matches!(f.as_ref(),Term::SpecFn{..}))))
    {
        // Supply one exact layer for small nonrecursive applications
        // on the original or unfolded side of a Boolean recurrence.
        // Subordinate recursive applications stay uninterpreted here.
        let mut names = vec![];
        fn names_in(t: &Term, out: &mut Vec<(String, String)>, left: &mut usize) {
            if *left == 0 || out.len() >= 8 {
                return;
            }
            *left -= 1;
            match t {
                Term::App(f, args) => {
                    if let Term::SpecFn { module, name } = f.as_ref() {
                        let key = (module.clone(), name.clone());
                        if !out.contains(&key) {
                            out.push(key);
                        }
                    }
                    for x in args {
                        names_in(x, out, left);
                    }
                }
                Term::Infix(_, a, b) => {
                    names_in(a, out, left);
                    names_in(b, out, left);
                }
                Term::Not(a) | Term::Neg(a) => names_in(a, out, left),
                _ => {}
            }
        }
        let mut budget = 8192;
        for h in out.hyps.iter().rev().take(256) {
            names_in(&h.term, &mut names, &mut budget);
        }
        let mut left = 16usize;
        for (m, n) in names {
            if generated.contains(&(m.clone(), n.clone())) || defs.recursive_body(&m, &n).is_some()
            {
                continue;
            }
            let Some(body) = defs.declaration_body(&m, &n) else {
                continue;
            };
            if body.result != Carrier::Int && !(range_invariant && body.result == Carrier::Prop) {
                continue;
            }
            let Ok((mut local, mut next)) = Context::select(defs, &out, Some((m, n))) else {
                continue;
            };
            let mut facts = vec![];
            for (call, value) in std::mem::take(&mut local.observed) {
                if left == 0 {
                    break;
                }
                let Term::App(_, args) = call else { continue };
                let env = body.params.iter().map(|(i, _)| *i).zip(args).collect();
                let Ok(rhs) = (Substitute {
                    locals: BTreeSet::new(),
                    fuel: &mut local.fuel,
                    env,
                    forbidden: BTreeSet::new(),
                    outer: &local.outer,
                })
                .copy(&body.term, 0) else {
                    continue;
                };
                if !small(&rhs, &local.outer, &mut 192) {
                    continue;
                }
                facts.push(Hyp {
                    term: infix(
                        if body.result == Carrier::Prop {
                            Op::Iff
                        } else {
                            Op::Eq
                        },
                        value,
                        rhs,
                    ),
                    origin: "canonical scalar helper equation".into(),
                });
                left -= 1;
            }
            if !facts.is_empty() {
                next.binders.extend(local.fresh);
                next.hyps.extend(facts);
                out = next;
            }
        }
    }
    Ok(out)
}
