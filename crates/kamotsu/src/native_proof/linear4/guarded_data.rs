//! Eliminate observations of a value joined from two Boolean arms.
//!
//! A counterexample fixes the value of the outer Boolean. In that arm we
//! may substitute the corresponding equations and the unconditional ones.
//! Requiring both implications preserves every counterexample, including
//! paths on which no equation is available. No case is assumed reachable.
use super::{subterms, Prep, LIMIT, MAX_FACTS, MAX_VISITS, R};
use std::collections::BTreeMap;
use ukehi::term::{and, eq, imp, not, Bid, Carrier, Op, Term};
use ukehi::{DefinitionBodies, Goal};

const MAX_ROUNDS: usize = 12;
const MAX_COPY: usize = 128;

fn assignment(t: &Term) -> Option<(Bid, &Term)> {
    let Term::Infix(Op::Eq, left, right) = t else {
        return None;
    };
    let Term::Var(id) = left.as_ref() else {
        return None;
    };
    Some((*id, right))
}

// Pick a single discriminant, in reverse statement order. It must be an
// outer Boolean and the assignment must name a value in the conclusion.
fn discriminant(p: &Prep) -> Option<Bid> {
    let mut vars = std::collections::BTreeSet::new();
    super::variables(&p.goal.claim, &mut vars);
    for h in p.goal.hyps.iter().rev() {
        let Term::Infix(Op::Imp, guard, body) = &h.term else {
            continue;
        };
        let Some((id, _)) = assignment(body) else {
            continue;
        };
        if !vars.contains(&id) || !matches!(p.carriers.get(&id), Some(Carrier::Named { .. })) {
            continue;
        }
        let Some((b, Term::BFalse | Term::BTrue)) = assignment(guard) else {
            continue;
        };
        if p.carriers.get(&b) == Some(&Carrier::Bool) {
            return Some(b);
        }
    }
    None
}

fn simplify(t: &Term) -> Option<Term> {
    use Term::*;
    match t {
        Infix(Op::Eq, a, b) => match (a.as_ref(), b.as_ref()) {
            (Int(n), Int(m)) => Some(if n == m { True } else { False }),
            (BTrue, BTrue) | (BFalse, BFalse) => Some(True),
            (BTrue, BFalse) | (BFalse, BTrue) => Some(False),
            _ => None,
        },
        Infix(Op::Iff, a, b) => match (a.as_ref(), b.as_ref()) {
            (True, x) | (x, True) => Some(x.clone()),
            (False, x) | (x, False) => Some(not(x.clone())),
            _ => None,
        },
        Infix(Op::Imp, a, b) => match (a.as_ref(), b.as_ref()) {
            (False, _) | (_, True) => Some(True),
            (True, x) => Some(x.clone()),
            _ => None,
        },
        Ite(c, a, b) | CIte(_, c, a, b) => match c.as_ref() {
            True => Some(*a.clone()),
            False => Some(*b.clone()),
            _ => None,
        },
        _ => None,
    }
}

fn arm(p: &mut Prep, guard: &Term, budget: &mut usize) -> R<Term> {
    let mut replacements = BTreeMap::new();
    for h in &p.goal.hyps {
        let fact = match &h.term {
            Term::Infix(Op::Imp, g, a) if g.as_ref() == guard => a.as_ref(),
            t => t,
        };
        let Some((id, rhs)) = assignment(fact) else {
            continue;
        };
        if !p.carriers.contains_key(&id) || !p.closed(rhs) {
            continue;
        }
        let mut nodes = Vec::new();
        subterms(rhs, &mut nodes);
        // Never duplicate binder identities or substitute a local variable.
        if nodes.len() > MAX_COPY
            || nodes.iter().any(|x| {
                matches!(
                    x,
                    Term::Forall(..)
                        | Term::Exists(..)
                        | Term::Let(..)
                        | Term::Match(..)
                        | Term::Dite(..)
                        | Term::CDite(..)
                        | Term::Hole
                )
            })
        {
            continue;
        }
        replacements.insert(id, (rhs.clone(), nodes.len()));
    }
    let mut claim = p.goal.claim.clone();
    for _ in 0..MAX_ROUNDS {
        let mut changed = false;
        claim = p.map(claim, &mut |p, t| {
            let next = match t {
                Term::Var(id) => {
                    let Some((value, size)) = replacements.get(id) else {
                        return Ok(None);
                    };
                    *budget = budget.checked_sub(*size).ok_or(LIMIT)?;
                    Some(value.clone())
                }
                Term::App(f, args) => match (f.as_ref(), args.as_slice()) {
                    (Term::Const(helper), [arg]) => p
                        .definitions
                        .datatypes()
                        .constructor_observation(helper, arg),
                    _ => None,
                },
                _ => simplify(t),
            };
            changed |= next.is_some();
            Ok(next)
        })?;
        if !changed {
            return Ok(claim);
        }
    }
    Err(LIMIT.into())
}

pub(super) fn prepare(goal: &Goal, definitions: &DefinitionBodies) -> R<Goal> {
    if goal.hyps.len() > MAX_FACTS {
        return Err(LIMIT.into());
    }
    let mut p = Prep::new(goal.clone(), definitions);
    let Some(id) = discriminant(&p) else {
        // A successful match can already have established its guard. In
        // that case no split is needed, but every use must match that guard.
        return reached(&mut p);
    };
    let yes = eq(Term::Var(id), Term::BTrue);
    let no = eq(Term::Var(id), Term::BFalse);
    let mut budget = MAX_VISITS / 4;
    let a = arm(&mut p, &yes, &mut budget)?;
    let b = arm(&mut p, &no, &mut budget)?;
    if a == b || a == goal.claim || b == goal.claim {
        return Err("no distinct reductions in both arms".into());
    }
    p.goal.claim = and(imp(yes, a), imp(no, b));
    // Drop the composite facts once the conclusion is scalar. Weakening
    // avoids branching over unrelated well-formedness facts of each payload.
    p.goal.hyps.retain(|h| {
        let mut nodes = Vec::new();
        subterms(&h.term, &mut nodes);
        !nodes.iter().any(|s| matches!(s, Term::Var(v) if matches!(p.carriers.get(v), Some(Carrier::Named { .. }))))
    });
    super::prepare(&p.goal, definitions)
}

// Normalize aliases by unconditional outer equalities only. A bounded walk
// suffices even if opposite equalities are both present.
fn aliases(p: &mut Prep, t: Term, links: &BTreeMap<Bid, Bid>) -> R<Term> {
    p.map(t, &mut |_, t| {
        let Term::Var(id) = t else { return Ok(None) };
        let mut root = *id;
        for _ in 0..MAX_ROUNDS {
            let Some(&next) = links.get(&root) else { break };
            root = next;
        }
        Ok((root != *id).then_some(Term::Var(root)))
    })
}

// A path containing an explicit enum discriminant equation. Only
// binder-free equations over outer variables may be copied into the claim.
fn reached(p: &mut Prep) -> R<Goal> {
    // Preserve a leading guarded view until its discriminant is evaluated.
    // Introducing the implication first would move the test to the context.
    let implication = matches!(&p.goal.claim, Term::Infix(Op::Imp, _, _));
    let view = matches!(&p.goal.claim, Term::Infix(Op::Imp, _, body)
        if matches!(body.as_ref(), Term::Infix(Op::Eq, left, _)
            if matches!(left.as_ref(), Term::Proj(base, field)
                if field == "elems" && matches!(base.as_ref(), Term::Ite(..) | Term::CIte(..)))));
    super::constructor::prepare(p)?;
    if implication && p.goal.claim.is_true() {
        // A known constructor can refute a success guard even when the
        // guarded body contains multiple observations or an index.
        return Ok(Goal {
            binders: p.goal.binders.clone(),
            hyps: vec![],
            claim: Term::True,
        });
    }
    let mut links = BTreeMap::new();
    for h in &p.goal.hyps {
        if let Some((a, Term::Var(b))) = assignment(&h.term) {
            if p.carriers.contains_key(&a) && p.carriers.get(&a) == p.carriers.get(b) {
                links.insert(a, *b);
            }
        }
    }
    let mut guards = Vec::new();
    let mut facts = Vec::new();
    for i in 0..p.goal.hyps.len() {
        let t = &p.goal.hyps[i].term;
        let mut nodes = Vec::new();
        subterms(t, &mut nodes);
        if nodes.len() > MAX_COPY
            || !p.closed(t)
            || nodes.iter().any(|n| {
                matches!(
                    n,
                    Term::Hole
                        | Term::Forall(..)
                        | Term::Exists(..)
                        | Term::Let(..)
                        | Term::Match(..)
                        | Term::Dite(..)
                        | Term::CDite(..)
                )
            })
        {
            continue;
        }
        let fact = aliases(p, t.clone(), &links)?;
        if let Term::Infix(Op::Eq, a, b) = &fact {
            if let (Term::App(f, args), Term::Int(_)) = (a.as_ref(), b.as_ref()) {
                if let (Term::Const(name), [Term::Var(id)]) = (f.as_ref(), args.as_slice()) {
                    if p.carriers
                        .get(id)
                        .and_then(|c| p.definitions.datatypes().enum_tag(c))
                        == Some(*name)
                    {
                        guards.push(fact.clone());
                    }
                }
            }
        }
        facts.push(fact);
    }
    // A record projection may have exposed an unconditional length
    // bound. Its view equations require no match. Conditional premises
    // below still require their exact tag, regardless of the claim.
    let length_bound = matches!(&p.goal.claim, Term::Infix(Op::Le, left, _)
        if matches!(left.as_ref(), Term::App(f, args)
            if **f == Term::Const("Makoto.Seq.len")
                && matches!(args.as_slice(), [Term::Proj(_, field)] if field == "elems")));
    let mut active = false;
    let claim = std::mem::replace(&mut p.goal.claim, Term::True);
    let claim = p.map(claim, &mut |_, t| {
        if view && matches!(t, Term::Ite(..) | Term::CIte(..)) {
            if let Some(term) = simplify(t) {
                active = true;
                return Ok(Some(term));
            }
        }
        Ok(None)
    })?;
    let mut rules = Vec::new();
    for fact in facts {
        let equation = match fact {
            Term::Infix(Op::Imp, g, e) if guards.contains(&g) => {
                active = true;
                *e
            }
            other => other,
        };
        let Term::Infix(Op::Eq, left, right) = equation else {
            continue;
        };
        // A move out of the matched value or a view equality from its
        // postcondition. Never infer the converse of an implication.
        match (left.as_ref(), right.as_ref()) {
            (Term::Var(_), Term::App(..)) => {}
            (Term::Proj(_, name), Term::Var(_) | Term::ListLit(..) | Term::Proj(..))
                if name == "elems" => {}
            (Term::Proj(_, name), Term::App(f, args))
                if name == "elems"
                    && args.len() == 2
                    && **f == Term::Const("Makoto.Seq.concat") => {}
            _ => continue,
        }
        let key = p.map(*left, &mut |_, t| match t {
            Term::Ite(g, yes, _) | Term::CIte(_, g, yes, _) if guards.contains(g) => {
                Ok(Some(*yes.clone()))
            }
            _ => Ok(None),
        })?;
        rules.push((key, *right));
    }
    if (!active && !length_bound) || rules.is_empty() {
        return Err("no established arm equation".into());
    }
    let mut claim = aliases(p, claim, &links)?;
    let mut budget = MAX_VISITS / 4;
    for _ in 0..MAX_ROUNDS {
        let mut changed = false;
        claim = p.map(claim, &mut |_, t| {
            if let Term::Infix(Op::Eq, a, b) = t {
                if a == b && matches!(a.as_ref(), Term::Var(_)) {
                    return Ok(Some(Term::True));
                }
            }
            if let Term::App(f, args) = t {
                if **f == Term::Const("Makoto.Seq.concat") {
                    if let [Term::ListLit(_, xs), tail] = args.as_slice() {
                        if xs.is_empty() {
                            changed = true;
                            return Ok(Some(tail.clone()));
                        }
                    }
                }
            }
            if let Some((_, rhs)) = rules.iter().find(|(key, _)| key == t) {
                budget = budget.checked_sub(MAX_COPY).ok_or(LIMIT)?;
                changed = true;
                return Ok(Some(rhs.clone()));
            }
            Ok(None)
        })?;
        if !changed {
            // Only a self-contained conclusion may finish the proof.
            let mut reduced = Goal {
                binders: p.goal.binders.clone(),
                hyps: vec![],
                claim,
            };
            p.definitions.compute(&mut reduced);
            return super::prepare(&reduced, p.definitions);
        }
    }
    Err(LIMIT.into())
}
