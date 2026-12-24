//! One identity for each variable in scope.
//!
//! A bound variable keeps its identity when a term is copied, so a goal can contain the
//! same quantifier in a hypothesis and in its claim. The proof rules look a variable up by
//! identity and do not track which binder is nearest. They need a goal in which no binder
//! repeats the identity of a goal variable or of a binder around it.

use crate::model::Goal;
use crate::term::{fresh_bid, Bid, Bv, Pat, Term};
use std::collections::BTreeSet;

impl Goal {
    /// Whether an identity stands for two variables at some place in the goal.
    pub fn repeats_identity(&self) -> bool {
        let mut scope = BTreeSet::new();
        !self.binders.iter().all(|b| scope.insert(b.bv.id))
            || self.hyps.iter().any(|h| repeats(&h.term, &mut scope))
            || repeats(&self.claim, &mut scope)
    }

    /// Give each binder that repeats an identity in scope a new one. The goal keeps its
    /// meaning. Goal variables keep their identities.
    pub fn separate_identities(&mut self) {
        let mut scope: BTreeSet<Bid> = self.binders.iter().map(|b| b.bv.id).collect();
        for t in self.hyps.iter_mut().map(|h| &mut h.term).chain([&mut self.claim]) {
            if repeats(t, &mut scope) {
                separate(t, &mut scope);
            }
        }
    }
}

/// The binders of a term with the parts that each of them covers, then the other parts.
type Parts<'a> = (Vec<(&'a Bv, Vec<&'a Term>)>, Vec<&'a Term>);

fn parts(t: &Term) -> Parts<'_> {
    match t {
        Term::Forall(b, _, x) | Term::Exists(b, _, x) => (vec![(b, vec![x])], vec![]),
        Term::Let(b, _, v, x) => (vec![(b, vec![x])], vec![v]),
        Term::Dite(b, c, x, y) | Term::CDite(_, b, c, x, y) => (vec![(b, vec![x, y])], vec![c]),
        Term::Match(s, arms) => {
            let (mut bound, mut open) = (vec![], vec![s.as_ref()]);
            for (p, x) in arms {
                match p {
                    Pat::Some(Some(b)) => bound.push((b, vec![x])),
                    Pat::Some(None) | Pat::None | Pat::Ctor { .. } | Pat::Wild => open.push(x),
                }
            }
            (bound, open)
        }
        Term::App(f, xs) => (vec![], std::iter::once(f.as_ref()).chain(xs).collect()),
        Term::ListLit(_, xs) => (vec![], xs.iter().collect()),
        Term::StructLit(_, fs) => (vec![], fs.iter().map(|(_, x)| x).collect()),
        Term::Infix(_, a, b) | Term::StructUpdate(a, _, b) => (vec![], vec![a, b]),
        Term::Ite(a, b, c) | Term::CIte(_, a, b, c) => (vec![], vec![a, b, c]),
        Term::Not(x) | Term::Neg(x) | Term::BNot(x) | Term::Proj(x, _) => (vec![], vec![x]),
        Term::Var(_)
        | Term::Const(_)
        | Term::Hole
        | Term::Ctor { .. }
        | Term::SpecFn { .. }
        | Term::Int(_)
        | Term::Nat(_)
        | Term::True
        | Term::False
        | Term::BTrue
        | Term::BFalse
        | Term::Unit
        | Term::Type(_)
        | Term::NoneLit(_) => (vec![], vec![]),
    }
}

fn repeats(t: &Term, scope: &mut BTreeSet<Bid>) -> bool {
    let (bound, open) = parts(t);
    open.into_iter().any(|x| repeats(x, scope))
        || bound.into_iter().any(|(b, xs)| {
            if !scope.insert(b.id) {
                return true;
            }
            let found = xs.into_iter().any(|x| repeats(x, scope));
            scope.remove(&b.id);
            found
        })
}

fn separate(t: &mut Term, scope: &mut BTreeSet<Bid>) {
    match t {
        Term::Forall(b, _, x) | Term::Exists(b, _, x) => cover(b, &mut [x], scope),
        Term::Let(b, _, v, x) => {
            separate(v, scope);
            cover(b, &mut [x], scope);
        }
        Term::Dite(b, c, x, y) | Term::CDite(_, b, c, x, y) => {
            separate(c, scope);
            cover(b, &mut [x, y], scope);
        }
        Term::Match(s, arms) => {
            separate(s, scope);
            for (p, x) in arms {
                match p {
                    Pat::Some(Some(b)) => cover(b, &mut [x], scope),
                    Pat::Some(None) | Pat::None | Pat::Ctor { .. } | Pat::Wild => separate(x, scope),
                }
            }
        }
        _ => unbound(t).into_iter().for_each(|x| separate(x, scope)),
    }
}

/// A binder and the parts of the term that it covers.
fn cover(b: &mut Bv, xs: &mut [&mut Term], scope: &mut BTreeSet<Bid>) {
    if scope.contains(&b.id) {
        let new = fresh_bid();
        xs.iter_mut().for_each(|x| rename(x, b.id, new));
        b.id = new;
    }
    scope.insert(b.id);
    xs.iter_mut().for_each(|x| separate(x, scope));
    scope.remove(&b.id);
}

/// The parts of a term that binds nothing itself.
fn unbound(t: &mut Term) -> Vec<&mut Term> {
    match t {
        Term::App(f, xs) => std::iter::once(f.as_mut()).chain(xs).collect(),
        Term::ListLit(_, xs) => xs.iter_mut().collect(),
        Term::StructLit(_, fs) => fs.iter_mut().map(|(_, x)| x).collect(),
        Term::Infix(_, a, b) | Term::StructUpdate(a, _, b) => vec![a, b],
        Term::Ite(a, b, c) | Term::CIte(_, a, b, c) => vec![a, b, c],
        Term::Not(x) | Term::Neg(x) | Term::BNot(x) | Term::Proj(x, _) => vec![x],
        _ => vec![],
    }
}

/// Rename the free occurrences of a variable. An inner binder with the old identity hides it.
fn rename(t: &mut Term, old: Bid, new: Bid) {
    let go = |hidden: bool, x: &mut Term| {
        if !hidden {
            rename(x, old, new);
        }
    };
    match t {
        Term::Var(id) if *id == old => *id = new,
        Term::Forall(b, _, x) | Term::Exists(b, _, x) => go(b.id == old, x),
        Term::Let(b, _, v, x) => {
            go(false, v);
            go(b.id == old, x);
        }
        Term::Dite(b, c, x, y) | Term::CDite(_, b, c, x, y) => {
            go(false, c);
            go(b.id == old, x);
            go(b.id == old, y);
        }
        Term::Match(s, arms) => {
            go(false, s);
            for (p, x) in arms {
                go(matches!(p, Pat::Some(Some(b)) if b.id == old), x);
            }
        }
        _ => unbound(t).into_iter().for_each(|x| go(false, x)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::term::{and, eq, imp, int, lt, Carrier};
    use crate::{GoalBinder, Hyp};

    fn goal(x: &Bv, hyp: Term, claim: Term) -> Goal {
        let binders = vec![GoalBinder { bv: x.clone(), carrier: Carrier::Int, source: String::new() }];
        Goal { binders, hyps: vec![Hyp { origin: String::new(), term: hyp }], claim }
    }
    fn all(b: &Bv, x: Term) -> Term {
        Term::Forall(b.clone(), Carrier::Int, Box::new(x))
    }

    #[test]
    fn copies_in_different_places_may_share_an_identity() {
        let (x, b) = (Bv::new("x"), Bv::new("b"));
        let p = all(&b, lt(b.var(), x.var()));
        let g = goal(&x, p.clone(), and(p.clone(), p));
        assert!(!g.repeats_identity());
        let mut same = g.clone();
        same.separate_identities();
        assert_eq!(same, g);
    }

    #[test]
    fn each_kind_of_binder_is_separated_from_a_goal_variable() {
        let (x, y) = (Bv::new("x"), Bv::new("y"));
        let some = |b: &Bv, t: Term| Term::Match(Box::new(Term::Var(y.id)), vec![(Pat::None, x.var()), (Pat::Some(Some(b.clone())), t)]);
        // The first argument is the binder and the second one its occurrence.
        type Form<'a> = &'a dyn Fn(&Bv, Term) -> Term;
        let forms: [Form; 6] = [
            &all,
            &|b, t| Term::Exists(b.clone(), Carrier::Int, Box::new(t)),
            &|b, t| Term::Let(b.clone(), Carrier::Int, Box::new(x.var()), Box::new(t)),
            &|b, t| Term::Dite(b.clone(), Box::new(lt(x.var(), y.var())), Box::new(t.clone()), Box::new(t)),
            &|b, t| Term::CDite(Carrier::Int, b.clone(), Box::new(lt(x.var(), y.var())), Box::new(t.clone()), Box::new(t)),
            &some,
        ];
        for form in forms {
            let mut g = goal(&x, Term::True, form(&x, eq(x.var(), y.var())));
            assert!(g.repeats_identity());
            g.separate_identities();
            assert!(!g.repeats_identity());
            let (bound, _) = parts(&g.claim);
            let new = bound[0].0.clone();
            assert_ne!(new.id, x.id);
            // Occurrences outside the scope of the binder still name the goal variable.
            assert_eq!(g.claim, form(&new, eq(new.var(), y.var())));
        }
    }

    #[test]
    fn an_inner_binder_keeps_its_own_occurrences() {
        let (x, b) = (Bv::new("x"), Bv::new("b"));
        let mut g = goal(&x, all(&b, imp(lt(b.var(), x.var()), all(&b, lt(b.var(), int(3))))), Term::False);
        g.separate_identities();
        assert!(!g.repeats_identity());
        let Term::Forall(outer, _, body) = &g.hyps[0].term else { panic!() };
        let Term::Infix(_, guard, inner) = body.as_ref() else { panic!() };
        let Term::Forall(new, _, inner) = inner.as_ref() else { panic!() };
        assert_eq!(outer.id, b.id);
        assert_eq!(**guard, lt(b.var(), x.var()));
        assert_eq!(**inner, lt(new.var(), int(3)));
    }

    #[test]
    fn repeated_goal_variables_are_reported() {
        let x = Bv::new("x");
        let mut g = goal(&x, Term::True, Term::True);
        assert!(!g.repeats_identity());
        g.binders.push(g.binders[0].clone());
        assert!(g.repeats_identity());
    }
}
