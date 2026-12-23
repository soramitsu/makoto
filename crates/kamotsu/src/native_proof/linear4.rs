//! [0.2] The goal preparation of `makoto-linear/4` (A3 §5). Every rule rewrites the
//! verifier-selected goal into one that implies it:
//!
//! - a positive premise is weakened to a consequence under its original guards, or
//! - a subterm is replaced by a term equal to it under the definitions of A1 §11.2 (for
//!   every value of its free variables), or
//! - the whole claim is strengthened to sufficient side conditions, or
//! - a closed subterm (one whose variables are all outer binders) is replaced, at every
//!   occurrence, by a fresh outer binder, and the added facts hold when that binder takes
//!   the subterm's value.
//!
//! In each case every counterexample to the original goal extends to a counterexample to
//! the prepared goal, so refuting the prepared goal establishes the original one. Each rule
//! fires only on the exact term shapes Ukehi's rules version 2 emit (ch. 04 §9.3, A1 §11)
//! and leaves every other term unchanged. A goal without those shapes, products or wide
//! literals is returned unchanged.
mod big_integers;
mod branch_reads;
mod closed_store;
mod closed_vector;
mod constructor;
mod contiguous;
mod exact;
mod field_slice;
mod finite_collections;
mod guarded_data;
mod guarded_push;
mod host_equality;
mod intervals;
mod joined_reads;
mod list_writes;
mod map_cancel;
mod map_updates;
mod products;
mod record_paths;
mod records;
mod sequences;
mod structural_wf;
mod tags;
mod vector_slice;
mod wide;

use std::collections::{BTreeMap, BTreeSet};
use ukehi::term::{Bid, Bv, Carrier, Pat, Term};
use ukehi::{DefinitionBodies, Goal, GoalBinder, Hyp};

pub(super) type R<T> = Result<T, String>;

const MAX_FRESH: usize = 48;
const MAX_FACTS: usize = 96;
const MAX_VISITS: usize = 1 << 18;
pub(super) const LIMIT: &str = "native proof limit: makoto-linear/4 preparation";

/// The prepared goal. Replay regenerates it from the original goal; evidence never
/// supplies a prepared term.
pub(super) fn prepare(goal: &Goal, definitions: &DefinitionBodies) -> R<Goal> {
    prepare_with(goal, definitions, |_| Ok(()))
}

/// Arithmetic on integers of any size, with a few named constants and exact relations.
pub(super) fn prepare_big_integers(goal: &Goal, definitions: &DefinitionBodies) -> R<Goal> {
    big_integers_with_values(goal, definitions).map(|(goal, _)| goal)
}

/// The prepared goal, with the value that the canonical assignment gives each constant and
/// quotient, as a term over the binders before it.
pub(super) fn big_integers_with_values(
    goal: &Goal,
    definitions: &DefinitionBodies,
) -> R<(Goal, Vec<(Term, Term)>)> {
    let mut prep = Prep::new(big_integers::evaluate(goal, definitions)?, definitions);
    list_writes::prepare(&mut prep)?;
    tags::prepare(&mut prep)?;
    let values = big_integers::normalize(&mut prep)?;
    Ok((prep.goal, values))
}

pub(super) fn prepare_contiguous(goal: &Goal, definitions: &DefinitionBodies) -> R<Goal> {
    prepare_with(goal, definitions, contiguous::normalize)
}

pub(super) fn prepare_joined_reads(goal: &Goal, definitions: &DefinitionBodies) -> R<Goal> {
    prepare_with(goal, definitions, joined_reads::normalize)
}

pub(super) fn prepare_branch_reads(goal: &Goal, definitions: &DefinitionBodies) -> R<Goal> {
    prepare_with(goal, definitions, branch_reads::normalize)
}

pub(super) fn prepare_vector_slice(goal: &Goal) -> R<Goal> {
    vector_slice::prepare(goal)
}

pub(super) fn prepare_field_slice(goal: &Goal, definitions: &DefinitionBodies) -> R<Goal> {
    field_slice::prepare(goal, definitions)
}

pub(super) fn prepare_frame_reads(goal: &Goal, definitions: &DefinitionBodies) -> R<Goal> {
    prepare_with(goal, definitions, branch_reads::frame)
}

pub(super) fn prepare_signed_ranges(goal: &Goal, definitions: &DefinitionBodies) -> R<Goal> {
    prepare_with(goal, definitions, intervals::signed_ranges)
}

pub(super) fn prepare_offset_frames(goal: &Goal, definitions: &DefinitionBodies) -> R<Goal> {
    prepare_with(goal, definitions, intervals::offset_frames)
}

pub(super) fn prepare_push(goal: &Goal, definitions: &DefinitionBodies) -> R<Goal> {
    if !goal.binders.iter().any(|b| matches!(b.carrier, Carrier::Vector(_))) {
        return Err("no vector binder".into());
    }
    prepare_with(goal, definitions, guarded_push::normalize)
}

pub(super) fn prepare_host(goal: &Goal, definitions: &DefinitionBodies) -> R<Goal> {
    prepare_with(goal, definitions, |p| host_equality::prepare(p, host_equality::Profile::Host))
}

pub(super) fn prepare_crypto(goal: &Goal, definitions: &DefinitionBodies) -> R<Goal> {
    prepare_with(goal, definitions, |p| host_equality::prepare(p, host_equality::Profile::Crypto))
}

pub(super) fn prepare_contract_models(goal: &Goal, definitions: &DefinitionBodies) -> R<Goal> {
    if !definitions.contract_models(goal) {
        return Err("contract models do not establish the assertion".into());
    }
    Ok(Goal { binders: vec![], hyps: vec![], claim: Term::True })
}

/// The ordinary portfolio first tries the stronger statement that forgets
/// these facts. Only this selector may use the full guarded call relation.
pub(super) fn prepare_symbolic_models(
    obligation: &ukehi::Obligation,
    definitions: &DefinitionBodies,
) -> R<Goal> {
    if !obligation.has_symbolic_models() {
        return Err("no symbolic contract application".into());
    }
    prepare(&obligation.goal, definitions)
}

pub(super) fn prepare_contract_cases(goal: &Goal, definitions: &DefinitionBodies) -> R<Goal> {
    if !definitions.contract_cases(goal) {
        return Err("finite contract cases do not establish the assertion".into());
    }
    Ok(Goal { binders: vec![], hyps: vec![], claim: Term::True })
}

pub(super) fn prepare_closed_store(goal: &Goal, definitions: &DefinitionBodies) -> R<Goal> {
    closed_store::prepare(goal, definitions)
}

pub(super) fn prepare_record_paths(goal: &Goal, definitions: &DefinitionBodies) -> R<Goal> {
    record_paths::prepare(goal, definitions)
}

pub(super) fn prepare_structural_wf(goal: &Goal, definitions: &DefinitionBodies) -> R<Goal> {
    structural_wf::prepare(goal, definitions)
}

pub(super) fn prepare_fold_step(goal: &Goal, definitions: &DefinitionBodies) -> R<Goal> {
    if !definitions.fold_step(goal) {
        return Err("no guarded fold step".into());
    }
    Ok(Goal {
        binders: vec![],
        hyps: vec![],
        claim: Term::True,
    })
}

pub(super) fn prepare_map_cancel(goal: &Goal, definitions: &DefinitionBodies) -> R<Goal> {
    map_cancel::prepare(goal, definitions)
}

pub(super) fn prepare_map_updates(goal: &Goal, _: &DefinitionBodies) -> R<Goal> {
    map_updates::prepare(goal)
}

pub(super) fn prepare_collections(goal: &Goal, definitions: &DefinitionBodies) -> R<Goal> {
    finite_collections::prepare(goal, definitions)
}

pub(super) fn prepare_guarded_data(goal: &Goal, definitions: &DefinitionBodies) -> R<Goal> {
    guarded_data::prepare(goal, definitions)
}

pub(super) fn prepare_records(goal: &Goal, definitions: &DefinitionBodies) -> R<Goal> {
    records::prepare(goal, definitions)
}

pub(super) fn prepare_sequences(goal: &Goal, definitions: &DefinitionBodies) -> R<Goal> {
    sequences::prepare(goal, definitions, false)
}

pub(super) fn prepare_record_concat(goal: &Goal, definitions: &DefinitionBodies) -> R<Goal> {
    sequences::prepare(goal, definitions, true)
}

pub(super) fn prepare_equality(goal: &Goal, definitions: &DefinitionBodies) -> R<Goal> {
    prepare_with(goal, definitions, constructor::equality)
}

pub(super) fn prepare_constructor(goal: &Goal, definitions: &DefinitionBodies) -> R<Goal> {
    prepare_with(goal, definitions, constructor::prepare)
}

fn prepare_with(goal: &Goal, definitions: &DefinitionBodies, normalize: fn(&mut Prep) -> R<()>) -> R<Goal> {
    // Right introduction of the claim's leading universals and implications (the version 3
    // rule) makes the index of a frame claim an outer binder, so its reads are closed.
    let opened = super::quantifiers::open(goal).unwrap_or_else(|_| goal.clone());
    let mut prep = Prep::new(opened, definitions);
    normalize(&mut prep)?;
    list_writes::prepare(&mut prep)?;
    tags::prepare(&mut prep)?;
    // Products read the literal bounds before wide literals are re-expressed.
    products::prepare(&mut prep)?;
    wide::prepare(&mut prep)?;
    if !prep.changed {
        return Ok(goal.clone());
    }
    Ok(prep.goal)
}

pub(super) struct Prep<'a> {
    pub goal: Goal,
    pub definitions: &'a DefinitionBodies,
    pub carriers: BTreeMap<Bid, Carrier>,
    fresh: usize,
    facts: usize,
    visits: usize,
    pub changed: bool,
}

impl<'a> Prep<'a> {
    fn new(goal: Goal, definitions: &'a DefinitionBodies) -> Self {
        let carriers = goal.binders.iter().map(|b| (b.bv.id, b.carrier.clone())).collect();
        Self { goal, definitions, carriers, fresh: 0, facts: 0, visits: MAX_VISITS, changed: false }
    }

    /// A fresh outer binder, declared after every existing binder.
    pub fn fresh(&mut self, spelling: &str, carrier: Carrier, source: &str) -> R<Term> {
        if self.fresh >= MAX_FRESH {
            return Err(LIMIT.into());
        }
        self.fresh += 1;
        let bv = Bv::new(spelling);
        let var = bv.var();
        self.carriers.insert(bv.id, carrier.clone());
        self.goal.binders.push(GoalBinder { bv, carrier, source: source.into() });
        self.changed = true;
        Ok(var)
    }

    /// A hypothesis added after every existing one.
    pub fn fact(&mut self, term: Term, origin: &str) -> R<()> {
        if self.facts >= MAX_FACTS {
            return Err(LIMIT.into());
        }
        self.facts += 1;
        self.goal.hyps.push(Hyp { term, origin: origin.into() });
        self.changed = true;
        Ok(())
    }

    /// Whether every variable of `t` is an outer binder, so that `t` denotes one value in
    /// each counterexample and may be named by a fresh outer binder.
    pub fn closed(&self, t: &Term) -> bool {
        let mut vars = BTreeSet::new();
        variables(t, &mut vars);
        vars.iter().all(|v| self.carriers.contains_key(v))
    }

    /// The carrier of a list term built from outer variables by the list helpers.
    pub fn list_carrier(&self, t: &Term) -> Option<Carrier> {
        match t {
            Term::Var(id) => self.carriers.get(id).filter(|c| matches!(c, Carrier::List(_))).cloned(),
            Term::ListLit(c, _) => Some(Carrier::List(Box::new(c.clone()))),
            Term::App(h, args) => match (h.as_ref(), args.first()) {
                (
                    Term::Const(
                        "Makoto.Seq.update"
                        | "Makoto.Seq.push"
                        | "Makoto.Seq.concat"
                        | "Makoto.Seq.subrange"
                        | "Makoto.V2.list_set"
                        | "Makoto.V2.list_slice"
                        | "Makoto.V2.list_splice",
                    ),
                    Some(l),
                ) => self.list_carrier(l),
                _ => None,
            },
            _ => None,
        }
    }

    /// Rewrite every hypothesis and the claim bottom-up with `f`, which returns a
    /// replacement for a node or `None` to keep it.
    pub fn rewrite(&mut self, f: &mut dyn FnMut(&mut Self, &Term) -> R<Option<Term>>) -> R<()> {
        let mut hyps = std::mem::take(&mut self.goal.hyps);
        for h in &mut hyps {
            let t = std::mem::replace(&mut h.term, Term::True);
            h.term = self.map(t, f)?;
        }
        // Facts added while rewriting follow the original hypotheses.
        let added = std::mem::replace(&mut self.goal.hyps, hyps);
        self.goal.hyps.extend(added);
        let claim = std::mem::replace(&mut self.goal.claim, Term::True);
        self.goal.claim = self.map(claim, f)?;
        Ok(())
    }

    fn map(&mut self, t: Term, f: &mut dyn FnMut(&mut Self, &Term) -> R<Option<Term>>) -> R<Term> {
        self.visits = self.visits.checked_sub(1).ok_or(LIMIT)?;
        let mut m = |p: &mut Self, t: Box<Term>| p.map(*t, f).map(Box::new);
        let rebuilt = match t {
            Term::App(h, args) => {
                let h = m(self, h)?;
                let args = args.into_iter().map(|a| self.map(a, f)).collect::<R<Vec<_>>>()?;
                Term::App(h, args)
            }
            Term::Infix(op, a, b) => {
                let a = m(self, a)?;
                Term::Infix(op, a, m(self, b)?)
            }
            Term::Not(a) => Term::Not(m(self, a)?),
            Term::Neg(a) => Term::Neg(m(self, a)?),
            Term::BNot(a) => Term::BNot(m(self, a)?),
            Term::Forall(b, c, body) => Term::Forall(b, c, m(self, body)?),
            Term::Exists(b, c, body) => Term::Exists(b, c, m(self, body)?),
            Term::Let(b, c, v, body) => {
                let v = m(self, v)?;
                Term::Let(b, c, v, m(self, body)?)
            }
            Term::Ite(c, a, b) => {
                let c = m(self, c)?;
                let a = m(self, a)?;
                Term::Ite(c, a, m(self, b)?)
            }
            Term::Dite(w, c, a, b) => {
                let c = m(self, c)?;
                let a = m(self, a)?;
                Term::Dite(w, c, a, m(self, b)?)
            }
            Term::CIte(k, c, a, b) => {
                let c = m(self, c)?;
                let a = m(self, a)?;
                Term::CIte(k, c, a, m(self, b)?)
            }
            Term::CDite(k, w, c, a, b) => {
                let c = m(self, c)?;
                let a = m(self, a)?;
                Term::CDite(k, w, c, a, m(self, b)?)
            }
            Term::Match(s, arms) => {
                let s = m(self, s)?;
                let arms = arms
                    .into_iter()
                    .map(|(p, body)| Ok((p, self.map(body, f)?)))
                    .collect::<R<Vec<_>>>()?;
                Term::Match(s, arms)
            }
            Term::Proj(e, name) => Term::Proj(m(self, e)?, name),
            Term::StructLit(c, fields) => Term::StructLit(
                c,
                fields.into_iter().map(|(n, v)| Ok((n, self.map(v, f)?))).collect::<R<Vec<_>>>()?,
            ),
            Term::StructUpdate(e, name, v) => {
                let e = m(self, e)?;
                Term::StructUpdate(e, name, m(self, v)?)
            }
            Term::ListLit(c, items) => {
                Term::ListLit(c, items.into_iter().map(|a| self.map(a, f)).collect::<R<Vec<_>>>()?)
            }
            leaf @ (Term::Var(_)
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
            | Term::NoneLit(_)) => leaf,
        };
        match f(self, &rebuilt)? {
            Some(replacement) => {
                self.changed = true;
                Ok(replacement)
            }
            None => Ok(rebuilt),
        }
    }
}

/// Every variable occurrence, bound or free. Ukehi binder identities are unique, so a
/// bound variable never coincides with an outer binder.
pub(super) fn variables(t: &Term, out: &mut BTreeSet<Bid>) {
    match t {
        Term::Var(id) => {
            out.insert(*id);
        }
        Term::App(h, args) => {
            variables(h, out);
            args.iter().for_each(|a| variables(a, out));
        }
        Term::Infix(_, a, b) | Term::StructUpdate(a, _, b) | Term::Let(_, _, a, b) => {
            variables(a, out);
            variables(b, out);
        }
        Term::Not(a)
        | Term::Neg(a)
        | Term::BNot(a)
        | Term::Forall(_, _, a)
        | Term::Exists(_, _, a)
        | Term::Proj(a, _) => variables(a, out),
        Term::Ite(c, a, b) | Term::Dite(_, c, a, b) | Term::CIte(_, c, a, b) | Term::CDite(_, _, c, a, b) => {
            variables(c, out);
            variables(a, out);
            variables(b, out);
        }
        Term::Match(s, arms) => {
            variables(s, out);
            for (p, body) in arms {
                if let Pat::Some(Some(b)) = p {
                    out.insert(b.id);
                }
                variables(body, out);
            }
        }
        Term::StructLit(_, fields) => fields.iter().for_each(|(_, v)| variables(v, out)),
        Term::ListLit(_, items) => items.iter().for_each(|a| variables(a, out)),
        Term::Const(_)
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
        | Term::NoneLit(_) => {}
    }
}

/// Every subterm, in preorder.
pub(super) fn subterms<'t>(t: &'t Term, out: &mut Vec<&'t Term>) {
    out.push(t);
    match t {
        Term::App(h, args) => {
            subterms(h, out);
            args.iter().for_each(|a| subterms(a, out));
        }
        Term::Infix(_, a, b) | Term::StructUpdate(a, _, b) | Term::Let(_, _, a, b) => {
            subterms(a, out);
            subterms(b, out);
        }
        Term::Not(a)
        | Term::Neg(a)
        | Term::BNot(a)
        | Term::Forall(_, _, a)
        | Term::Exists(_, _, a)
        | Term::Proj(a, _) => subterms(a, out),
        Term::Ite(c, a, b) | Term::Dite(_, c, a, b) | Term::CIte(_, c, a, b) | Term::CDite(_, _, c, a, b) => {
            subterms(c, out);
            subterms(a, out);
            subterms(b, out);
        }
        Term::Match(s, arms) => {
            subterms(s, out);
            arms.iter().for_each(|(_, body)| subterms(body, out));
        }
        Term::StructLit(_, fields) => fields.iter().for_each(|(_, v)| subterms(v, out)),
        Term::ListLit(_, items) => items.iter().for_each(|a| subterms(a, out)),
        _ => {}
    }
}

/// The top-level conjuncts of the hypotheses: the facts that hold unconditionally.
pub(super) fn conjuncts(goal: &Goal) -> Vec<&Term> {
    fn split<'t>(t: &'t Term, out: &mut Vec<&'t Term>) {
        if let Term::Infix(ukehi::term::Op::And, a, b) = t {
            split(a, out);
            split(b, out);
        } else {
            out.push(t);
        }
    }
    let mut out = Vec::new();
    goal.hyps.iter().for_each(|h| split(&h.term, &mut out));
    out
}

/// `head args…` with a constant head.
pub(super) fn applied<'t>(t: &'t Term, head: &str) -> Option<&'t [Term]> {
    match t {
        Term::App(h, args) if matches!(h.as_ref(), Term::Const(c) if *c == head) => Some(args),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::BigInt;
    use ukehi::term::{app, eq, infix, int, le, Op};

    fn goal(binders: &[(&Bv, Carrier)], hyps: Vec<Term>, claim: Term) -> Goal {
        Goal {
            binders: binders
                .iter()
                .map(|(bv, carrier)| GoalBinder { bv: (*bv).clone(), carrier: carrier.clone(), source: String::new() })
                .collect(),
            hyps: hyps.into_iter().map(|term| Hyp { term, origin: String::new() }).collect(),
            claim,
        }
    }

    #[test]
    fn shapes_outside_the_rules_are_left_unchanged() {
        let defs = DefinitionBodies::default();
        let (x, y, l) = (Bv::new("x"), Bv::new("y"), Bv::new("l"));
        let list = Carrier::List(Box::new(Carrier::Int));
        let w = Bv::new("w");
        let cases = [
            // No 0.2 shape.
            goal(&[(&x, Carrier::Int)], vec![le(int(0), x.var())], le(x.var(), int(9))),
            // A product with an unbounded factor, and one with a literal factor.
            goal(
                &[(&x, Carrier::Int), (&y, Carrier::Int)],
                vec![le(int(0), x.var()), le(x.var(), int(9))],
                le(infix(Op::Mul, x.var(), y.var()), infix(Op::Mul, int(3), x.var())),
            ),
            // A slice whose bounds mention a variable bound in a premise is not closed.
            goal(
                &[(&l, list.clone())],
                vec![Term::Forall(
                    w.clone(),
                    Carrier::Int,
                    Box::new(eq(
                        app(Term::Const("Makoto.V2.list_slice"), vec![l.var(), w.var(), w.var()]),
                        l.var(),
                    )),
                )],
                Term::False,
            ),
            // A literal past 129 bits.
            goal(&[(&x, Carrier::Int)], vec![], le(x.var(), Term::Int(BigInt::from(1) << 140))),
            // A tag helper the package does not define.
            goal(&[(&x, Carrier::Int)], vec![], eq(app(Term::Const("MakotoPkg.m_main.tag_E"), vec![x.var()]), int(0))),
        ];
        for g in cases {
            assert_eq!(prepare(&g, &defs).unwrap(), g);
        }
    }

    #[test]
    fn a_different_window_guard_cannot_justify_a_read() {
        use ukehi::term::{imp, seq_get, seq_len};
        let defs = DefinitionBodies::default();
        let list = Carrier::List(Box::new(Carrier::Int));
        let (old, bytes, new) = (Bv::new("old"), Bv::new("bytes"), Bv::new("new"));
        let g = |end: i64| {
            let window = ukehi::term::conj_keep(vec![
                le(int(0), int(1)), le(int(1), int(3)), le(int(end), seq_len(old.var())),
            ]);
            let splice = app(Term::Const("Makoto.V2.list_splice"), vec![old.var(), int(1), int(3), bytes.var()]);
            goal(
                &[(&old, list.clone()), (&bytes, list.clone()), (&new, list.clone())],
                vec![imp(window, eq(new.var(), splice))],
                eq(seq_get(new.var(), int(0)), seq_get(old.var(), int(0))),
            )
        };
        let has_read = |end| prepare(&g(end), &defs).unwrap().hyps.iter().any(|h| h.origin == "splice read");
        assert!(has_read(3));
        assert!(!has_read(4));
    }

    #[test]
    fn literal_products_are_exact_and_bounded_before_wide_encoding() {
        let defs = DefinitionBodies::default();
        let x = BigInt::from(u64::MAX);
        let product = |x: &BigInt, y: &BigInt| infix(Op::Mul, Term::Int(x.clone()), Term::Int(y.clone()));
        for y in [&x, &-x.clone()] {
            let g = goal(&[], vec![], eq(product(&x, y), Term::Int(&x * y)));
            let prepared = prepare(&g, &defs).unwrap();
            let Term::Infix(Op::Eq, a, b) = prepared.claim else { panic!() };
            assert_eq!(a, b);
            assert_eq!(prepared.binders.len(), 1);
        }
        let large = BigInt::from(1) << 65;
        let g = goal(&[], vec![], eq(product(&large, &large), int(0)));
        assert_eq!(prepare(&g, &defs).unwrap(), g);
    }

    #[test]
    fn rewrites_are_shared_by_identical_occurrences() {
        let defs = DefinitionBodies::default();
        let (x, y) = (Bv::new("x"), Bv::new("y"));
        let bounds = vec![le(int(0), x.var()), le(x.var(), int(9)), le(int(1), y.var()), le(y.var(), int(5))];
        let g = goal(
            &[(&x, Carrier::Int), (&y, Carrier::Int)],
            bounds,
            eq(infix(Op::Mul, x.var(), y.var()), infix(Op::Mul, y.var(), x.var())),
        );
        let p = prepare(&g, &defs).unwrap();
        assert_eq!(p.binders.len(), 3);
        let Term::Infix(Op::Eq, a, b) = &p.claim else { panic!() };
        assert_eq!(a, b);
        // Four McCormick inequalities and the corner bounds [0, 45].
        assert_eq!(p.hyps.len(), 4 + 5);
        let last = &p.hyps.last().unwrap().term;
        assert_eq!(*last, ukehi::term::and(le(int(0), (**a).clone()), le((**a).clone(), int(45))));
    }
}
