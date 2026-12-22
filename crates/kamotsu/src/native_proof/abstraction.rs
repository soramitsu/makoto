//! Retain the full propositional skeleton even when some operations have no
//! arithmetic rule. Every valuation of the original sequent extends to one
//! here: atomic propositions take their real truth values, integer atoms their
//! real values, and other observed data values an injective integer encoding
//! within their carrier. No distinctness is asserted for different expressions.
use super::lifted::Products;
use super::{
    cases, conditionals, context, division, instantiate, lower, premises, quantifiers, Branches,
};
use std::collections::{BTreeMap, HashMap};
use ukehi::term::{eq, imp, infix, int, le, not, Bid, Bv, Carrier, Op, Term};
use ukehi::{DefinitionBodies, Goal, GoalBinder, Hyp};

type R<T> = Result<T, String>;
const LIMIT: &str = "native proof limit: propositional abstraction";
struct Pass<'a> {
    definitions: &'a DefinitionBodies,
    carriers: BTreeMap<Bid, &'a Carrier>,
    binders: Vec<GoalBinder>,
    numeric: HashMap<Term, Term>,
    logical: HashMap<Term, Term>,
    facts: Vec<Hyp>,
    app: Vec<Observation>,
    fuel: usize,
    /// The monomials of nonlinear products, for the lifted translation only.
    products: Option<Products>,
}

struct Observation {
    function: Term,
    inputs: Vec<Term>,
    prop: bool,
    result: Term,
}

impl Pass<'_> {
    fn tick(&mut self, d: usize) -> R<()> {
        if d > 96 {
            return Err(LIMIT.into());
        }
        self.fuel = self.fuel.checked_sub(1).ok_or(LIMIT)?;
        Ok(())
    }
    fn atom(&mut self, t: &Term, prop: bool) -> R<(Term, bool)> {
        let tab = if prop {
            &mut self.logical
        } else {
            &mut self.numeric
        };
        if let Some(v) = tab.get(t) {
            return Ok((v.clone(), false));
        }
        if self.binders.len() >= 128 {
            return Err(LIMIT.into());
        }
        let b = Bv::new("observed");
        let v = b.var();
        tab.insert(t.clone(), v.clone());
        self.binders.push(GoalBinder {
            bv: b,
            carrier: if prop { Carrier::Prop } else { Carrier::Int },
            source: "observed expression".into(),
        });
        Ok((v, true))
    }
    fn is_prop(&self, t: &Term) -> bool {
        match t {
            Term::Var(id) => self.carriers.get(id).is_some_and(|s| **s == Carrier::Prop),
            Term::True | Term::False | Term::Forall(..) | Term::Exists(..) | Term::Not(_) => true,
            Term::Infix(op, ..) => !matches!(op, Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Mod),
            Term::App(f, _) => self.is_prop(f),
            Term::SpecFn { module, name } => self
                .definitions
                .datatypes()
                .signature(module, name)
                .is_some_and(|(_, s)| *s == Carrier::Prop),
            Term::CIte(s, ..) | Term::CDite(s, ..) => s == &Carrier::Prop,
            Term::Ite(_, yes, _) | Term::Dite(_, _, yes, _) => self.is_prop(yes),
            _ => false,
        }
    }
    fn observed(&mut self, t: &Term, prop: bool, d: usize) -> R<Term> {
        let (v, fresh) = self.atom(t, prop)?;
        if !fresh {
            return Ok(v);
        }
        let Term::App(f, args) = t else {
            return Ok(v);
        };
        // Instantiating congruence for spec functions is optional. No observed
        // pair supplies an equation from a declaration body.
        if !matches!(f.as_ref(), Term::SpecFn { .. }) || self.app.len() >= 24 || args.len() > 6 {
            return Ok(v);
        }
        let inputs = args
            .iter()
            .map(|x| self.data(x, d + 1))
            .collect::<R<Vec<_>>>()?;
        for prior in &self.app {
            if self.facts.len() >= 32 {
                break;
            }
            if prior.function != **f || prior.prop != prop || prior.inputs.len() != inputs.len() {
                continue;
            }
            let tests: Vec<_> = prior
                .inputs
                .iter()
                .zip(&inputs)
                .filter(|(a, b)| a != b)
                .map(|(a, b)| eq(a.clone(), b.clone()))
                .collect();
            if tests.len() > 2 {
                continue;
            }
            self.facts.push(Hyp {
                term: imp(
                    ukehi::term::conj(tests),
                    infix(
                        if prop { Op::Iff } else { Op::Eq },
                        prior.result.clone(),
                        v.clone(),
                    ),
                ),
                origin: "function congruence".into(),
            });
        }
        self.app.push(Observation {
            function: (**f).clone(),
            inputs,
            prop,
            result: v.clone(),
        });
        Ok(v)
    }
    /// A factor of a product as a linear form over named atoms. A conditional or a quotient
    /// takes a name of its own, with an equation to the named expression.
    fn factor(&mut self, t: &Term, d: usize) -> R<Term> {
        let value = self.data(t, d)?;
        if self.products.as_mut().is_some_and(|p| p.linear(&value).is_some()) {
            return Ok(value);
        }
        self.named(t, value)
    }
    fn named(&mut self, t: &Term, value: Term) -> R<Term> {
        let (v, fresh) = self.atom(t, false)?;
        if fresh {
            self.facts.push(Hyp { term: eq(v.clone(), value), origin: "named factor".into() });
        }
        Ok(v)
    }
    /// Expand a product of linear forms over monomials with shared names. A product past the
    /// degree or size of a polynomial multiplies the names of its factors.
    fn product(&mut self, a: &Term, b: &Term, d: usize) -> R<Term> {
        let (x, y) = (self.factor(a, d)?, self.factor(b, d)?);
        let mut expanded = self.products.as_mut().and_then(|p| p.multiply(&x, &y));
        if expanded.is_none() {
            let (x, y) = (self.named(a, x)?, self.named(b, y)?);
            expanded = self.products.as_mut().and_then(|p| p.multiply(&x, &y));
        }
        let expanded = expanded.ok_or(LIMIT)?;
        for (_, bv) in &expanded.fresh {
            if self.binders.len() >= 128 {
                return Err(LIMIT.into());
            }
            self.binders.push(GoalBinder {
                bv: bv.clone(),
                carrier: Carrier::Int,
                source: "product of observed expressions".into(),
            });
        }
        Ok(expanded.term)
    }
    fn data(&mut self, t: &Term, d: usize) -> R<Term> {
        self.tick(d)?;
        Ok(match t {
            Term::Int(_) => t.clone(),
            Term::BTrue => int(1),
            Term::BFalse => int(0),
            // Naturals occur only as typed prelude arguments, outside integer arithmetic.
            Term::Nat(i) => Term::Int(i.clone()),
            Term::Neg(a) => Term::Neg(Box::new(self.data(a, d + 1)?)),
            Term::Infix(op @ (Op::Add | Op::Sub), a, b) => {
                infix(*op, self.data(a, d + 1)?, self.data(b, d + 1)?)
            }
            Term::Infix(op @ (Op::Div | Op::Mod), a, b) if matches!(b.as_ref(),Term::Int(n) if i128::try_from(n).is_ok_and(|n|n>0)) => {
                infix(*op, self.data(a, d + 1)?, self.data(b, d + 1)?)
            }
            Term::Infix(Op::Mul, a, b)
                if matches!(a.as_ref(), Term::Int(_)) || matches!(b.as_ref(), Term::Int(_)) =>
            {
                infix(Op::Mul, self.data(a, d + 1)?, self.data(b, d + 1)?)
            }
            Term::Infix(Op::Mul, a, b) if self.products.is_some() => self.product(a, b, d + 1)?,
            Term::Ite(c, a, b) | Term::CIte(_, c, a, b) => Term::Ite(
                Box::new(self.prop(c, d + 1)?),
                Box::new(self.data(a, d + 1)?),
                Box::new(self.data(b, d + 1)?),
            ),
            Term::App(f, xs)
                if matches!(
                    (f.as_ref(), xs.as_slice()),
                    (Term::Const("decide" | "Makoto.toBool"), [_])
                ) =>
            {
                Term::Ite(
                    Box::new(self.prop(&xs[0], d + 1)?),
                    Box::new(int(1)),
                    Box::new(int(0)),
                )
            }
            Term::App(f, xs)
                if matches!(
                    (f.as_ref(), xs.as_slice()),
                    (Term::Const("Makoto.Seq.len"), [_])
                ) =>
            {
                match &xs[0] {
                    Term::ListLit(_, items) => int(items.len()),
                    _ => {
                        let (v, fresh) = self.atom(t, false)?;
                        if fresh {
                            self.facts.push(Hyp {
                                term: le(int(0), v.clone()),
                                origin: "sequence length".into(),
                            });
                        }
                        v
                    }
                }
            }
            _ => self.observed(t, false, d)?,
        })
    }
    fn prop(&mut self, t: &Term, d: usize) -> R<Term> {
        self.tick(d)?;
        Ok(match t {
            Term::True | Term::False => t.clone(),
            Term::Not(p) => not(self.prop(p, d + 1)?),
            Term::Infix(op @ (Op::And | Op::Or | Op::Imp | Op::Iff), a, b) => {
                infix(*op, self.prop(a, d + 1)?, self.prop(b, d + 1)?)
            }
            Term::Infix(op @ (Op::Eq | Op::Ne), a, b) if self.is_prop(a) || self.is_prop(b) => {
                let equal = infix(Op::Iff, self.prop(a, d + 1)?, self.prop(b, d + 1)?);
                if *op == Op::Eq {
                    equal
                } else {
                    not(equal)
                }
            }
            Term::Infix(op @ (Op::Eq | Op::Ne | Op::Le | Op::Lt | Op::Ge | Op::Gt), a, b) => {
                infix(*op, self.data(a, d + 1)?, self.data(b, d + 1)?)
            }
            Term::Ite(c, a, b) | Term::CIte(_, c, a, b) => {
                let c = self.prop(c, d + 1)?;
                let a = self.prop(a, d + 1)?;
                let b = self.prop(b, d + 1)?;
                ukehi::term::and(imp(c.clone(), a), imp(not(c), b))
            }
            // Quantified propositions stay opaque. `lifted.rs` depends on this: a product of
            // bound variables has no single value, so it must never receive a monomial.
            _ => self.observed(t, true, d)?,
        })
    }
}

pub(super) fn matrices(
    source: &Goal,
    definitions: &DefinitionBodies,
) -> R<(Branches, Option<String>)> {
    lower::lower_with_notes(&prepare(source, definitions)?)
}

pub(super) fn prepare(source: &Goal, definitions: &DefinitionBodies) -> R<Goal> {
    prepare_with(source, definitions, None).map(|(goal, _)| goal)
}

/// The abstraction with each product of observed expressions expanded into monomials.
pub(super) fn prepare_products(source: &Goal, definitions: &DefinitionBodies) -> R<(Goal, Products)> {
    let (goal, products) = prepare_with(source, definitions, Some(Products::default()))?;
    Ok((goal, products.expect("requested above")))
}

fn prepare_with(
    source: &Goal,
    definitions: &DefinitionBodies,
    products: Option<Products>,
) -> R<(Goal, Option<Products>)> {
    let mut goal = source.clone();
    cases::simplify(&mut goal, &[])?;
    if goal.hyps.len() > 96 {
        premises::select(&mut goal, 96, 40)?;
    }
    goal = quantifiers::open(&goal)?;
    context::simplify(&mut goal)?;
    if goal.hyps.len() > 48 {
        premises::select(&mut goal, 48, 28)?;
    }
    super::instances::extend(&mut goal)?;
    super::specialize::extend(&mut goal)?;
    if goal.hyps.len() <= 128 {
        instantiate::extend(&mut goal)?;
    }
    let mut pass = Pass {
        definitions,
        carriers: goal.binders.iter().map(|b| (b.bv.id, &b.carrier)).collect(),
        binders: vec![],
        numeric: HashMap::new(),
        logical: HashMap::new(),
        facts: vec![],
        app: vec![],
        fuel: 32_768,
        products,
    };
    let claim = pass.prop(&goal.claim, 0)?;
    let mut hyps = Vec::new();
    for h in &goal.hyps {
        hyps.push(Hyp {
            term: pass.prop(&h.term, 0)?,
            origin: h.origin.clone(),
        });
    }
    hyps.extend(pass.facts);
    let mut out = Goal {
        binders: pass.binders,
        hyps,
        claim,
    };
    conditionals::normalize(&mut out)?;
    division::normalize(&mut out)?;
    #[cfg(test)]
    if let Some(products) = &mut pass.products {
        products.observed = pass.numeric;
    }
    Ok((out, pass.products))
}

#[cfg(test)]
mod tests {
    use super::*;
    use ukehi::term::{and, Bv};
    fn accepted(g: &Goal) -> bool {
        matrices(g, &DefinitionBodies::default()).is_ok_and(|(xs, _)| {
            xs.iter().all(|rows| {
                super::super::search::refute(rows)
                    .is_some_and(|w| super::super::kernel::check(rows, &w).unwrap())
            })
        })
    }
    #[test]
    fn a_disjunction_retains_its_opaque_branch() {
        let a = Bv::new("a");
        let p = Bv::new("p");
        let i = Bv::new("i");
        let q = Term::Forall(
            i.clone(),
            Carrier::Int,
            Box::new(eq(infix(Op::Add, i.var(), a.var()), i.var())),
        );
        let choice = infix(Op::Or, q.clone(), le(int(3), a.var()));
        let mut g = Goal {
            binders: vec![
                GoalBinder {
                    bv: a.clone(),
                    carrier: Carrier::Int,
                    source: String::new(),
                },
                GoalBinder {
                    bv: p,
                    carrier: Carrier::Bool,
                    source: String::new(),
                },
            ],
            hyps: vec![Hyp {
                origin: String::new(),
                term: choice,
            }],
            claim: le(int(2), a.var()),
        };
        assert!(!accepted(&g));
        g.hyps.push(Hyp {
            origin: String::new(),
            term: not(q),
        });
        assert!(accepted(&g));
        g.claim = and(le(int(2), a.var()), le(a.var(), int(3)));
        assert!(!accepted(&g));
    }
}
