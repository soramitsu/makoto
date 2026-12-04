//! Specialize the sequent on the constructors of an observed outer option or
//! enumeration, or on both truth values of an observed conditional. All cases
//! are regenerated during replay. Constructor payloads are fresh eigenvariables.
use std::collections::{BTreeMap, BTreeSet, HashSet};
use ukehi::term::{app1, eq, not, Bid, Bv, Carrier, Op, Pat, Term};
use ukehi::{DefinitionBodies, Goal, GoalBinder, Hyp};

const LIMIT: &str = "native proof limit: case specialization";
type R<T> = Result<T, String>;

struct Rewrite {
    outer: BTreeSet<Bid>,
    values: BTreeMap<Bid, Term>,
    yes: HashSet<Term>,
    no: HashSet<Term>,
    fuel: usize,
}

pub(super) fn children(t: &Term) -> Vec<&Term> {
    match t {
        Term::Not(x) | Term::BNot(x) | Term::Neg(x) | Term::Proj(x, _) => vec![x],
        Term::Infix(_, a, b) | Term::StructUpdate(a, _, b) => vec![a, b],
        Term::Ite(c, a, b) | Term::CIte(_, c, a, b) => vec![c, a, b],
        Term::App(f, xs) => std::iter::once(f.as_ref()).chain(xs).collect(),
        Term::StructLit(_, fs) => fs.iter().map(|(_, v)| v).collect(),
        Term::ListLit(_, xs) => xs.iter().collect(),
        _ => vec![],
    }
}
pub(super) fn closed_outer(
    t: &Term,
    outer: &BTreeSet<Bid>,
    exclude: Option<Bid>,
    size: &mut usize,
) -> bool {
    if *size == 0 {
        return false;
    }
    *size -= 1;
    match t {
        Term::Var(id) => outer.contains(id) && Some(*id) != exclude,
        Term::Match(..)
        | Term::Let(..)
        | Term::Forall(..)
        | Term::Exists(..)
        | Term::Dite(..)
        | Term::CDite(..)
        | Term::Hole => false,
        _ => children(t)
            .iter()
            .all(|x| closed_outer(x, outer, exclude, size)),
    }
}
impl Rewrite {
    fn bind(&mut self, b: Bid, v: &Term) {
        if self.outer.contains(&b) && closed_outer(v, &self.outer, Some(b), &mut 96) {
            self.values.entry(b).or_insert_with(|| v.clone());
        }
    }
    fn local(&self, id: Bid) -> R<()> {
        if self.outer.contains(&id) || self.values.contains_key(&id) {
            Err("colliding local variable in case specialization".into())
        } else {
            Ok(())
        }
    }
    fn learn(&mut self, t: &Term) {
        if let Term::Infix(Op::And, a, b) = t {
            self.learn(a);
            self.learn(b);
            return;
        }
        if let Term::Infix(Op::Eq, a, b) = t {
            match (a.as_ref(), b.as_ref()) {
                (Term::Var(i), rhs) => self.bind(*i, rhs),
                (lhs, Term::Var(i)) => self.bind(*i, lhs),
                _ => {}
            }
        }
        if closed_outer(t, &self.outer, None, &mut 96) {
            if let Term::Not(p) = t {
                self.no.insert((**p).clone());
            } else {
                self.yes.insert(t.clone());
            }
        }
    }
    fn rewrite(&mut self, t: &mut Term, depth: usize) -> R<()> {
        if depth > 128 {
            return Err(LIMIT.into());
        }
        self.fuel = self.fuel.checked_sub(1).ok_or(LIMIT)?;
        let d = depth + 1;
        match t {
            Term::Var(id) => {
                if let Some(v) = self.values.get(id) {
                    *t = v.clone();
                }
            }
            Term::Infix(_, a, b) | Term::StructUpdate(a, _, b) => {
                self.rewrite(a, d)?;
                self.rewrite(b, d)?;
            }
            Term::Proj(a, _) | Term::Not(a) | Term::BNot(a) | Term::Neg(a) => self.rewrite(a, d)?,
            Term::Ite(c, a, b) | Term::CIte(_, c, a, b) => {
                self.rewrite(c, d)?;
                self.rewrite(a, d)?;
                self.rewrite(b, d)?;
            }
            Term::Dite(w, c, a, b) | Term::CDite(_, w, c, a, b) => {
                self.local(w.id)?;
                self.rewrite(c, d)?;
                self.rewrite(a, d)?;
                self.rewrite(b, d)?;
            }
            Term::Forall(b, _, body) | Term::Exists(b, _, body) => {
                self.local(b.id)?;
                self.rewrite(body, d)?;
            }
            Term::Let(b, _, x, body) => {
                self.local(b.id)?;
                self.rewrite(x, d)?;
                self.rewrite(body, d)?;
            }
            Term::Match(s, arms) => {
                self.rewrite(s, d)?;
                let mut chosen = None;
                if matches!(s.as_ref(), Term::NoneLit(_) | Term::Ctor { .. })
                    || matches!(s.as_ref(),Term::App(f,xs) if f.as_ref()==&Term::Const("some")&&xs.len()==1)
                {
                    for (p, body) in arms.iter() {
                        let binding = match (&p, s.as_ref()) {
                            (Pat::Wild, _) | (Pat::None, Term::NoneLit(_)) => None,
                            (Pat::Some(bind), Term::App(f, xs))
                                if f.as_ref() == &Term::Const("some") && xs.len() == 1 =>
                            {
                                match bind {
                                    Some(b) if closed_outer(&xs[0], &self.outer, None, &mut 96) => {
                                        Some((b.id, xs[0].clone()))
                                    }
                                    Some(_) => break,
                                    None => None,
                                }
                            }
                            (
                                Pat::Ctor {
                                    module: m,
                                    ty: t,
                                    variant: k,
                                },
                                Term::Ctor {
                                    module,
                                    ty,
                                    variant,
                                },
                            ) if (m, t, k) == (module, ty, variant) => None,
                            _ => continue,
                        };
                        chosen = Some((binding, body.clone()));
                        break;
                    }
                }
                if let Some((binding, mut body)) = chosen {
                    if let Some((id, v)) = binding.as_ref() {
                        self.local(*id)?;
                        self.values.insert(*id, v.clone());
                    }
                    self.rewrite(&mut body, d)?;
                    if let Some((id, _)) = binding {
                        self.values.remove(&id);
                    }
                    *t = body;
                } else {
                    for (p, b) in arms {
                        if let Pat::Some(Some(x)) = p {
                            self.local(x.id)?;
                        }
                        self.rewrite(b, d)?;
                    }
                }
            }
            Term::StructLit(_, fs) => {
                for (_, x) in fs {
                    self.rewrite(x, d)?;
                }
            }
            Term::ListLit(_, xs) | Term::App(_, xs) => {
                for x in xs {
                    self.rewrite(x, d)?;
                }
            }
            _ => {}
        }
        if self.yes.contains(t) {
            *t = Term::True;
            return Ok(());
        }
        if self.no.contains(t) {
            *t = Term::False;
            return Ok(());
        }
        let value = match t {
            Term::Infix(Op::And, a, b) => match (a.as_ref(), b.as_ref()) {
                (Term::False, _) | (_, Term::False) => Some(Term::False),
                (Term::True, p) | (p, Term::True) => Some(p.clone()),
                _ => None,
            },
            Term::Infix(Op::Or, a, b) => match (a.as_ref(), b.as_ref()) {
                (Term::True, _) | (_, Term::True) => Some(Term::True),
                (Term::False, p) | (p, Term::False) => Some(p.clone()),
                _ => None,
            },
            Term::Infix(Op::Imp, a, b) => match (a.as_ref(), b.as_ref()) {
                (Term::False, _) | (_, Term::True) => Some(Term::True),
                (Term::True, p) => Some(p.clone()),
                (p, Term::False) => Some(not(p.clone())),
                _ => None,
            },
            Term::Infix(Op::Iff, a, b) => match (a.as_ref(), b.as_ref()) {
                (Term::True, p) | (p, Term::True) => Some(p.clone()),
                (Term::False, p) | (p, Term::False) => Some(not(p.clone())),
                _ if a == b => Some(Term::True),
                _ => None,
            },
            Term::App(f, xs) if f.as_ref() == &Term::Const("Option.isSome") => {
                match xs.as_slice() {
                    [Term::NoneLit(_)] => Some(Term::BFalse),
                    [Term::App(some, values)]
                        if some.as_ref() == &Term::Const("some") && values.len() == 1 =>
                    {
                        Some(Term::BTrue)
                    }
                    _ => None,
                }
            }
            Term::App(f, xs) if f.as_ref() == &Term::Const("decide") && xs.len() == 1 => {
                Some(app1("Makoto.toBool", xs[0].clone()))
            }
            Term::Ite(c, a, b) | Term::CIte(_, c, a, b) => match c.as_ref() {
                Term::True => Some((**a).clone()),
                Term::False => Some((**b).clone()),
                Term::Not(p) => Some(Term::Ite(p.clone(), b.clone(), a.clone())),
                Term::Infix(Op::Ne, x, y) => Some(Term::Ite(
                    Box::new(eq((**x).clone(), (**y).clone())),
                    b.clone(),
                    a.clone(),
                )),
                _ if a == b => Some((**a).clone()),
                _ => None,
            },
            Term::Infix(op @ (Op::Eq | Op::Ne), a, b) if a == b => Some(if *op == Op::Eq {
                Term::True
            } else {
                Term::False
            }),
            Term::Infix(op @ (Op::Eq | Op::Ne), a, b) => match (a.as_ref(), b.as_ref()) {
                (Term::Int(x), Term::Int(y)) => Some(if (x == y) == (*op == Op::Eq) {
                    Term::True
                } else {
                    Term::False
                }),
                (Term::BTrue, Term::BFalse) | (Term::BFalse, Term::BTrue) => {
                    Some(if *op == Op::Ne {
                        Term::True
                    } else {
                        Term::False
                    })
                }
                (Term::App(f, x), Term::App(h, y))
                    if f.as_ref() == &Term::Const("some")
                        && f == h
                        && x.len() == 1
                        && y.len() == 1 =>
                {
                    Some(ukehi::term::infix(*op, x[0].clone(), y[0].clone()))
                }
                (Term::NoneLit(_), Term::App(f, x)) | (Term::App(f, x), Term::NoneLit(_))
                    if f.as_ref() == &Term::Const("some") && x.len() == 1 =>
                {
                    Some(if *op == Op::Ne {
                        Term::True
                    } else {
                        Term::False
                    })
                }
                (
                    Term::Ctor {
                        module: m,
                        ty: t,
                        variant: k,
                    },
                    Term::Ctor {
                        module,
                        ty,
                        variant,
                    },
                ) if m == module && t == ty => Some(if (k == variant) == (*op == Op::Eq) {
                    Term::True
                } else {
                    Term::False
                }),
                (Term::App(h, xs), Term::BTrue | Term::BFalse)
                    if matches!(h.as_ref(), Term::Const("decide" | "Makoto.toBool"))
                        && xs.len() == 1 =>
                {
                    Some(if (*op == Op::Eq) == (b.as_ref() == &Term::BTrue) {
                        xs[0].clone()
                    } else {
                        not(xs[0].clone())
                    })
                }
                _ => None,
            },
            Term::Not(p) => match p.as_ref() {
                Term::Not(x) => Some((**x).clone()),
                Term::True => Some(Term::False),
                Term::False => Some(Term::True),
                _ => None,
            },
            Term::Proj(r, f) => match r.as_ref() {
                Term::StructLit(_, fs) => fs.iter().find(|(k, _)| k == f).map(|(_, v)| v.clone()),
                Term::StructUpdate(s, k, v) => Some(if k == f {
                    (**v).clone()
                } else {
                    Term::Proj(s.clone(), f.clone())
                }),
                _ => None,
            },
            _ => None,
        };
        if let Some(v) = value {
            *t = v;
        }
        Ok(())
    }
}

pub(super) fn simplify(g: &mut Goal, first: &[Term]) -> R<()> {
    let mut pass = Rewrite {
        outer: g.binders.iter().map(|b| b.bv.id).collect(),
        values: BTreeMap::new(),
        yes: HashSet::new(),
        no: HashSet::new(),
        fuel: 100_000,
    };
    if pass.outer.len() != g.binders.len() {
        return Err("duplicate outer case binder".into());
    }
    for h in first {
        pass.learn(h);
    }
    for h in &mut g.hyps {
        pass.rewrite(&mut h.term, 0)?;
        pass.learn(&h.term);
    }
    pass.rewrite(&mut g.claim, 0)?;
    for t in first {
        g.hyps.push(Hyp {
            term: t.clone(),
            origin: "case hypothesis".into(),
        });
    }
    Ok(())
}

// An option constructor equality often follows the match whose contract
// established it. Substitute only unconditional equalities from the original
// hypotheses. Rewriting a hypothesis by its own equality merely weakens it.
pub(super) fn propagate_constructors(g: &mut Goal) -> R<()> {
    for _ in 0..3 {
        let mut pass = Rewrite {
            outer: g.binders.iter().map(|b| b.bv.id).collect(),
            values: BTreeMap::new(),
            yes: HashSet::new(),
            no: HashSet::new(),
            fuel: 100_000,
        };
        let mut todo: Vec<_> = g.hyps.iter().map(|h| &h.term).collect();
        while let Some(t) = todo.pop() {
            match t {
                Term::Infix(Op::And, a, b) => todo.extend([a.as_ref(), b.as_ref()]),
                Term::Infix(Op::Eq, a, b) => {
                    for (x, rhs) in [(a, b), (b, a)] {
                        let Term::Var(id) = x.as_ref() else { continue };
                        if matches!(
                            rhs.as_ref(),
                            Term::Int(_)
                                | Term::BTrue
                                | Term::BFalse
                                | Term::Ctor { .. }
                                | Term::NoneLit(_)
                                | Term::StructLit(..)
                        ) || matches!(rhs.as_ref(),Term::App(head,xs) if head.as_ref() == &Term::Const("some") && xs.len()==1)
                        {
                            pass.bind(*id, rhs);
                        }
                    }
                }
                _ => {}
            }
        }
        if pass.values.is_empty() {
            break;
        }
        pass.rewrite(&mut g.claim, 0)?;
        for h in &mut g.hyps {
            pass.rewrite(&mut h.term, 0)?;
        }
        simplify(g, &[])?;
    }
    Ok(())
}

fn option_cases(b: &GoalBinder) -> Option<Vec<(Option<GoalBinder>, Term)>> {
    let Carrier::Option(c) = &b.carrier else {
        return None;
    };
    let v = Bv::new("case_value");
    let some = eq(b.bv.var(), app1("some", v.var()));
    let none = eq(b.bv.var(), Term::NoneLit((**c).clone()));
    Some(vec![
        (
            Some(GoalBinder {
                bv: v,
                carrier: (**c).clone(),
                source: "option case payload".into(),
            }),
            some,
        ),
        (None, none),
    ])
}

fn split(
    g: &Goal,
    defs: &DefinitionBodies,
    include_context: bool,
) -> Option<Vec<(Option<GoalBinder>, Term)>> {
    let mut todo = vec![&g.claim];
    let outer = g.binders.iter().map(|b| b.bv.id).collect();
    let mut cond = None;
    let mut observed_enum = None;
    let enum_variable = |id: Bid| {
        let binder = g.binders.iter().find(|b| b.bv.id == id)?;
        let Carrier::Named { module, name } = &binder.carrier else {
            return None;
        };
        let variants = defs.datatypes().variants(&binder.carrier)?;
        if variants.is_empty() || variants.len() > 6 {
            return None;
        }
        Some(
            variants
                .iter()
                .map(|v| {
                    (
                        None,
                        eq(
                            binder.bv.var(),
                            Term::Ctor {
                                module: module.clone(),
                                ty: name.clone(),
                                variant: v.clone(),
                            },
                        ),
                    )
                })
                .collect::<Vec<_>>(),
        )
    };
    let mut nodes = 0;
    while let Some(t) = todo.pop() {
        nodes += 1;
        if nodes > 4096 {
            break;
        }
        match t {
            Term::Var(id) => {
                if observed_enum.is_none() {
                    observed_enum = enum_variable(*id);
                }
                if include_context {
                    if let Some(parts) = g
                        .binders
                        .iter()
                        .find(|b| b.bv.id == *id)
                        .and_then(option_cases)
                    {
                        return Some(parts);
                    }
                }
            }
            Term::Match(s, arms) => {
                if let Term::Var(id) = s.as_ref() {
                    match &g.binders.iter().find(|b| b.bv.id == *id)?.carrier {
                        Carrier::Option(_) => {
                            return option_cases(g.binders.iter().find(|b| b.bv.id == *id)?)
                        }
                        c @ Carrier::Named { module, name } => {
                            if let Some(vs) = defs
                                .datatypes()
                                .variants(c)
                                .filter(|v| !v.is_empty() && v.len() <= 8)
                            {
                                return Some(
                                    vs.iter()
                                        .map(|v| {
                                            (
                                                None,
                                                eq(
                                                    s.as_ref().clone(),
                                                    Term::Ctor {
                                                        module: module.clone(),
                                                        ty: name.clone(),
                                                        variant: v.clone(),
                                                    },
                                                ),
                                            )
                                        })
                                        .collect(),
                                );
                            }
                        }
                        _ => {}
                    }
                }
                todo.extend(arms.iter().map(|(_, v)| v));
                todo.push(s);
            }
            Term::Ite(c, ..) | Term::CIte(_, c, ..)
                if cond.is_none()
                    && closed_outer(c, &outer, None, &mut 48)
                    && !matches!(c.as_ref(), Term::True | Term::False) =>
            {
                cond = Some(c.as_ref());
                todo.extend(children(t));
            }
            _ => todo.extend(children(t)),
        }
    }
    if observed_enum.is_some() {
        return observed_enum;
    }
    // A scalar obligation may depend on a layout only through an earlier
    // call contract. Split on that original finite parameter as well.
    for b in &g.binders {
        if let Some(vs) = enum_variable(b.bv.id) {
            let fixed=g.hyps.iter().any(|h|matches!(&h.term,Term::Infix(Op::Eq,a,bv) if (a.as_ref()==&b.bv.var() && matches!(bv.as_ref(),Term::Ctor{..})) || (bv.as_ref()==&b.bv.var() && matches!(a.as_ref(),Term::Ctor{..}))));
            if !fixed {
                return Some(vs);
            }
        }
    }
    // The original positive premise supplies the exhaustive alternative.
    // Only branch on literal alternatives for one outer variable.
    fn literal_case(p: &Term) -> Option<Bid> {
        let Term::Infix(Op::Eq, a, b) = p else {
            return None;
        };
        match (a.as_ref(), b.as_ref()) {
            (Term::Var(id), Term::Int(_) | Term::Ctor { .. } | Term::BTrue | Term::BFalse) => {
                Some(*id)
            }
            _ => None,
        }
    }
    for h in &g.hyps {
        if let Term::Infix(Op::Or, a, b) = &h.term {
            let mut alternatives = vec![];
            let mut rest = vec![a.as_ref(), b.as_ref()];
            while let Some(x) = rest.pop() {
                if let Term::Infix(Op::Or, left, right) = x {
                    rest.extend([left.as_ref(), right.as_ref()]);
                } else {
                    alternatives.push(x);
                }
                if alternatives.len() + rest.len() > 6 {
                    break;
                }
            }
            if let Some(id) = alternatives.first().and_then(|p| literal_case(p)) {
                if rest.is_empty()
                    && outer.contains(&id)
                    && alternatives.iter().all(|p| literal_case(p) == Some(id))
                {
                    return Some(
                        alternatives
                            .into_iter()
                            .map(|p| (None, p.clone()))
                            .collect(),
                    );
                }
            }
        }
    }
    cond.map(|p| vec![(None, p.clone()), (None, not(p.clone()))])
}

// Specialize the original control-flow graph before substituting SSA values.
// In particular a returned stride can depend on a layout, even when the
// conclusion contains only the loop index and the output length.
pub(super) fn control(source: &Goal, defs: &DefinitionBodies) -> R<Vec<Goal>> {
    let mut g = source.clone();
    super::frames::simplify_guards(&mut g);
    let carrier = g.binders.iter().find(|b| {
        defs.datatypes()
            .variants(&b.carrier)
            .is_some_and(|v| v.len() > 1 && v.len() <= 8)
    });
    let mut inputs = Vec::new();
    if let Some(b) = carrier {
        let Carrier::Named { module, name } = &b.carrier else {
            return Err(LIMIT.into());
        };
        for variant in defs.datatypes().variants(&b.carrier).ok_or(LIMIT)? {
            let mut part = g.clone();
            simplify(
                &mut part,
                &[eq(
                    b.bv.var(),
                    Term::Ctor {
                        module: module.clone(),
                        ty: name.clone(),
                        variant: variant.clone(),
                    },
                )],
            )?;
            inputs.push(part);
        }
    } else {
        inputs.push(g);
    }
    let mut result = Vec::new();
    for mut p in inputs {
        for _ in 0..2 {
            defs.compute(&mut p);
            super::frames::simplify_guards(&mut p);
            super::context::simplify(&mut p)?;
            propagate_constructors(&mut p)?;
            super::context::apply_implications(&mut p);
        }
        let gs = super::sequent::components(&p, defs)?;
        result.extend(gs);
        if result.len() > 128 {
            return Err(LIMIT.into());
        }
    }
    Ok(result)
}
pub(super) fn goals(source: &Goal, defs: &DefinitionBodies) -> R<Vec<Goal>> {
    derive(source, defs, false)
}
pub(super) fn components(source: &Goal, defs: &DefinitionBodies) -> R<Vec<Goal>> {
    let mut all = Vec::new();
    for g in derive(source, defs, true)? {
        all.extend(super::sequent::components(&g, defs)?);
        if all.len() > 96 {
            return Err(LIMIT.into());
        }
    }
    Ok(all)
}
fn derive(source: &Goal, defs: &DefinitionBodies, include_context: bool) -> R<Vec<Goal>> {
    let mut g = source.clone();
    if let Some(body) = defs.unfold_head(&g.claim)? {
        g.claim = body;
    }
    simplify(&mut g, &[])?;
    if include_context {
        propagate_constructors(&mut g)?;
    }
    let mut pending = vec![(g, 0)];
    let mut leaves = Vec::new();
    while let Some((g, d)) = pending.pop() {
        if d < if include_context { 1 } else { 3 } {
            if let Some(cases) = split(&g, defs, include_context) {
                if leaves.len() + pending.len() + cases.len() > 16 {
                    return Err(LIMIT.into());
                }
                for (binder, premise) in cases.into_iter().rev() {
                    let mut sub = g.clone();
                    if let Some(b) = binder {
                        sub.binders.push(b);
                    }
                    simplify(&mut sub, &[premise])?;
                    defs.compute(&mut sub);
                    simplify(&mut sub, &[])?;
                    if include_context {
                        propagate_constructors(&mut sub)?;
                    }
                    pending.push((sub, d + 1));
                }
                continue;
            }
        }
        leaves.push(g);
    }
    Ok(leaves)
}

#[cfg(test)]
mod tests {
    #[test]
    fn symbolic_payload_does_not_block_the_option_tag() {
        use ukehi::term::{app1, eq, Bv, Carrier, Term};
        let x = Bv::new("x");
        for (v, tag, expected) in [
            (app1("some", x.var()), Term::BTrue, Term::True),
            (app1("some", x.var()), Term::BFalse, Term::False),
            (Term::NoneLit(Carrier::Int), Term::BFalse, Term::True),
        ] {
            let mut g = ukehi::Goal {
                binders: vec![ukehi::GoalBinder {
                    bv: x.clone(),
                    carrier: Carrier::Int,
                    source: "payload".into(),
                }],
                hyps: vec![],
                claim: eq(app1("Option.isSome", v), tag),
            };
            super::simplify(&mut g, &[]).unwrap();
            assert_eq!(g.claim, expected);
        }
    }

    use super::*;
    use ukehi::term::int;
    fn g(b: &Bv, claim: Term) -> Goal {
        Goal {
            binders: vec![GoalBinder {
                bv: b.clone(),
                carrier: Carrier::Option(Box::new(Carrier::Int)),
                source: String::new(),
            }],
            hyps: vec![],
            claim,
        }
    }
    #[test]
    fn a_false_some_branch_survives_even_when_none_is_true() {
        let b = Bv::new("o");
        let x = Bv::new("v");
        let term = Term::Match(
            Box::new(b.var()),
            vec![
                (Pat::Some(Some(x.clone())), eq(x.var(), int(0))),
                (Pat::None, Term::True),
            ],
        );
        let leaves = goals(&g(&b, term), &DefinitionBodies::default()).unwrap();
        assert_eq!(leaves.len(), 2);
        assert_eq!(leaves[1].claim, Term::True);
        assert_eq!(leaves[0].claim, eq(leaves[0].binders[1].bv.var(), int(0)));
        assert!(!super::super::congruence::establish(&leaves[0]));
    }
    #[test]
    fn conditional_and_local_aliases_are_scoped() {
        let b = Bv::new("x");
        let other = Bv::new("x");
        let mut g = g(
            &b,
            Term::Forall(
                other.clone(),
                Carrier::Int,
                Box::new(eq(other.var(), int(2))),
            ),
        );
        g.hyps.push(Hyp {
            term: eq(b.var(), Term::NoneLit(Carrier::Int)),
            origin: String::new(),
        });
        let old = g.claim.clone();
        simplify(&mut g, &[]).unwrap();
        assert_eq!(g.claim, old);
        let cond = eq(other.var(), int(9));
        let mut h = g.clone();
        h.binders.push(GoalBinder {
            bv: other,
            carrier: Carrier::Int,
            source: String::new(),
        });
        h.claim = Term::Ite(Box::new(cond), Box::new(Term::True), Box::new(Term::False));
        let parts = goals(&h, &DefinitionBodies::default()).unwrap();
        assert_eq!(parts.len(), 2);
        assert!(parts.iter().any(|p| p.claim == Term::False));
    }
}
