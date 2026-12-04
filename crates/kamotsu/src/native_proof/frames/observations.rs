//! Rewrite observed cells and finite pure calls along equality paths. Every
//! nontrivial edge contributes its original antecedents as independent goals.
use super::{
    app, bounded, case, context, footprints, guards, lengths, predicate_body, quantifiers, walk, R,
};
use crate::native_proof::{cases, closed, instantiate::instance, Branches};
use std::collections::{BTreeSet, HashSet, VecDeque};
use ukehi::term::{and, conj, eq, infix, int, le, lt, seq_get, seq_len, Bid, Op, Term};
use ukehi::{DefinitionBodies, Goal, Hyp};

const NO: &str = "no applicable guarded cell observations";
pub(super) fn norm(t: Term) -> R<Term> {
    let mut g = Goal {
        binders: vec![],
        hyps: vec![],
        claim: t,
    };
    lengths(&mut g.claim, &mut 8192, 0)?;
    closed::simplify(&mut g)?;
    Ok(g.claim)
}
struct Edge {
    a: Term,
    b: Term,
    pre: Vec<Term>,
}
pub(super) struct Graph {
    edges: Vec<Edge>,
    known: HashSet<(Term, Term)>,
    fuel: usize,
}
fn observed(t: &Term) -> bool {
    matches!(t,Term::App(f,_) if matches!(f.as_ref(),Term::SpecFn{..}|Term::Const("Makoto.Seq.get")))
}
impl Graph {
    pub(super) fn add(&mut self, a: Term, b: Term, pre: Vec<Term>) -> R<()> {
        if self.edges.len() >= 384 || a == b {
            return Ok(());
        }
        let (a, b) = (norm(a)?, norm(b)?);
        if a == b {
            return Ok(());
        }
        let mut guards = Vec::new();
        for p in pre {
            let p = norm(p)?;
            if p == Term::False {
                return Ok(());
            }
            if p != Term::True {
                guards.push(p);
            }
        }
        // Preserve alternatives with distinct guards. Only unconditional
        // duplicates can be discarded by their endpoints alone.
        if self.known.contains(&(a.clone(), b.clone())) {
            return Ok(());
        }
        if guards.is_empty() {
            self.known.insert((a.clone(), b.clone()));
        }
        self.edges.push(Edge { a, b, pre: guards });
        Ok(())
    }
    fn collect(&mut self, t: &Term, idx: &[Term], outer: &BTreeSet<Bid>) -> R<()> {
        if self.fuel == 0 || self.edges.len() >= 384 {
            return Ok(());
        }
        self.fuel -= 1;
        match t {
            Term::Infix(Op::And, a, b) => {
                self.collect(a, idx, outer)?;
                self.collect(b, idx, outer)
            }
            Term::Forall(j, ukehi::term::Carrier::Int, body) if !outer.contains(&j.id) => {
                let mut inner = body.as_ref();
                let mut pres = Vec::new();
                while let Term::Infix(Op::Imp, a, b) = inner {
                    if pres.len() == 5 {
                        return Ok(());
                    }
                    pres.push(a.as_ref());
                    inner = b;
                }
                let Term::Infix(Op::Eq, a, b) = inner else {
                    return Ok(());
                };
                if !observed(a) && !observed(b) {
                    return Ok(());
                }
                for i in idx {
                    let mut sub = |t: &Term| instance(t, &[(j.id, i)], outer, 0, &mut self.fuel);
                    let (Some(x), Some(y)) = (sub(a)?, sub(b)?) else {
                        continue;
                    };
                    let mut pre = Vec::new();
                    let mut complete = true;
                    for p in &pres {
                        if let Some(v) = sub(p)? {
                            pre.push(v);
                        } else {
                            complete = false;
                            break;
                        }
                    }
                    if complete {
                        self.add(x, y, pre)?;
                    }
                }
                Ok(())
            }
            _ => {
                let mut t = t;
                let mut pre = Vec::new();
                while let Term::Infix(Op::Imp, a, b) = t {
                    if pre.len() == 5 {
                        return Ok(());
                    }
                    pre.push((**a).clone());
                    t = b;
                }
                if let Term::Infix(Op::Eq, a, b) = t {
                    if (observed(a) || observed(b))
                        && [a, b]
                            .iter()
                            .all(|x| cases::closed_outer(x, outer, None, &mut 192))
                    {
                        self.add((**a).clone(), (**b).clone(), pre)?;
                    }
                }
                Ok(())
            }
        }
    }
    fn stores(&mut self, t: &Term) -> R<()> {
        let Some([source, i]) = app(t, "Makoto.Seq.get") else {
            return Ok(());
        };
        let mut list = source;
        for _ in 0..12 {
            let Some([base, k, v]) = app(list, "Makoto.Seq.update") else {
                break;
            };
            // A speculative hit turns a value shared by unrelated stores into
            // a spurious shortcut. It is useful when the slots coincide.
            if norm(i.clone())? == norm(k.clone())? {
                self.add(
                    seq_get(list.clone(), i.clone()),
                    v.clone(),
                    vec![
                        eq(i.clone(), k.clone()),
                        and(le(int(0), k.clone()), lt(k.clone(), seq_len(base.clone()))),
                    ],
                )?;
            }
            self.add(
                seq_get(list.clone(), i.clone()),
                seq_get(base.clone(), i.clone()),
                vec![infix(Op::Ne, i.clone(), k.clone())],
            )?;
            list = base;
        }
        Ok(())
    }
    fn route<'a>(&'a self, from: &'a Term, to: Option<&Term>) -> Option<(&'a Term, Vec<Term>)> {
        let mut todo = VecDeque::from([(from, Vec::<usize>::new())]);
        let mut seen = HashSet::from([from]);
        while let Some((t, path)) = todo.pop_front() {
            if to.map_or_else(
                || {
                    !path.is_empty()
                        && matches!(
                            t,
                            Term::Int(_)
                                | Term::Var(_)
                                | Term::Ctor { .. }
                                | Term::Ite(..)
                                | Term::CIte(..)
                        )
                },
                |b| t == b,
            ) {
                return Some((
                    t,
                    path.into_iter()
                        .flat_map(|e| self.edges[e].pre.iter().cloned())
                        .collect(),
                ));
            }
            if path.len() >= 10 {
                continue;
            }
            for (k, e) in self.edges.iter().enumerate() {
                let y = if t == &e.a {
                    &e.b
                } else if t == &e.b {
                    &e.a
                } else {
                    continue;
                };
                if seen.insert(y) {
                    let mut p = path.clone();
                    p.push(k);
                    todo.push_back((y, p));
                }
            }
        }
        None
    }
    fn rewrite(&self, t: &mut Term, checks: &mut Vec<Term>, fuel: &mut usize) -> R<()> {
        *fuel = fuel.checked_sub(1).ok_or(NO)?;
        if let Term::Infix(Op::Eq, a, b) = t {
            if let Some((_, pre)) = self.route(a, Some(b)) {
                checks.extend(pre);
                *t = Term::True;
                return Ok(());
            }
        }
        if observed(t) {
            if let Some((to, pre)) = self.route(t, None) {
                checks.extend(pre);
                *t = to.clone();
                return Ok(());
            }
        }
        match t {
            Term::Infix(_, a, b) => {
                self.rewrite(a, checks, fuel)?;
                self.rewrite(b, checks, fuel)?;
            }
            Term::Ite(c, a, b) | Term::CIte(_, c, a, b) => {
                self.rewrite(c, checks, fuel)?;
                self.rewrite(a, checks, fuel)?;
                self.rewrite(b, checks, fuel)?;
            }
            Term::Not(x) | Term::BNot(x) | Term::Neg(x) => self.rewrite(x, checks, fuel)?,
            _ => {}
        }
        Ok(())
    }
}
pub(super) fn expand(t: &mut Term, defs: &DefinitionBodies, budget: &mut usize) -> R<()> {
    *budget = budget.checked_sub(1).ok_or(NO)?;
    if matches!(t,Term::App(f,_) if matches!(f.as_ref(),Term::SpecFn{..})) {
        if let Some(body) = defs.unfold_head(t)? {
            *t = body;
            return expand(t, defs, budget);
        }
    }
    match t {
        Term::Infix(_, a, b) => {
            expand(a, defs, budget)?;
            expand(b, defs, budget)?;
        }
        Term::Ite(c, a, b) | Term::CIte(_, c, a, b) => {
            expand(c, defs, budget)?;
            expand(a, defs, budget)?;
            expand(b, defs, budget)?;
        }
        _ => {}
    }
    Ok(())
}
fn common_addends<'a>(a: &'a Term, b: &'a Term) -> Option<(&'a Term, &'a Term)> {
    let (Term::Infix(Op::Add, x, y), Term::Infix(Op::Add, u, v)) = (a, b) else {
        return None;
    };
    for (base, left) in [(x, y), (y, x)] {
        for (other, right) in [(u, v), (v, u)] {
            if base == other {
                return Some((left, right));
            }
        }
    }
    None
}

// Cover both outcomes of a read after a point write. In the hit case the
// prelude needs the slot in bounds. Cancelling a common additive offset
// preserves both equality and disequality for these integer indices.
fn store_cases(
    g: &Goal,
    defs: &DefinitionBodies,
    remaining: usize,
    copy: bool,
) -> Option<R<Branches>> {
    if remaining == 0 {
        return None;
    }
    let Term::Infix(Op::Eq, a, b) = &g.claim else {
        return None;
    };
    for (lhs, rhs) in [(a, b), (b, a)] {
        let Some([list, i]) = app(lhs, "Makoto.Seq.get") else {
            continue;
        };
        let Some([s, k, v]) = app(list, "Makoto.Seq.update") else {
            continue;
        };
        if i == k || app(rhs, "Makoto.Seq.get").is_some() != copy {
            continue;
        }
        let (p, q) = if let Some((p, q)) = common_addends(i, k) {
            (p.clone(), q.clone())
        } else if copy {
            let [_, p] = app(rhs, "Makoto.Seq.get")? else {
                continue;
            };
            let [_, q] = app(v, "Makoto.Seq.get")? else {
                continue;
            };
            let diff = |x: &Term, y: &Term| super::affine(&infix(Op::Sub, x.clone(), y.clone()));
            let (Some(actual), Some(expected)) = (diff(i, k), diff(p, q)) else {
                continue;
            };
            if actual != expected {
                continue;
            }
            (p.clone(), q.clone())
        } else {
            continue;
        };
        let mut hit = g.clone();
        let mut miss = g.clone();
        for (op, h) in [(Op::Eq, &mut hit), (Op::Ne, &mut miss)] {
            h.hyps.push(Hyp {
                term: infix(op, i.clone(), k.clone()),
                origin: "point-write index case".into(),
            });
            h.hyps.push(Hyp {
                term: infix(op, p.clone(), q.clone()),
                origin: "cancelled integer index offset".into(),
            });
        }
        hit.claim = eq(v.clone(), (**rhs).clone());
        miss.claim = eq(seq_get(s.clone(), i.clone()), (**rhs).clone());
        return Some((|| {
            let mut bounds = hit.clone();
            bounds.claim = and(le(int(0), k.clone()), lt(k.clone(), seq_len(s.clone())));
            let mut out = if copy {
                super::accepted::scalar_rows(&bounds, defs)?
            } else {
                case(&bounds, defs)?.0
            };
            cases::simplify(&mut hit, &[])?;
            context::simplify(&mut hit)?;
            if crate::native_proof::congruence::establish(&hit) {
                out.push(vec![vec![-1]]);
            } else if copy {
                let (checks, _) = super::read_chain::conditions(&hit, defs)?;
                out.extend(super::accepted::scalar_rows(&checks, defs)?);
            } else {
                out.extend(case(&hit, defs)?.0);
            }
            out.extend(leaf_at(miss, defs, remaining - 1, copy)?);
            Ok(out)
        })());
    }
    None
}
pub(super) fn leaf(g: Goal, defs: &DefinitionBodies) -> R<Branches> {
    leaf_at(g, defs, 2, false)
}
fn observation_graph(g: &Goal, defs: &DefinitionBodies, bridge: bool) -> R<Graph> {
    let outer = g.binders.iter().map(|b| b.bv.id).collect();
    let mut list = Vec::new();
    let mut indexes = Vec::new();
    walk(
        &g.claim,
        |t| {
            if let Some([_, i]) = app(t, "Makoto.Seq.get") {
                if !cases::closed_outer(t, &outer, None, &mut 400) {
                    return;
                }
                if list.len() < 32 {
                    list.push(t.clone())
                }
                for t in std::iter::once(i).chain(match i {
                    Term::Infix(Op::Add, a, b) => vec![a.as_ref(), b.as_ref()],
                    _ => vec![],
                }) {
                    if indexes.len() < 16 && !indexes.contains(t) {
                        indexes.push(t.clone());
                    }
                }
            }
        },
        512,
    );
    let mut graph = Graph {
        edges: Vec::new(),
        known: HashSet::new(),
        fuel: 65536,
    };
    for h in &g.hyps {
        graph.collect(&h.term, &indexes, &outer)?;
        if let Some(body) = predicate_body(&h.term, defs) {
            graph.collect(&body, &indexes, &outer)?;
        }
    }
    let ranges = g
        .hyps
        .iter()
        .filter_map(|h| ukehi::element_range(&h.term))
        .map(|(s, l, h)| (s.clone(), l, h))
        .collect::<Vec<_>>();
    let mut fp = Vec::new();
    footprints::add(&g.claim, defs, &ranges, &mut fp, &mut 24);
    for h in fp {
        graph.collect(&h.term, &indexes, &outer)?;
    }
    for e in &graph.edges {
        for x in [&e.a, &e.b] {
            if app(x, "Makoto.Seq.get").is_some() && list.len() < 256 && !list.contains(x) {
                list.push(x.clone());
            }
        }
    }
    if bridge {
        super::cells::bridge(g, &list, &mut graph)?;
    }
    for t in list {
        graph.stores(&t)?;
    }
    Ok(graph)
}

// Instantiate the copy invariant at the arbitrary relative index and the
// unchanged-region invariant at its absolute address. Every edge used by
// transitivity contributes all of its bounds, including the loop exit.
pub(super) fn pointwise(goal: &Goal, defs: &DefinitionBodies) -> R<Branches> {
    pointwise_at(goal, defs, false)
}
fn pointwise_at(goal: &Goal, defs: &DefinitionBodies, bridge: bool) -> R<Branches> {
    let mut g = quantifiers::open_frames(goal)?;
    g.claim = norm(g.claim)?;
    let Term::Infix(Op::Eq, a, b) = &g.claim else {
        return Err(NO.into());
    };
    if ![a, b]
        .into_iter()
        .any(|v| app(v, "Makoto.Seq.get").is_some())
    {
        return Err(NO.into());
    }
    let graph = observation_graph(&g, defs, bridge)?;
    let (_, guards) = graph.route(a, Some(b)).ok_or(NO)?;
    // A range and a frame condition can refer to different data. Prove
    // each conjunct separately while keeping the entire enclosing context.
    let mut todo = guards;
    let mut seen = HashSet::new();
    let mut rows = Vec::new();
    while let Some(p) = todo.pop() {
        if !seen.insert(p.clone()) {
            continue;
        }
        if let Term::Infix(Op::And, a, b) = p {
            todo.push(*a);
            todo.push(*b);
        } else {
            g.claim = p;
            if crate::native_proof::congruence::ordered(&g) {
                rows.push(vec![vec![-1]]);
            } else {
                rows.extend(super::accepted::scalar_rows(&g, defs)?);
            }
        }
        if rows.len() > 256 {
            return Err(NO.into());
        }
    }
    if rows.is_empty() {
        rows.push(vec![vec![-1]]);
    }
    Ok(rows)
}
pub(super) fn shift(g: Goal, defs: &DefinitionBodies) -> R<Branches> {
    pointwise_at(&g, defs, true).or_else(|_| leaf(g, defs))
}
fn leaf_at(mut g: Goal, defs: &DefinitionBodies, remaining: usize, copy: bool) -> R<Branches> {
    g = quantifiers::open_frames(&g)?;
    g.claim = norm(g.claim)?;
    if let Some(result) = store_cases(&g, defs, remaining, copy) {
        return result;
    }
    let graph = observation_graph(&g, defs, false)?;
    let mut checks = Vec::new();
    graph.rewrite(&mut g.claim, &mut checks, &mut 512)?;
    let mut distinct = HashSet::new();
    checks.retain(|c| distinct.insert(c.clone()));
    if checks.len() > 96 {
        return Err(NO.into());
    }
    let mut out = Vec::new();
    if !checks.is_empty() {
        let mut guards = g.clone();
        guards.claim = conj(checks);
        if copy {
            out.extend(super::accepted::scalar_rows(&guards, defs)?);
        } else {
            out.extend(case(&guards, defs)?.0);
        }
    }
    cases::simplify(&mut g, &[])?;
    closed::simplify(&mut g)?;
    if crate::native_proof::congruence::establish(&g) {
        out.push(vec![vec![-1]]);
    } else {
        out.extend(case(&g, defs)?.0);
    }
    Ok(out)
}
fn part(mut g: Goal, defs: &DefinitionBodies) -> R<Branches> {
    guards::simplify(&mut g);
    context::simplify(&mut g)?;
    expand(&mut g.claim, defs, &mut 512)?;
    let mut todo = vec![g.claim.clone()];
    let mut out = Vec::new();
    let mut parts = 0;
    while let Some(t) = todo.pop() {
        parts += 1;
        if parts > 48 {
            return Err(NO.into());
        }
        if let Term::Infix(Op::And, a, b) = t {
            todo.push(*b);
            todo.push(*a);
        } else {
            g.claim = t;
            out.extend(leaf(g.clone(), defs)?);
        }
        if out.len() > 1024 {
            return Err(NO.into());
        }
    }
    Ok(out)
}
/// In a backwards move, the newly written cell and the previously copied
/// suffix have distinct proofs. Every integer index belongs to one case.
pub(in crate::native_proof) fn copy(
    g: &Goal,
    defs: &DefinitionBodies,
) -> R<(Branches, Option<String>)> {
    if !matches!(g.claim, Term::Forall(_, ukehi::term::Carrier::Int, _))
        || g.hyps.len() > 256
        || g.binders.len() > 256
    {
        return Err(NO.into());
    }
    let mut fuel = 65536;
    if !bounded(&g.claim, &mut fuel, 0) || !g.hyps.iter().all(|h| bounded(&h.term, &mut fuel, 0)) {
        return Err(NO.into());
    }
    let mut part = quantifiers::open_frames(g)?;
    guards::simplify(&mut part);
    context::simplify(&mut part)?;
    part.claim = norm(part.claim)?;
    let result = store_cases(&part, defs, 2, true).ok_or(NO)??;
    Ok((result, None))
}

pub(in crate::native_proof) fn matrices(
    g: &Goal,
    defs: &DefinitionBodies,
) -> R<(Branches, Option<String>)> {
    let mut fuel = 65536;
    if g.binders.len() > 256
        || g.hyps.len() > 256
        || !bounded(&g.claim, &mut fuel, 0)
        || !g.hyps.iter().all(|h| bounded(&h.term, &mut fuel, 0))
    {
        return Err(NO.into());
    }
    let mut observed = false;
    let mut update = false;
    let mut ids = Vec::new();
    let mut shape = &g.claim;
    for _ in 0..32 {
        shape = match shape {
            Term::Forall(_, _, p) | Term::Infix(Op::Imp, _, p) => p,
            _ => break,
        };
    }
    walk(
        shape,
        |t| {
            observed |= app(t, "Makoto.Seq.get").is_some()
                || matches!(t,Term::App(f,_) if matches!(f.as_ref(),Term::SpecFn{..}));
            update |= app(t, "Makoto.Seq.update").is_some();
            if let Term::Var(i) = t {
                if !ids.contains(i) {
                    ids.push(*i);
                }
            }
        },
        512,
    );
    if !observed {
        return Err(NO.into());
    }
    if !update
        && !g.hyps.iter().any(|h| match &h.term {
            Term::Infix(Op::Eq, a, b) => [(a, b), (b, a)].into_iter().any(|(lhs, rhs)| {
                matches!(lhs.as_ref(), Term::Var(i) if ids.contains(i))
                    && app(rhs, "Makoto.Seq.update").is_some()
            }),
            _ => false,
        })
    {
        return Err(NO.into());
    }
    for i in ids {
        let Some(b) = g.binders.iter().find(|b| b.bv.id == i) else {
            continue;
        };
        let ukehi::term::Carrier::Named { module, name } = &b.carrier else {
            continue;
        };
        let Some(variants) = defs.datatypes().variants(&b.carrier) else {
            continue;
        };
        if variants.is_empty() || variants.len() > 6 {
            continue;
        }
        let mut out = Vec::new();
        for v in variants {
            let mut branch = g.clone();
            guards::simplify(&mut branch);
            cases::simplify(
                &mut branch,
                &[eq(
                    b.bv.var(),
                    Term::Ctor {
                        module: module.clone(),
                        ty: name.clone(),
                        variant: v.clone(),
                    },
                )],
            )?;
            out.extend(part(branch, defs)?);
        }
        return Ok((out, None));
    }
    Ok((part(g.clone(), defs)?, None))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native_proof::{kernel, search};
    use ukehi::term::{app as apply, imp, Bv, Carrier};
    use ukehi::{GoalBinder, Hyp};
    #[test]
    fn equal_reads_at_distinct_offsets_keep_the_complete_originating_guard() {
        let a = Bv::new("bytes");
        let schema = Bv::new("bytes");
        let j = Bv::new("position");
        let k = Bv::new("position");
        let range = |q: &Bv, end: i128| and(le(int(0), q.var()), lt(q.var(), int(end)));
        let at = |q: &Bv| infix(Op::Add, int(6), q.var());
        for (slot, extent, positive, expected) in [
            (10, 3, true, true),
            (7, 3, true, false),
            (10, 2, true, false),
            (10, 3, false, false),
        ] {
            let store = apply(
                Term::Const("Makoto.Seq.update"),
                vec![a.var(), int(slot), int(99)],
            );
            let agreement = Term::Forall(
                j.clone(),
                Carrier::Int,
                Box::new(imp(
                    range(&j, extent),
                    eq(seq_get(a.var(), at(&j)), seq_get(schema.var(), j.var())),
                )),
            );
            let g = Goal {
                binders: [&a, &schema]
                    .into_iter()
                    .map(|x| GoalBinder {
                        bv: x.clone(),
                        carrier: Carrier::List(Box::new(Carrier::Int)),
                        source: String::new(),
                    })
                    .collect(),
                hyps: vec![Hyp {
                    term: if positive {
                        agreement
                    } else {
                        Term::Not(Box::new(agreement))
                    },
                    origin: String::new(),
                }],
                claim: Term::Forall(
                    k.clone(),
                    Carrier::Int,
                    Box::new(imp(
                        range(&k, 3),
                        eq(seq_get(store, at(&k)), seq_get(schema.var(), k.var())),
                    )),
                ),
            };
            let defs = DefinitionBodies::default();
            for result in [
                matrices(&g, &defs).map(|(rows, _)| rows),
                pointwise(&g, &defs),
            ] {
                let accepted = result.as_ref().is_ok_and(|rows| {
                    rows.iter()
                        .all(|r| search::refute(r).is_some_and(|w| kernel::check(r, &w).unwrap()))
                });
                assert_eq!(accepted, expected, "{slot}/{extent}/{positive}: {result:?}");
            }
        }
    }
    #[test]
    fn extending_an_integer_indexed_prefix_checks_hit_miss_and_bounds() {
        let s = Bv::new("list");
        let at = Bv::new("base");
        let n = Bv::new("count");
        let prefix = |list: Term, end: Term| {
            let j = Bv::new("j");
            let cell = seq_get(list, infix(Op::Add, at.var(), j.var()));
            Term::Forall(
                j.clone(),
                Carrier::Int,
                Box::new(imp(
                    and(le(int(0), j.var()), lt(j.var(), end)),
                    eq(cell, j.var()),
                )),
            )
        };
        let slot = infix(Op::Add, at.var(), n.var());
        for (correct_value, in_bounds, good) in [
            (true, true, true),
            (false, true, false),
            (true, false, false),
        ] {
            let value = if correct_value {
                n.var()
            } else {
                infix(Op::Add, n.var(), int(1))
            };
            let after = apply(
                Term::Const("Makoto.Seq.update"),
                vec![s.var(), slot.clone(), value],
            );
            let mut facts = vec![
                prefix(s.var(), n.var()),
                le(int(0), at.var()),
                le(int(0), n.var()),
            ];
            if in_bounds {
                facts.push(lt(slot.clone(), seq_len(s.var())));
            }
            let g = Goal {
                binders: [
                    (&s, Carrier::List(Box::new(Carrier::Int))),
                    (&at, Carrier::Int),
                    (&n, Carrier::Int),
                ]
                .into_iter()
                .map(|(v, carrier)| GoalBinder {
                    bv: v.clone(),
                    carrier,
                    source: String::new(),
                })
                .collect(),
                hyps: facts
                    .into_iter()
                    .map(|term| Hyp {
                        term,
                        origin: String::new(),
                    })
                    .collect(),
                claim: prefix(after, infix(Op::Add, n.var(), int(1))),
            };
            let rows = matrices(&g, &DefinitionBodies::default());
            let accepted = rows.as_ref().is_ok_and(|(rs, _)| {
                rs.iter()
                    .all(|r| search::refute(r).is_some_and(|w| kernel::check(r, &w).unwrap()))
            });
            assert_eq!(accepted, good, "{correct_value}/{in_bounds}: {rows:?}");
        }
    }
}

#[cfg(test)]
mod copy_tests {
    use super::*;
    use crate::native_proof::{kernel, search};
    use ukehi::term::{app as apply, imp, Bv, Carrier};
    use ukehi::{GoalBinder, Hyp};
    #[test]
    fn reverse_copy_requires_the_correct_source_and_destination_bounds() {
        let old = Bv::new("original");
        let cur = Bv::new("current");
        let pos = Bv::new("position");
        let extra = Bv::new("amount");
        let end = Bv::new("end");
        let j = Bv::new("index");
        let add = |x, y| infix(Op::Add, x, y);
        let last = infix(Op::Sub, pos.var(), int(1));
        let slot = add(last.clone(), extra.var());
        let forall = |c, p| Term::Forall(j.clone(), Carrier::Int, Box::new(imp(c, p)));
        let between = |lo, hi| and(le(lo, j.var()), lt(j.var(), hi));
        let original = seq_get(old.var(), j.var());
        let suffix = forall(
            between(pos.var(), end.var()),
            eq(
                seq_get(cur.var(), add(j.var(), extra.var())),
                original.clone(),
            ),
        );
        let before = forall(
            between(int(0), seq_len(cur.var())),
            imp(
                lt(j.var(), add(pos.var(), extra.var())),
                eq(seq_get(cur.var(), j.var()), original.clone()),
            ),
        );
        for (correct, bounded, good) in [
            (true, true, true),
            (false, true, false),
            (true, false, false),
        ] {
            let v = seq_get(cur.var(), if correct { last.clone() } else { pos.var() });
            let updated = apply(
                Term::Const("Makoto.Seq.update"),
                vec![cur.var(), slot.clone(), v],
            );
            let index = Bv::new("index");
            let target = Term::Forall(
                index.clone(),
                Carrier::Int,
                Box::new(imp(
                    and(le(last.clone(), index.var()), lt(index.var(), end.var())),
                    eq(
                        seq_get(updated, add(index.var(), extra.var())),
                        seq_get(old.var(), index.var()),
                    ),
                )),
            );
            let mut facts = vec![
                before.clone(),
                suffix.clone(),
                le(int(1), pos.var()),
                le(int(0), extra.var()),
                le(pos.var(), end.var()),
                le(end.var(), seq_len(cur.var())),
            ];
            if bounded {
                facts.push(lt(slot.clone(), seq_len(cur.var())));
            }
            let list = Carrier::List(Box::new(Carrier::Int));
            let g = Goal {
                binders: [
                    (&old, list.clone()),
                    (&cur, list),
                    (&pos, Carrier::Int),
                    (&extra, Carrier::Int),
                    (&end, Carrier::Int),
                ]
                .into_iter()
                .map(|(b, c)| GoalBinder {
                    bv: b.clone(),
                    carrier: c,
                    source: String::new(),
                })
                .collect(),
                hyps: facts
                    .into_iter()
                    .map(|term| Hyp {
                        term,
                        origin: String::new(),
                    })
                    .collect(),
                claim: target,
            };
            let r = copy(&g, &DefinitionBodies::default());
            let ok = r.as_ref().is_ok_and(|(rs, _)| {
                rs.iter()
                    .all(|r| search::refute(r).is_some_and(|w| kernel::check(r, &w).unwrap()))
            });
            assert_eq!(ok, good, "{correct}/{bounded}: {r:?}");
        }
    }
}
