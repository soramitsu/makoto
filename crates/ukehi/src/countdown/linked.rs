//! One guarded fold over an owned, refined list. Admission uses no fact
//! supplied by a proof, or even a termination obligation. The invariant
//! and the lower bound must be present in the emitted definition itself.
use super::{Budget, MAX_NODES};
use crate::defs::{definition, termination_components, Definition};
use crate::names::{field_component, R};
use crate::term::{app, app1, eq, infix, int, le, lt, Bv, Carrier, Op, Pat, Term};
use makoto_core::{
    BoundId, IntTy, LocalId, Program, QName, Spec, SpecBinOp, SpecFn, SpecKind as K,
    SpecPattern as P, Ty, TypeDef,
};

/// Projection names and proof paths are reconstructed, never read from
/// the witness. Paths contain only conjunction projections .1 and .2.
pub(crate) struct Linked {
    pub(crate) measure: QName,
    pub(crate) tail: String,
    pub(crate) depth: String,
    pub(crate) history_path: String,
    pub(crate) bound_path: String,
}

fn local(s: &Spec, id: LocalId) -> bool {
    matches!(s.kind, K::Local(v) if v == id)
}

fn payload(s: &Spec, id: BoundId) -> bool {
    matches!(s.kind, K::Bound(v) if v == id)
}

fn number(s: &Spec, n: &str) -> bool {
    s.ty == Ty::MathInt && matches!(&s.kind, K::Int(k) if k == n)
}

fn lifted_field(s: &Spec) -> Option<(&Spec, u32)> {
    let K::Lift(x) = &s.kind else { return None };
    let K::Field(base, i) = &x.kind else {
        return None;
    };
    (s.ty == Ty::MathInt && x.ty == Ty::Int(IntTy::U64)).then_some((base, *i))
}

// Restrict the carried value to the original accumulator, projections
// from the reached node and applications of *other* checked definitions.
// In particular no erased let, hidden recursive call or shadowing binder.
fn accumulator(
    p: &Program,
    f: &SpecFn,
    s: &Spec,
    node: BoundId,
    budget: &mut Budget,
    d: usize,
) -> bool {
    if budget.visit(d).is_err() {
        return false;
    }
    match &s.kind {
        K::Local(id) => *id == f.params[0],
        K::Field(parent, _) => payload(parent, node),
        K::Call(id, args) => p.spec_fns.get(id.index()).is_some_and(|callee| {
            callee.name != f.name
                && args.len() == callee.params.len()
                && args
                    .iter()
                    .all(|a| accumulator(p, f, a, node, budget, d + 1))
        }),
        _ => false,
    }
}

/// Core independently identifies the depth helper, the two field
/// indices, and the exact argument of the only recursive call.
fn source<'a>(p: &'a Program, f: &SpecFn) -> Option<(&'a SpecFn, String, String)> {
    let [acc, history] = f.params.as_slice() else {
        return None;
    };
    let [m] = f.decreases.as_slice() else {
        return None;
    };
    let K::Call(id, args) = &m.kind else {
        return None;
    };
    let [arg] = args.as_slice() else { return None };
    if !f.recursive
        || !f.requires.is_empty()
        || acc == history
        || m.ty != Ty::MathInt
        || !matches!(f.ret, Ty::MathInt | Ty::MathMap(..))
        || f.locals.get(acc.index())?.ty != f.ret
        || !local(arg, *history)
    {
        return None;
    }
    let input = &f.locals.get(history.index())?.ty;
    let Ty::Option(boxed) = input else {
        return None;
    };
    let Ty::Box(element) = boxed.as_ref() else {
        return None;
    };
    let Ty::Refined(rid) = element.as_ref() else {
        return None;
    };
    let TypeDef::Refine(refinement) = p.types.get(rid.index())? else {
        return None;
    };
    let Ty::Struct(sid) = refinement.base else {
        return None;
    };
    let TypeDef::Struct(record) = p.types.get(sid.index())? else {
        return None;
    };

    let helper = p.spec_fns.get(id.index())?;
    let [u] = helper.params.as_slice() else {
        return None;
    };
    if helper.recursive
        || helper.name == f.name
        || !helper.requires.is_empty()
        || !helper.decreases.is_empty()
        || helper.ret != Ty::MathInt
        || &helper.locals.get(u.index())?.ty != input
    {
        return None;
    }
    let K::Match(v, arms) = &helper.body.kind else {
        return None;
    };
    let [some, none] = arms.as_slice() else {
        return None;
    };
    let P::Some(Some(n)) = &some.pattern else {
        return None;
    };
    let K::Binary(SpecBinOp::Add, lhs, rhs) = &some.body.kind else {
        return None;
    };
    let (owner, depth) = lifted_field(lhs)?;
    if !local(v, *u)
        || n.ty != **boxed
        || n.range.is_some()
        || !payload(owner, n.id)
        || !number(rhs, "1")
        || !matches!(none.pattern, P::None)
        || !number(&none.body, "0")
        || record.fields.get(depth as usize)?.ty != Ty::Int(IntTy::U64)
    {
        return None;
    }

    let K::Match(v, arms) = &refinement.pred.kind else {
        return None;
    };
    let K::Field(parent, tail) = &v.kind else {
        return None;
    };
    let [some, none] = arms.as_slice() else {
        return None;
    };
    let P::Some(Some(child)) = &some.pattern else {
        return None;
    };
    let K::Binary(SpecBinOp::Lt, l, r) = &some.body.kind else {
        return None;
    };
    let (lo, left_idx) = lifted_field(l)?;
    let (hi, right_idx) = lifted_field(r)?;
    if !matches!(parent.kind, K::SelfValue)
        || &record.fields.get(*tail as usize)?.ty != input
        || child.ty != **boxed
        || child.range.is_some()
        || !payload(lo, child.id)
        || !matches!(hi.kind, K::SelfValue)
        || left_idx != depth
        || right_idx != depth
        || !matches!(none.pattern, P::None)
        || !matches!(none.body.kind, K::Bool(true))
    {
        return None;
    }

    let K::Match(v, arms) = &f.body.kind else {
        return None;
    };
    let [none, some] = arms.as_slice() else {
        return None;
    };
    let P::Some(Some(node)) = &some.pattern else {
        return None;
    };
    let K::Call(recur, args) = &some.body.kind else {
        return None;
    };
    let [next, link] = args.as_slice() else {
        return None;
    };
    let K::Field(owner, index) = &link.kind else {
        return None;
    };
    if !local(v, *history)
        || !matches!(none.pattern, P::None)
        || !local(&none.body, *acc)
        || node.ty != **boxed
        || node.range.is_some()
        || !payload(owner, node.id)
        || p.spec_fns.get(recur.index())?.name != f.name
        || index != tail
        || &link.ty != input
        || !accumulator(p, f, next, node.id, &mut Budget { left: MAX_NODES }, 0)
    {
        return None;
    }
    let field = |i: u32| {
        field_component(record, i as usize, f.span)
            .ok()
            .map(|n| format!("f_{n}"))
    };
    Some((helper, field(*tail)?, field(depth)?))
}

fn named(f: &SpecFn) -> Term {
    Term::SpecFn {
        module: f.name.module.clone(),
        name: f.name.name.clone(),
    }
}

fn proj(x: &Bv, field: &str) -> Term {
    Term::Proj(Box::new(x.var()), field.into())
}

// A recursive occurrence outside the one inspected call, including in
// the domain, off-domain default, match scrutinee or first argument,
// must never borrow the strict decrease proved for that call.
// Without a target count *all* specification calls. A domain or default
// must not introduce an indirect dependency via another definition.
fn calls(t: &Term, own: Option<&QName>, budget: &mut Budget, depth: usize) -> Option<usize> {
    budget.visit(depth).ok()?;
    let mut visit = |v| calls(v, own, budget, depth + 1);
    use Term::*;
    Some(match t {
        SpecFn { module, name } => {
            usize::from(own.is_none_or(|f| module == &f.module && name == &f.name))
        }
        App(f, xs) => {
            let mut n = visit(f.as_ref())?;
            for x in xs {
                n += visit(x)?;
            }
            n
        }
        Infix(_, a, b) | Let(_, _, a, b) | StructUpdate(a, _, b) => visit(a)? + visit(b)?,
        Not(a) | Neg(a) | BNot(a) | Forall(_, _, a) | Exists(_, _, a) | Proj(a, _) => visit(a)?,
        Ite(c, a, b) | Dite(_, c, a, b) | CIte(_, c, a, b) | CDite(_, _, c, a, b) => {
            visit(c)? + visit(a)? + visit(b)?
        }
        Match(v, arms) => {
            let mut n = visit(v)?;
            for (_, a) in arms {
                n += visit(a)?;
            }
            n
        }
        ListLit(_, xs) => xs.iter().try_fold(0, |n, x| Some(n + visit(x)?))?,
        StructLit(_, fields) => fields.iter().try_fold(0, |n, (_, x)| Some(n + visit(x)?))?,
        Var(_)
        | Const(_)
        | Hole
        | Ctor { .. }
        | Int(_)
        | Nat(_)
        | True
        | False
        | BTrue
        | BFalse
        | Unit
        | Type(_)
        | NoneLit(_) => 0,
    })
}

// Project positive conjunctions only. A bound under an implication
// or for a different binder cannot establish the current node's depth.
fn path(t: &Term, target: &Term) -> Option<String> {
    if t == target {
        return Some(String::new());
    }
    let Term::Infix(Op::And, a, b) = t else {
        return None;
    };
    path(a, target)
        .map(|s| format!(".1{s}"))
        .or_else(|| path(b, target).map(|s| format!(".2{s}")))
}

fn emitted(
    f: &SpecFn,
    def: &Definition,
    helper: &SpecFn,
    rank: &Definition,
    components: &[Term],
    tail: String,
    depth: String,
) -> Option<Linked> {
    let [(acc, output, _), (history, option, _)] = def.params.as_slice() else {
        return None;
    };
    let Carrier::Option(record) = option else {
        return None;
    };
    let [(arg, input, _)] = rank.params.as_slice() else {
        return None;
    };
    let mut budget = Budget { left: MAX_NODES };
    let Term::CDite(kind, guard, domain, body, fallback) = &def.body else {
        return None;
    };
    budget.visit(0).ok()?;
    if kind != output
        || calls(domain, None, &mut budget, 1)? != 0
        || calls(body, Some(&f.name), &mut budget, 1)? != 1
        || calls(fallback, None, &mut budget, 1)? != 0
        || input != option
        || !matches!(record.as_ref(), Carrier::Named { .. })
        || rank.result != Carrier::Int
        || def.result != *output
        || acc.id == history.id
    {
        return None;
    }

    // The printed rank is exactly (depth_of(history) + 1).toNat.
    let measure = app(named(helper), vec![history.var()]);
    let expected = Term::Proj(Box::new(infix(Op::Add, measure, int(1))), "toNat".into());
    if components != [expected] {
        return None;
    }
    let Term::Match(v, arms) = &rank.body else {
        return None;
    };
    let [(Pat::Some(Some(a)), add), (Pat::None, base)] = arms.as_slice() else {
        return None;
    };
    if **v != arg.var()
        || a.id == arg.id
        || *add != infix(Op::Add, proj(a, &depth), int(1))
        || *base != int(0)
    {
        return None;
    }

    // Inspect the actual dependent guard. In the Some branch apply the
    // option premise to the reached payload and its own branch equality.
    let (history_path, premise) = match domain.as_ref() {
        Term::Infix(Op::And, _, right) => (".2", right.as_ref()),
        t => ("", t),
    };
    let Term::Forall(w, ty, implication) = premise else {
        return None;
    };
    let Term::Infix(Op::Imp, tag, facts) = implication.as_ref() else {
        return None;
    };
    let Term::Infix(Op::And, ordinary, invariant) = facts.as_ref() else {
        return None;
    };
    if ty != record.as_ref() || **tag != eq(history.var(), app1("some", w.var())) {
        return None;
    }
    let bound_path = format!(".1{}", path(ordinary, &le(int(0), proj(w, &depth)))?);
    let Term::Match(link, alternatives) = invariant.as_ref() else {
        return None;
    };
    let [(Pat::Some(Some(child)), strict), (Pat::None, Term::True)] = alternatives.as_slice()
    else {
        return None;
    };
    if **link != proj(w, &tail) || *strict != lt(proj(child, &depth), proj(w, &depth)) {
        return None;
    }

    // The let appears in the recursive renderer only. It must name the
    // original input. Calls in the absent branch are never admitted.
    let Term::Let(m, sort, original, arms) = body.as_ref() else {
        return None;
    };
    let Term::Match(v, arms) = arms.as_ref() else {
        return None;
    };
    let [(Pat::None, stop), (Pat::Some(Some(n)), call)] = arms.as_slice() else {
        return None;
    };
    let Term::App(head, args) = call else {
        return None;
    };
    let [_, next] = args.as_slice() else {
        return None;
    };
    let binders = [acc.id, history.id, guard.id, m.id, n.id, w.id, child.id];
    if binders
        .iter()
        .enumerate()
        .any(|(i, id)| binders[..i].contains(id))
        || sort != option
        || **original != history.var()
        || **v != m.var()
        || *stop != acc.var()
        || **head != named(f)
        || *next != proj(n, &tail)
    {
        return None;
    }
    Some(Linked {
        measure: helper.name.clone(),
        tail,
        depth,
        history_path: history_path.into(),
        bound_path,
    })
}

/// Check the bounded Core shape before lowering an unsupported measure.
/// The printer can reuse its existing declaration.
pub(super) fn admit(p: &Program, f: &SpecFn) -> R<bool> {
    Ok(check(p, f, None)?.is_some())
}

pub(crate) fn recognize(p: &Program, f: &SpecFn, def: &Definition) -> R<Option<Linked>> {
    check(p, f, Some(def))
}

fn check(p: &Program, f: &SpecFn, existing: Option<&Definition>) -> R<Option<Linked>> {
    let Some((helper, tail, depth)) = source(p, f) else {
        return Ok(None);
    };
    let generated;
    let def = match existing {
        Some(d) => d,
        None => {
            generated = definition(p, f)?;
            &generated
        }
    };
    let rank = definition(p, helper)?;
    let components = termination_components(p, f, def)?;
    Ok(emitted(f, def, helper, &rank, &components, tail, depth))
}

#[cfg(test)]
mod tests;
