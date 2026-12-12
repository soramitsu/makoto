//! Bounded elimination of counterexamples over records and sequence views.
//! All substitutions come from equalities in the current conjunction.
//! Guards become facts only in their own case. Exhaustion leaves the goal open.
use super::{applied, subterms, Prep, LIMIT, MAX_FACTS, R};
use ukehi::term::{eq, infix, int, le, lt, not, seq_get, seq_len, Carrier, Op, Term};
use ukehi::{DefinitionBodies, Goal};

const MAX_NODES: usize = 256;
const MAX_CASES: usize = 16;
const MAX_STEPS: usize = 96;

fn simple(t: &Term) -> bool {
    let mut nodes = vec![];
    subterms(t, &mut nodes);
    nodes.len() <= MAX_NODES
        && !nodes.iter().any(|n| {
            matches!(
                n,
                Term::Forall(..)
                    | Term::Exists(..)
                    | Term::Let(..)
                    | Term::Match(..)
                    | Term::Dite(..)
                    | Term::CDite(..)
                    | Term::Hole
            )
        })
}

fn flatten(t: Term, facts: &mut Vec<Term>) -> R<()> {
    match t {
        Term::Infix(Op::And, a, b) => {
            flatten(*a, facts)?;
            flatten(*b, facts)?;
        }
        Term::True => {}
        v if !facts.contains(&v) => {
            if facts.len() >= MAX_FACTS || !simple(&v) {
                return Err(LIMIT.into());
            }
            facts.push(v);
        }
        _ => {}
    }
    Ok(())
}

// A universal is used only by specialization at an integer in scope.
fn instance(p: &mut Prep, q: &Term, x: &Term) -> R<Option<Term>> {
    let Term::Forall(b, Carrier::Int, body) = q else {
        return Ok(None);
    };
    if p.carriers.contains_key(&b.id) {
        return Err("index already in scope".into());
    }
    if !simple(body) {
        return Ok(None);
    }
    let t = p.map(*body.clone(), &mut |_, t| {
        Ok((*t == b.var()).then(|| x.clone()))
    })?;
    Ok(p.closed(&t).then_some(t))
}

pub(super) fn prepare(goal: &Goal, definitions: &DefinitionBodies) -> R<Goal> {
    if goal.hyps.len() > MAX_FACTS
        || !goal
            .binders
            .iter()
            .any(|b| definitions.datatypes().fields(&b.carrier).is_some())
    {
        return Err("no bounded record context".into());
    }
    let mut p = Prep::new(super::super::quantifiers::open(goal)?, definitions);
    if !simple(&p.goal.claim) || !p.closed(&p.goal.claim) {
        return Err("unsupported record claim".into());
    }
    let mut facts = Vec::new();
    let mut universals = Vec::new();
    let mut indices = Vec::new();
    for h in std::mem::take(&mut p.goal.hyps) {
        match &h.term {
            Term::Forall(_, Carrier::Int, _) => universals.push(h.term),
            // In (∀i. P i) → Q, choose a counterexample to P if Q is
            // false. If Q holds, any integer works. Each witness is fresh.
            Term::Infix(Op::Imp, q, c)
                if matches!(q.as_ref(), Term::Forall(_, Carrier::Int, _))
                    && simple(c)
                    && p.closed(c) =>
            {
                let x = p.fresh(
                    "index",
                    Carrier::Int,
                    "counterexample to a universal premise",
                )?;
                if let Some(i) = instance(&mut p, q, &x)? {
                    indices.push(x);
                    flatten(infix(Op::Imp, i, *c.clone()), &mut facts)?;
                }
            }
            t if simple(t) && p.closed(t) => flatten(h.term, &mut facts)?,
            _ => {} // Weakening: unused premises may be dropped.
        }
    }
    flatten(not(p.goal.claim.clone()), &mut facts)?;
    if !universals.is_empty() {
        for term in &facts {
            let mut nodes = vec![];
            subterms(term, &mut nodes);
            for n in nodes {
                if let Some([_, v @ Term::Var(id)]) = applied(n, "Makoto.Seq.get") {
                    if p.carriers.get(id) == Some(&Carrier::Int) && !indices.contains(v) {
                        indices.push(v.clone());
                    }
                }
            }
        }
        for q in universals {
            for x in &indices {
                if let Some(i) = instance(&mut p, &q, x)? {
                    flatten(i, &mut facts)?;
                }
            }
        }
    }
    let mut budget = MAX_CASES;
    eliminate(&mut p, facts, &mut budget)?;
    Ok(Goal {
        binders: goal.binders.clone(),
        hyps: vec![],
        claim: Term::True,
    })
}

fn known(facts: &[Term], t: &Term) -> bool {
    match t {
        Term::True => true,
        Term::Infix(Op::And, a, b) => known(facts, a) && known(facts, b),
        Term::Infix(Op::Eq, a, b) => {
            facts.contains(t)
                || facts
                    .iter()
                    .any(|e| matches!(e, Term::Infix(Op::Eq, x, y) if x == b && y == a))
        }
        _ => facts.contains(t),
    }
}

fn fold(p: &Prep, facts: &[Term], t: &Term) -> Option<Term> {
    use Term::*;
    let truth = |v: bool| if v { True } else { False };
    match t {
        Infix(op, a, b) => {
            let (x, y) = (a.as_ref(), b.as_ref());
            match op {
                Op::Eq | Op::Le if x == y => Some(True),
                Op::Lt if x == y => Some(False),
                Op::Eq => match (x, y) {
                    (Int(i), Int(j)) => Some(truth(i == j)),
                    (BTrue, BFalse) | (BFalse, BTrue) => Some(False),
                    (ListLit(_, l), ListLit(_, r)) if l.len() != r.len() => Some(False),
                    (BTrue | BFalse, Var(_) | App(..)) => Some(eq(y.clone(), x.clone())),
                    (App(f, args), BTrue | BFalse) if **f == Const("decide") && args.len() == 1 => {
                        Some(if *y == BTrue {
                            args[0].clone()
                        } else {
                            not(args[0].clone())
                        })
                    }
                    _ => None,
                },
                Op::Imp if *x == False || *y == True => Some(True),
                Op::Imp if known(facts, x) => Some(y.clone()),
                Op::Imp if facts.iter().any(|v| matches!(v, Not(z) if z.as_ref() == y)) => {
                    Some(not(x.clone()))
                }
                Op::And if *x == False || *y == False => Some(False),
                Op::And if known(facts, x) => Some(y.clone()),
                Op::And if known(facts, y) => Some(x.clone()),
                Op::Or if *x == False => Some(y.clone()),
                Op::Or if *y == False => Some(x.clone()),
                Op::Or if known(facts, x) || known(facts, y) => Some(True),
                Op::Iff if *x == True => Some(y.clone()),
                Op::Iff if *x == False => Some(not(y.clone())),
                _ => match (op, x, y) {
                    (Op::Add, Int(i), Int(j)) => Some(Int(i + j)),
                    (Op::Le, Int(i), Int(j)) => Some(truth(i <= j)),
                    (Op::Lt, Int(i), Int(j)) => Some(truth(i < j)),
                    _ => None,
                },
            }
        }
        BNot(x) if **x == BTrue => Some(BFalse),
        BNot(x) if **x == BFalse => Some(BTrue),
        Not(x) if known(facts, x) => Some(False),
        Not(x) if **x == False => Some(True),
        Not(x) => match x.as_ref() {
            Not(a) => Some(*a.clone()),
            Infix(Op::Imp, a, b) => Some(infix(Op::And, *a.clone(), not(*b.clone()))),
            _ => None,
        },
        Ite(g, y, _) | CIte(_, g, y, _) if known(facts, g) => Some(*y.clone()),
        Ite(g, _, n) | CIte(_, g, _, n) if **g == False => Some(*n.clone()),
        Proj(base, field) => match base.as_ref() {
            StructUpdate(_, key, val) if key == field => Some(*val.clone()),
            StructLit(ty, fields) => {
                let declared = p.definitions.datatypes().fields(ty)?;
                if !declared
                    .iter()
                    .map(|f| &f.0)
                    .eq(fields.iter().map(|f| &f.0))
                {
                    return None;
                }
                fields
                    .iter()
                    .find(|(k, _)| k == field)
                    .map(|(_, v)| v.clone())
            }
            _ => None,
        },
        App(f, args) => match (f.as_ref(), args.as_slice()) {
            (Const("Makoto.Seq.len"), [ListLit(_, l)]) => Some(int(l.len())),
            (Const("Makoto.Seq.len"), [s]) => {
                let [xs, _] = applied(s, "Makoto.Seq.push")? else {
                    return None;
                };
                Some(infix(Op::Add, seq_len(xs.clone()), int(1)))
            }
            (Const("Makoto.Seq.concat"), [ListLit(_, xs), y]) if xs.is_empty() => Some(y.clone()),
            (Const("Makoto.Seq.get"), [s, i]) => {
                let [xs, x] = applied(s, "Makoto.Seq.push")? else {
                    return None;
                };
                let n = seq_len(xs.clone());
                if *i == n {
                    Some(x.clone())
                } else if known(facts, &le(int(0), i.clone())) && known(facts, &lt(i.clone(), n)) {
                    Some(seq_get(xs.clone(), i.clone()))
                } else {
                    None
                }
            }
            (Const(name), [x]) => p.definitions.datatypes().constructor_observation(name, x),
            _ => None,
        },
        _ => None,
    }
}

// Each returned list covers every valuation of the current conjunction.
// In the successor case the two alternatives follow from integrality.
fn cases(p: &Prep, facts: &[Term]) -> Option<Vec<Term>> {
    use Term::*;
    for t in facts {
        let Infix(Op::Imp, guard, _) = t else {
            continue;
        };
        let Infix(Op::Eq, a, _) = guard.as_ref() else {
            continue;
        };
        match a.as_ref() {
            Var(id) if p.carriers.get(id) == Some(&Carrier::Bool) => {
                return Some(vec![eq(*a.clone(), BTrue), eq(*a.clone(), BFalse)])
            }
            App(f, xs) => {
                let (Const(name), [Var(id)]) = (f.as_ref(), xs.as_slice()) else {
                    continue;
                };
                let Some(carrier) = p.carriers.get(id) else {
                    continue;
                };
                let decl = p.definitions.datatypes();
                if decl.enum_tag(carrier) == Some(*name) && decl.tag_variants(name) == Some(2) {
                    return Some(vec![eq(*a.clone(), int(0)), eq(*a.clone(), int(1))]);
                }
            }
            _ => {}
        }
    }
    for t in facts {
        let Infix(Op::Lt, i, n) = t else { continue };
        let Var(id) = i.as_ref() else { continue };
        if p.carriers.get(id) != Some(&Carrier::Int) {
            continue;
        }
        if let Infix(Op::Add, k, one) = n.as_ref() {
            let prior = lt(*i.clone(), *k.clone());
            if k != i && **one == int(1) && !facts.contains(&prior) {
                return Some(vec![prior, eq(*i.clone(), *k.clone())]);
            }
        }
        if known(facts, &le(int(0), *i.clone())) {
            for width in 0..=4 {
                if **n == int(width) {
                    return Some((0..width).map(|k| eq(*i.clone(), int(k))).collect());
                }
            }
        }
    }
    None
}

fn rule<'a>(p: &Prep, facts: &'a [Term]) -> Option<(&'a Term, &'a Term)> {
    use Term::*;
    for t in facts {
        let Infix(Op::Eq, a, b) = t else { continue };
        if applied(b, "decide").is_some() {
            continue;
        }
        match a.as_ref() {
            Var(_) | Proj(..) => {}
            App(f, _)
                if matches!(f.as_ref(), Const(name) if *name == "Makoto.Seq.len"
                    || p.definitions.datatypes().tag_variants(name).is_some()) => {}
            _ => continue,
        }
        let mut nodes = vec![];
        subterms(b, &mut nodes);
        if nodes.contains(&a.as_ref()) {
            continue;
        }
        if facts.iter().any(|u| {
            if t == u {
                return false;
            }
            let mut parts = vec![];
            subterms(u, &mut parts);
            parts.contains(&a.as_ref())
        }) {
            return Some((a, b));
        }
    }
    None
}

fn eliminate(p: &mut Prep, mut facts: Vec<Term>, budget: &mut usize) -> R<()> {
    *budget = budget.checked_sub(1).ok_or(LIMIT)?;
    for _ in 0..MAX_STEPS {
        let pivot = rule(p, &facts);
        let mut next = Vec::new();
        for t in &facts {
            if let (Some((k, v)), Term::Infix(Op::Eq, a, b)) = (pivot, t) {
                if k == a.as_ref() && v == b.as_ref() {
                    flatten(t.clone(), &mut next)?;
                    continue;
                }
            }
            let reduced = p.map(t.clone(), &mut |p, v| {
                if let Some((k, value)) = pivot {
                    if k == v {
                        return Ok(Some(value.clone()));
                    }
                }
                Ok(fold(p, &facts, v))
            })?;
            if reduced == Term::False {
                return Ok(());
            }
            flatten(reduced, &mut next)?;
        }
        if next == facts {
            let Some(choices) = cases(p, &facts) else {
                return Err("open record case".into());
            };
            for branch in choices {
                // Count the case guard before a child can close by contradiction.
                if facts.len() >= MAX_FACTS || !simple(&branch) {
                    return Err(LIMIT.into());
                }
                let mut child = facts.clone();
                child.insert(0, branch);
                eliminate(p, child, budget)?;
            }
            return Ok(());
        }
        facts = next;
    }
    Err(LIMIT.into())
}
