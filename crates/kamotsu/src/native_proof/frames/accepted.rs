//! Decompose an established successful return into consequences. Keep calls
//! opaque when their existing equalities already establish a component.
use super::{app, bounded, context, guards, observations, R};
use crate::native_proof::{cases, closed, congruence, integers, Branches};
use std::collections::BTreeSet;
use ukehi::term::{infix, int, not, Carrier, Op, Term};
use ukehi::{DefinitionBodies, Goal, Hyp};
const NO: &str = "no applicable successful return decomposition";

fn endpoints(g: &Goal, t: &Term, out: &mut Vec<(Term, BTreeSet<i128>)>) -> Option<()> {
    if let Term::Infix(Op::And | Op::Or, a, b) = t {
        endpoints(g, a, out)?;
        return endpoints(g, b, out);
    }
    let Term::Infix(Op::Eq, a, b) = t else {
        return None;
    };
    let (x, n) = match (a.as_ref(), b.as_ref()) {
        (x, Term::Int(k)) | (Term::Int(k), x) => (x, i128::try_from(k).ok()?),
        _ => return None,
    };
    // Restrict this finite partition to real integer list reads.
    let [Term::Var(i), Term::Int(_)] = app(x, "Makoto.Seq.get")? else {
        return None;
    };
    if !g
        .binders
        .iter()
        .any(|v| v.bv.id == *i && matches!(&v.carrier,Carrier::List(c) if **c==Carrier::Int))
    {
        return None;
    }
    let k = if let Some(k) = out.iter().position(|(s, _)| s == x) {
        k
    } else {
        if out.len() >= 2 {
            return None;
        }
        out.push((x.clone(), BTreeSet::new()));
        out.len() - 1
    };
    out[k].1.insert(n);
    (out[k].1.len() <= 3).then_some(())
}
fn parts(x: &Term, cut: &BTreeSet<i128>) -> Option<Vec<Vec<Term>>> {
    let mut probes = Vec::new();
    let mut previous = None;
    for &k in cut {
        let before = k.checked_sub(1)?;
        if previous.is_none_or(|p| p < before) {
            probes.push(before);
        }
        probes.push(k);
        previous = Some(k);
    }
    probes.push(previous?.checked_add(1)?);
    let mut branches = Vec::new();
    // Every comparison to a cut point is constant on the integer interval
    // represented by a probe. Include each feasible interval and each point.
    for v in probes {
        let mut known = Vec::new();
        for &k in cut {
            for (op, yes) in [
                (Op::Eq, v == k),
                (Op::Ne, v != k),
                (Op::Lt, v < k),
                (Op::Le, v <= k),
                (Op::Gt, v > k),
                (Op::Ge, v >= k),
            ] {
                let test = infix(op, x.clone(), int(k));
                known.push(if yes { test } else { not(test) });
            }
        }
        branches.push(known);
    }
    Some(branches)
}
fn alternatives(g: &Goal, original: &Goal, defs: &DefinitionBodies) -> Option<R<Branches>> {
    if !matches!(g.claim, Term::Infix(Op::Or, ..)) {
        return None;
    }
    let mut cuts = Vec::new();
    endpoints(g, &g.claim, &mut cuts)?;
    if cuts.is_empty() {
        return None;
    }
    let mut branches = vec![vec![]];
    for (x, values) in cuts {
        let splits = parts(&x, &values)?;
        let mut next = Vec::new();
        for b in branches {
            for c in &splits {
                let mut facts = b.clone();
                facts.extend_from_slice(c);
                next.push(facts);
            }
        }
        branches = next;
    }
    Some((|| {
        let mut rows = Vec::new();
        for facts in branches {
            let mut intact = original.clone();
            intact.claim = g.claim.clone();
            intact.hyps.extend(facts.iter().cloned().map(|term| Hyp {
                term,
                origin: "observed integer interval".into(),
            }));
            if congruence::ordered(&intact) {
                rows.push(vec![vec![-1]]);
                continue;
            }
            let mut sub = g.clone();
            for _ in 0..2 {
                cases::simplify(&mut sub, &facts)?;
                closed::simplify(&mut sub)?;
                guards::simplify(&mut sub);
                context::simplify(&mut sub)?;
            }
            if sub.claim == Term::True
                || sub.hyps.iter().any(|h| h.term == Term::False)
                || congruence::ordered(&sub)
                || {
                    intact.hyps.extend(sub.hyps.iter().cloned());
                    congruence::ordered(&intact)
                }
            {
                rows.push(vec![vec![-1]]);
            } else {
                rows.extend(super::case(&sub, defs)?.0);
            }
            if rows.len() > 512 {
                return Err(NO.into());
            }
        }
        Ok(rows)
    })())
}
fn shorten(t: &mut Term, out: &mut Vec<Term>, remaining: &mut usize) -> R<()> {
    *remaining = remaining.checked_sub(1).ok_or(NO)?;
    match t {
        Term::Infix(_, a, b) => {
            shorten(a, out, remaining)?;
            shorten(b, out, remaining)?;
        }
        Term::App(_, xs) => {
            for x in xs {
                shorten(x, out, remaining)?;
            }
        }
        Term::Neg(x) | Term::Not(x) | Term::BNot(x) => shorten(x, out, remaining)?,
        _ => return Ok(()),
    }
    if let Some([s]) = app(t, "Makoto.Seq.len") {
        if let Some([base, a, b]) = app(s, "Makoto.Seq.subrange") {
            let (base, a, b) = (base.clone(), a.clone(), b.clone());
            out.extend([
                ukehi::term::le(int(0), a.clone()),
                ukehi::term::le(a.clone(), b.clone()),
                ukehi::term::le(b.clone(), ukehi::term::seq_len(base)),
            ]);
            *t = infix(Op::Sub, b, a);
        }
    }
    if let Some([s, a, b]) = app(t, "Makoto.Seq.subrange") {
        if let Some([base, k, _]) = app(s, "Makoto.Seq.update") {
            let (base, a, b, k) = (base.clone(), a.clone(), b.clone(), k.clone());
            out.push(infix(
                Op::Or,
                ukehi::term::lt(k.clone(), a.clone()),
                ukehi::term::le(b.clone(), k),
            ));
            *t = ukehi::term::app(Term::Const("Makoto.Seq.subrange"), vec![base, a, b]);
        }
    }
    Ok(())
}
// Restore the original scalar from a positive equality when a prior SSA
// pass replaced it with a large pure-call term. The replacement is justified
// by the equality itself, including its arguments, in the current context.
fn restore(g: &Goal, t: &mut Term, remaining: &mut usize) -> R<bool> {
    *remaining = remaining.checked_sub(1).ok_or(NO)?;
    let mut changed = false;
    match t {
        Term::Infix(_, a, b) => {
            changed |= restore(g, a, remaining)?;
            changed |= restore(g, b, remaining)?;
        }
        Term::Neg(a) | Term::Not(a) | Term::BNot(a) | Term::Proj(a, _) => {
            changed |= restore(g, a, remaining)?
        }
        Term::App(_, xs) => {
            for x in xs {
                changed |= restore(g, x, remaining)?;
            }
        }
        _ => return Ok(false),
    }
    if matches!(t,Term::App(f,_) if matches!(f.as_ref(),Term::SpecFn{..})) {
        let mut tested = 0;
        for h in &g.hyps {
            let Term::Infix(Op::Eq, a, b) = &h.term else {
                continue;
            };
            for (v, r) in [(a, b), (b, a)] {
                if !matches!(v.as_ref(), Term::Var(_)) {
                    continue;
                }
                if r.as_ref() == t {
                    *t = (**v).clone();
                    return Ok(true);
                }
                if !matches!((&*t,r.as_ref()),(Term::App(f,x),Term::App(h,y)) if f==h && x.len()==y.len())
                {
                    continue;
                }
                if tested >= 8 {
                    continue;
                }
                tested += 1;
                let mut q = g.clone();
                q.claim = ukehi::term::eq(t.clone(), (**r).clone());
                if congruence::establish(&q) {
                    *t = (**v).clone();
                    return Ok(true);
                }
            }
        }
    }
    Ok(changed)
}
// First-order call results may stand for integer variables in bounds and
// affine expressions. Abstract them uniformly while preserving each positive
// SSA equality, so all actual valuations remain in the arithmetic problem.
pub(super) fn scalar_rows(goal: &Goal, defs: &DefinitionBodies) -> R<Branches> {
    use crate::native_proof::{lower, premises};
    use std::collections::HashMap;
    fn number(t: &Term, defs: &DefinitionBodies, g: &Goal, d: usize) -> bool {
        if d > 24 {
            return false;
        }
        match t {
            Term::Var(b) => g
                .binders
                .iter()
                .any(|v| v.bv.id == *b && v.carrier == Carrier::Int),
            Term::Int(_) | Term::CIte(Carrier::Int, ..) => true,
            Term::Ite(_, a, b) => number(a, defs, g, d + 1) && number(b, defs, g, d + 1),
            Term::Match(_, arms) => {
                !arms.is_empty()
                    && arms.iter().all(|(p, b)| {
                        matches!(p, ukehi::term::Pat::Ctor { .. } | ukehi::term::Pat::Wild)
                            && number(b, defs, g, d + 1)
                    })
            }
            Term::Infix(Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Mod, a, b) => {
                number(a, defs, g, d + 1) && number(b, defs, g, d + 1)
            }
            Term::App(f, _) => {
                matches!(f.as_ref(),Term::SpecFn{module,name} if matches!(defs.datatypes().signature(module,name),Some((_,Carrier::Int))))
            }
            _ => false,
        }
    }
    fn replace(
        t: &mut Term,
        defs: &DefinitionBodies,
        g: &Goal,
        vars: &mut HashMap<Term, ukehi::term::Bv>,
        fresh: &mut Vec<ukehi::GoalBinder>,
        fuel: &mut usize,
    ) -> R<()> {
        *fuel = fuel.checked_sub(1).ok_or(NO)?;
        if matches!(t,Term::App(f,_) if matches!(f.as_ref(),Term::SpecFn{..}))
            || matches!(t, Term::Ite(..) | Term::CIte(..) | Term::Match(..))
        {
            if number(t, defs, g, 0) {
                if vars.len() > 48 {
                    return Err(NO.into());
                }
                let v = vars.entry(t.clone()).or_insert_with(|| {
                    let bv = ukehi::term::Bv::new("scalar_value");
                    fresh.push(ukehi::GoalBinder {
                        bv: bv.clone(),
                        carrier: Carrier::Int,
                        source: "observed integer expression".into(),
                    });
                    bv
                });
                *t = v.var();
                return Ok(());
            }
        }
        match t {
            Term::Infix(_, a, b) => {
                replace(a, defs, g, vars, fresh, fuel)?;
                replace(b, defs, g, vars, fresh, fuel)?;
            }
            Term::Neg(x) | Term::Not(x) | Term::BNot(x) => replace(x, defs, g, vars, fresh, fuel)?,
            Term::App(_, xs) => {
                for x in xs {
                    replace(x, defs, g, vars, fresh, fuel)?;
                }
            }
            _ => {}
        }
        Ok(())
    }
    let mut sub = goal.clone();
    let mut norm_fuel = 65536;
    super::lengths(&mut sub.claim, &mut norm_fuel, 0)?;
    for h in &mut sub.hyps {
        super::lengths(&mut h.term, &mut norm_fuel, 0)?;
    }
    let mut vars = HashMap::new();
    let mut fresh = Vec::new();
    let mut fuel = 65536;
    replace(&mut sub.claim, defs, goal, &mut vars, &mut fresh, &mut fuel)?;
    for h in &mut sub.hyps {
        if let Some(v) = super::remove_decide(&h.term) {
            h.term = v;
        }
        replace(&mut h.term, defs, goal, &mut vars, &mut fresh, &mut fuel)?;
    }
    sub.binders.extend(fresh);
    crate::native_proof::conditionals::normalize(&mut sub)?;
    let types = sub
        .binders
        .iter()
        .map(|b| (b.bv.id, b.carrier.clone()))
        .collect();
    sub.hyps
        .retain(|h| super::scalar_logic(&h.term, &types, &mut 192));
    premises::select(&mut sub, 64, 56)?;
    lower::lower_with_notes(&sub).map(|v| v.0)
}
pub(in crate::native_proof) fn matrices(
    g: &Goal,
    defs: &DefinitionBodies,
) -> R<(Branches, Option<String>)> {
    if !matches!(g.claim, Term::Match(..)) || g.binders.len() > 256 || g.hyps.len() > 256 {
        return Err(NO.into());
    }
    let mut fuel = 65536;
    if !bounded(&g.claim, &mut fuel, 0) || !g.hyps.iter().all(|h| bounded(&h.term, &mut fuel, 0)) {
        return Err(NO.into());
    }
    if let Some(id) = super::joined_option(g) {
        let b = g.binders.iter().find(|b| b.bv.id == id).ok_or(NO)?;
        let Carrier::Option(c) = &b.carrier else {
            return Err(NO.into());
        };
        let mut aliases = BTreeSet::from([id]);
        for _ in 0..8 {
            let size = aliases.len();
            for h in &g.hyps {
                if let Term::Infix(Op::Eq, a, b) = &h.term {
                    if let (Term::Var(i), Term::Var(j)) = (a.as_ref(), b.as_ref()) {
                        if aliases.contains(i) || aliases.contains(j) {
                            aliases.insert(*i);
                            aliases.insert(*j);
                        }
                    }
                }
            }
            if aliases.len() == size {
                break;
            }
        }
        if aliases.len() > 24 {
            return Err(NO.into());
        }
        let mut outer_cases = vec![vec![]];
        let mut used = BTreeSet::new();
        if let Term::Match(_, arms) = &g.claim {
            for (_, body) in arms {
                super::walk(
                    body,
                    |t| {
                        if let Term::Var(i) = t {
                            used.insert(*i);
                        }
                    },
                    512,
                );
            }
        }
        for origin in g.binders.iter().filter(|v| used.contains(&v.bv.id)) {
            let constructors = match &origin.carrier {
                Carrier::Bool => vec![Term::BFalse, Term::BTrue],
                Carrier::Named { module, name } => {
                    let Some(vs) = defs.datatypes().variants(&origin.carrier) else {
                        continue;
                    };
                    if vs.is_empty() || vs.len() > 4 {
                        continue;
                    }
                    vs.iter()
                        .map(|v| Term::Ctor {
                            module: module.clone(),
                            ty: name.clone(),
                            variant: v.clone(),
                        })
                        .collect()
                }
                _ => continue,
            };
            if outer_cases.len() * constructors.len() > 6 {
                continue;
            }
            let mut choices = Vec::new();
            for row in outer_cases {
                for c in &constructors {
                    let mut facts = row.clone();
                    facts.push(ukehi::term::eq(origin.bv.var(), c.clone()));
                    choices.push(facts);
                }
            }
            outer_cases = choices;
        }
        let payload = ukehi::term::Bv::new("joined_payload");
        let mut all = Vec::new();
        for (fresh, value) in [
            (true, ukehi::term::app1("some", payload.var())),
            (false, Term::NoneLit((**c).clone())),
        ] {
            let mut sub = g.clone();
            if fresh {
                sub.binders.push(ukehi::GoalBinder {
                    bv: payload.clone(),
                    carrier: (**c).clone(),
                    source: "joined return payload".into(),
                });
            }
            let facts = aliases
                .iter()
                .filter(|id| {
                    g.binders
                        .iter()
                        .any(|v| v.bv.id == **id && v.carrier == b.carrier)
                })
                .map(|id| ukehi::term::eq(Term::Var(*id), value.clone()))
                .collect::<Vec<_>>();
            for more in &outer_cases {
                let mut branch = sub.clone();
                let mut context = facts.clone();
                context.extend_from_slice(more);
                cases::simplify(&mut branch, &context)?;
                defs.compute(&mut branch);
                cases::propagate_constructors(&mut branch)?;
                all.extend(decompose(&branch, defs)?.0);
                if all.len() > 2048 {
                    return Err(NO.into());
                }
            }
        }
        return Ok((all, None));
    }
    decompose(g, defs)
}
// Transport a positive pure predicate along equal integer arguments. Every
// differing argument is a separate original equality in the generated goal.
fn positive_application(g: &Goal, defs: &DefinitionBodies) -> Option<Vec<Term>> {
    let Term::App(f, args) = &g.claim else {
        return None;
    };
    let Term::SpecFn { module, name } = f.as_ref() else {
        return None;
    };
    let (params, _) = defs.datatypes().signature(module, name)?;
    if args.len() != params.len() || params.len() > 12 {
        return None;
    }
    g.hyps
        .iter()
        .filter_map(|h| {
            let Term::App(head, known) = &h.term else {
                return None;
            };
            if head != f || known.len() != args.len() {
                return None;
            }
            let mut checks = Vec::new();
            for ((a, b), ty) in args.iter().zip(known).zip(params) {
                if a != b {
                    if ty != &Carrier::Int || checks.len() >= 3 || !super::cells::same_sum(a, b) {
                        return None;
                    }
                    checks.push(ukehi::term::eq(a.clone(), b.clone()));
                }
            }
            Some(checks)
        })
        .min_by_key(Vec::len)
}

// For P ∧ Q, a proof of P followed by a proof of Q under P proves the
// conjunction. Keep scalar bounds from the already scheduled left conjunct
// when opening a pointwise contract on the right. Bounds retain every
// outer branch assumption, including the selected return constructor.
fn preceding_bounds(left: &Term, extra: &mut Vec<Hyp>) {
    let mut todo = vec![left];
    while let Some(t) = todo.pop() {
        if extra.len() >= 64 {
            break;
        }
        match t {
            Term::Infix(Op::And, a, b) => todo.extend([a.as_ref(), b.as_ref()]),
            Term::Infix(Op::Le | Op::Lt | Op::Ge | Op::Gt, ..)
                if !extra.iter().any(|h| &h.term == t) =>
            {
                extra.push(Hyp {
                    term: t.clone(),
                    origin: "preceding proved conjunct".into(),
                })
            }
            _ => {}
        }
    }
}
fn decompose(g: &Goal, defs: &DefinitionBodies) -> R<(Branches, Option<String>)> {
    decompose_join(g, defs, true)
}

fn decompose_join(g: &Goal, defs: &DefinitionBodies, split: bool) -> R<(Branches, Option<String>)> {
    let original = g;
    let mut g = g.clone();
    guards::simplify(&mut g);
    for _ in 0..2 {
        context::apply_implications(&mut g);
        cases::propagate_constructors(&mut g)?;
        context::simplify(&mut g)?;
    }
    if congruence::establish(&g) {
        return Ok((vec![vec![vec![-1]]], None));
    }
    if !matches!(g.claim, Term::Infix(Op::And | Op::Or, ..)) {
        return Err(NO.into());
    }
    let original_count = g.hyps.len();
    if split {
        // A conditional copy loop establishes its observations only on its
        // taken edge. Introduce the actual proposition and its negation.
        let guard = g.hyps.iter().find_map(|h| match &h.term {
            Term::Infix(Op::Imp, p, q) if matches!(q.as_ref(),Term::Forall(_,Carrier::Int,_))
                && matches!(p.as_ref(),Term::Infix(Op::Ne | Op::Eq,..))
                && g.hyps.iter().any(|h| matches!(&h.term,Term::Infix(Op::Imp,n,r)
                    if matches!(n.as_ref(),Term::Not(v) if v==p)
                    && matches!(r.as_ref(),Term::Infix(Op::Eq, a,b) if super::lists::int_list(a,&g,0) && super::lists::int_list(b,&g,0)))) =>
                Some((**p).clone()),
            _ => None,
        });
        if let Some(guard) = guard {
            let mut combined = Vec::new();
            for active in [guard.clone(), not(guard.clone())] {
                let mut branch = g.clone();
                for h in &mut branch.hyps {
                    if let Term::Infix(Op::Imp, p, q) = &h.term {
                        if p.as_ref() == &active {
                            h.term = (**q).clone();
                        }
                    }
                }
                branch.hyps.push(Hyp {
                    term: active,
                    origin: "conditional copy path".into(),
                });
                combined.extend(decompose_join(&branch, defs, false)?.0);
            }
            return Ok((combined, None));
        }
    }
    super::expose_premises(&mut g, defs);
    // A conjunct of an established positive definition is available even if
    // another conjunct is outside the arithmetic language (e.g. a forall).
    let mut pending: Vec<_> = g.hyps[original_count..].iter().map(|h| &h.term).collect();
    let mut parts = Vec::new();
    while let Some(t) = pending.pop() {
        if parts.len() + pending.len() >= 192 {
            break;
        }
        if let Term::Infix(Op::And, a, b) = t {
            pending.push(b);
            pending.push(a);
        } else {
            parts.push(Hyp {
                term: t.clone(),
                origin: "positive specification conjunct".into(),
            });
        }
    }
    g.hyps.extend(parts);
    let base_hyps = g.hyps.len();
    let mut todo = vec![(g.claim.clone(), 0, Vec::<Hyp>::new())];
    let mut rows = vec![];
    let mut remaining = 64;
    while let Some((mut c, d, mut extra)) = todo.pop() {
        g.hyps.truncate(base_hyps);
        g.hyps.extend_from_slice(&extra);
        if remaining == 0 || rows.len() > 1024 {
            return Err(NO.into());
        }
        remaining -= 1;
        if let Term::Infix(Op::And, a, b) = c {
            let mut right = extra.clone();
            if matches!(b.as_ref(), Term::Forall(..)) {
                preceding_bounds(&a, &mut right);
            }
            todo.push((*b, d, right));
            todo.push((*a, d, extra));
            continue;
        }
        if let Term::Not(p) = &c {
            match p.as_ref() {
                Term::Infix(Op::Or, a, b) => {
                    todo.push((not((**a).clone()), d, extra.clone()));
                    todo.push((not((**b).clone()), d, extra));
                    continue;
                }
                Term::Not(a) => {
                    todo.push(((**a).clone(), d, extra));
                    continue;
                }
                _ => {}
            }
        }
        if let Term::Infix(Op::Imp, a, b) = c {
            if *b == Term::False {
                todo.push((not(*a), d, extra));
            } else {
                extra.push(Hyp {
                    term: *a,
                    origin: "return condition".into(),
                });
                todo.push((*b, d, extra));
            }
            continue;
        }
        let mut pre = Vec::new();
        shorten(&mut c, &mut pre, &mut 512)?;
        for p in pre {
            let mut q = g.clone();
            q.claim = p;
            if congruence::ordered(&q) || integers::establish(&q, defs) {
                rows.push(vec![vec![-1]]);
            } else {
                rows.extend(super::case(&q, defs)?.0);
            }
        }
        rows.extend(super::transport::rewrite(&g, &mut c, defs)?);
        g.claim = c;
        if congruence::ordered(&g) || integers::establish(&g, defs) {
            rows.push(vec![vec![-1]]);
            continue;
        }
        if let Term::Infix(Op::Eq, a, b) = &g.claim {
            if super::lists::int_list(a, &g, 0) && super::lists::int_list(b, &g, 0) {
                if let Some(parts) = super::lists::subrange_parts(a, b) {
                    for p in parts {
                        todo.push((p, d, extra.clone()));
                    }
                    continue;
                }
                if matches!((a.as_ref(), b.as_ref()), (Term::Var(_), Term::Var(_))) {
                    // An unreachable error arm may assert an unchanged output
                    // despite a previous conditional mutation. Require an
                    // actual contradiction from the current branch premises.
                    let mut impossible = g.clone();
                    impossible.claim = Term::False;
                    rows.extend(scalar_rows(&impossible, defs)?);
                    continue;
                }
            }
        }
        if matches!(
            g.claim,
            Term::Infix(Op::Le | Op::Ge | Op::Lt | Op::Gt | Op::Eq, ..) | Term::Not(_)
        ) {
            let mut scalar = g.claim.clone();
            if restore(&g, &mut scalar, &mut 256)? {
                let mut reduced = g.clone();
                reduced.claim = scalar;
                if congruence::ordered(&reduced) || integers::establish(&reduced, defs) {
                    rows.push(vec![vec![-1]]);
                } else {
                    rows.extend(scalar_rows(&reduced, defs)?);
                }
                continue;
            }
        }
        if matches!(g.claim, Term::Forall(..)) {
            if let Ok((sub, _)) = super::read_chain::conditions(&g, defs) {
                rows.extend(scalar_rows(&sub, defs)?);
                continue;
            }
            if let Ok(checked) = observations::pointwise(&g, defs) {
                rows.extend(checked);
                continue;
            }
        }
        if let Some(conditions) = positive_application(&g, defs) {
            for p in conditions {
                let mut sub = g.clone();
                sub.claim = p;
                if congruence::ordered(&sub) {
                    rows.push(vec![vec![-1]]);
                } else {
                    rows.extend(scalar_rows(&sub, defs)?);
                }
            }
            continue;
        }
        if let Some(checks) = super::field::preserve(&g, defs) {
            rows.extend(checks?);
            continue;
        }
        if matches!(g.claim, Term::Infix(Op::Le | Op::Ge | Op::Lt | Op::Gt, ..)) {
            rows.extend(scalar_rows(&g, defs)?);
            continue;
        }
        if d < 5 {
            if let Some(body) = defs.unfold_head(&g.claim)? {
                todo.push((body, d + 1, extra));
                continue;
            }
            if let Some(body) = super::encoding::chain::sufficient(&g, &g.claim, defs) {
                todo.push((body, d + 1, extra));
                continue;
            }
            let mut expanded = g.claim.clone();
            observations::expand(&mut expanded, defs, &mut 768)?;
            if expanded != g.claim {
                todo.push((expanded, d + 1, extra));
                continue;
            }
        }
        if matches!(g.claim, Term::Forall(..)) {
            rows.extend(observations::shift(g.clone(), defs)?);
        } else if let Some(r) = alternatives(&g, original, defs) {
            rows.extend(r?);
        } else if matches!(g.claim, Term::Infix(Op::Or, ..)) {
            rows.extend(scalar_rows(&g, defs)?);
        } else {
            rows.extend(observations::leaf(g.clone(), defs)?);
        }
    }
    Ok((rows, None))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native_proof::{kernel, search};
    use ukehi::term::{and, eq, imp, le, seq_get, Bv};
    use ukehi::GoalBinder;
    #[test]
    fn guarded_flag_alternatives_include_the_gaps_and_both_integer_tails() {
        let data = Bv::new("bytes");
        let x = seq_get(data.var(), int(0));
        let y = seq_get(data.var(), int(1));
        let wanted = infix(
            Op::Or,
            and(eq(x.clone(), int(0)), eq(y.clone(), int(2))),
            and(eq(x.clone(), int(1)), eq(y.clone(), int(0))),
        );
        for (cap, first, claim) in [(1, 2, true), (2, 2, false), (1, 1, false)] {
            let g = Goal {
                binders: vec![GoalBinder {
                    bv: data.clone(),
                    carrier: Carrier::List(Box::new(Carrier::Int)),
                    source: String::new(),
                }],
                hyps: vec![
                    le(int(0), x.clone()),
                    le(x.clone(), int(cap)),
                    imp(eq(x.clone(), int(0)), eq(y.clone(), int(first))),
                    imp(eq(x.clone(), int(1)), eq(y.clone(), int(0))),
                ]
                .into_iter()
                .map(|term| Hyp {
                    term,
                    origin: String::new(),
                })
                .collect(),
                claim: wanted.clone(),
            };
            let rs = alternatives(&g, &g, &DefinitionBodies::default()).unwrap();
            let ok = rs.as_ref().is_ok_and(|v| {
                v.iter()
                    .all(|r| search::refute(r).is_some_and(|w| kernel::check(r, &w).unwrap()))
            });
            assert_eq!(ok, claim, "{rs:?}");
        }
    }
    #[test]
    fn unreachable_failure_cannot_claim_an_unchanged_list_on_a_feasible_path() {
        let before = Bv::new("before");
        let after = Bv::new("after");
        let end = Bv::new("end");
        let limit = Bv::new("limit");
        for (failed, expected) in [(Op::Gt, true), (Op::Ge, false)] {
            let goal = Goal {
                binders: [
                    (&before, Carrier::List(Box::new(Carrier::Int))),
                    (&after, Carrier::List(Box::new(Carrier::Int))),
                    (&end, Carrier::Int),
                    (&limit, Carrier::Int),
                ]
                .into_iter()
                .map(|(b, carrier)| GoalBinder {
                    bv: b.clone(),
                    carrier,
                    source: String::new(),
                })
                .collect(),
                hyps: [
                    le(end.var(), limit.var()),
                    infix(failed, end.var(), limit.var()),
                ]
                .into_iter()
                .map(|term| Hyp {
                    term,
                    origin: String::new(),
                })
                .collect(),
                claim: and(eq(after.var(), before.var()), le(end.var(), limit.var())),
            };
            let result = decompose(&goal, &DefinitionBodies::default());
            let accepted = result.as_ref().is_ok_and(|(rs, _)| {
                rs.iter()
                    .all(|r| search::refute(r).is_some_and(|w| kernel::check(r, &w).unwrap()))
            });
            assert_eq!(accepted, expected, "{failed:?}: {result:?}");
        }
    }
}
