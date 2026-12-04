//! Use a bounded set of whole frame invariants at the indices found in the
//! conclusion. Scalar context is kept separately so a large collection of
//! unrelated quantified range facts cannot displace the pointwise invariant.
mod atoms;
mod cells;
pub(super) mod counterexample;
mod field;
pub(super) mod transport;
pub(super) mod accepted;
mod encoding;
mod footprints;
mod guards;
mod joins;
mod lists;
pub(super) mod observations;
pub(super) mod packed;
pub(super) mod read_chain;
mod returns;
pub(super) mod recurrence;
use super::{
    closed, conditionals, context, instantiate, lower, premises, quantifiers, reads, records,
};
pub(super) use joins::joined_option;
/// Project forced Boolean SSA guards before a caller eliminates its original assignments.
pub(super) fn simplify_guards(g: &mut ukehi::Goal) {
    guards::simplify(g);
}

use lists::{int_list, subrange_parts};
use returns::{negative_return, selected_some};
use std::collections::{BTreeMap, BTreeSet, HashSet};
use ukehi::term::{not, Bid, Carrier, Op, Term};
use ukehi::{DefinitionBodies, Goal, Hyp};

type R<T> = Result<T, String>;

fn app<'a>(t: &'a Term, n: &str) -> Option<&'a [Term]> {
    match t {
        Term::App(f, xs) if matches!(f.as_ref(),Term::Const(s) if *s==n) => Some(xs),
        _ => None,
    }
}

fn remove_decide(t: &Term) -> Option<Term> {
    match t {
        Term::Infix(Op::Eq, a, b) => {
            for (call, value) in [(a, b), (b, a)] {
                if let (Some([p]), Term::BTrue | Term::BFalse) = (
                    app(call, "decide").or_else(|| app(call, "Makoto.toBool")),
                    value.as_ref(),
                ) {
                    return Some(if matches!(value.as_ref(), Term::BTrue) {
                        p.clone()
                    } else {
                        not(p.clone())
                    });
                }
            }
            None
        }
        _ => None,
    }
}

fn scalar(t: &Term, types: &BTreeMap<Bid, Carrier>, left: &mut usize) -> bool {
    if *left == 0 {
        return false;
    }
    *left -= 1;
    let mut rec = |x: &Term| scalar(x, types, left);
    match t {
        Term::Int(_) | Term::True | Term::False => true,
        Term::Var(id) => matches!(types.get(id), Some(Carrier::Int | Carrier::Prop)),
        Term::Neg(x) | Term::Not(x) => rec(x),
        Term::Infix(
            Op::Add | Op::Sub | Op::Mul | Op::Lt | Op::Le | Op::Gt | Op::Ge | Op::Eq | Op::Ne,
            a,
            b,
        ) => rec(a) && rec(b),
        Term::App(..) => {
            matches!(app(t,"Makoto.Seq.len"),Some([Term::Var(i)]) if matches!(types.get(i),Some(Carrier::List(_))))
        }
        _ => false,
    }
}

fn scalar_logic(t: &Term, types: &BTreeMap<Bid, Carrier>, left: &mut usize) -> bool {
    if *left == 0 {
        return false;
    }
    *left -= 1;
    match t {
        Term::BTrue | Term::BFalse | Term::True | Term::False => true,
        Term::Var(i) if matches!(types.get(i), Some(Carrier::Bool | Carrier::Prop)) => true,
        Term::Infix(Op::Eq | Op::Ne | Op::Iff | Op::And | Op::Or | Op::Imp, a, b) => {
            scalar_logic(a, types, left) && scalar_logic(b, types, left)
        }
        Term::Not(x) | Term::BNot(x) => scalar_logic(x, types, left),
        _ => {
            if let Some([p]) = app(t, "decide").or_else(|| app(t, "Makoto.toBool")) {
                scalar_logic(p, types, left)
            } else {
                scalar(t, types, left)
            }
        }
    }
}

struct Interests {
    seqs: BTreeSet<Bid>,
    calls: BTreeSet<(String, String)>,
    indices: Vec<Term>,
    atoms: HashSet<Term>,
    equal: Option<(Term, Term)>,
    stores: HashSet<Term>,
    prior_calls: HashSet<Term>,
}

fn walk<'a>(t: &'a Term, mut f: impl FnMut(&'a Term), limit: usize) -> bool {
    let mut todo = vec![t];
    let mut left = limit;
    while let Some(t) = todo.pop() {
        if left == 0 {
            return false;
        }
        left -= 1;
        f(t);
        match t {
            Term::Infix(_, a, b) => {
                todo.push(b);
                todo.push(a);
            }
            Term::Neg(x) | Term::Not(x) | Term::BNot(x) | Term::Proj(x, _) => todo.push(x),
            Term::StructLit(_, xs) => todo.extend(xs.iter().rev().map(|(_, x)| x)),
            Term::StructUpdate(a, _, b) => {
                todo.push(b);
                todo.push(a);
            }
            Term::App(f, xs) => {
                todo.extend(xs.iter().rev());
                todo.push(f);
            }
            Term::Ite(c, a, b) | Term::CIte(_, c, a, b) => {
                todo.push(b);
                todo.push(a);
                todo.push(c);
            }
            _ => {}
        }
    }
    true
}
// Bound the unmodified source before cloning premises, including bodies in
// local scopes that the observation collector deliberately skips.
fn bounded(t: &Term, fuel: &mut usize, depth: usize) -> bool {
    if *fuel == 0 || depth > 192 {
        return false;
    }
    *fuel -= 1;
    let mut child = |x: &Term| bounded(x, fuel, depth + 1);
    match t {
        Term::Forall(_, _, a)
        | Term::Exists(_, _, a)
        | Term::Not(a)
        | Term::Neg(a)
        | Term::BNot(a)
        | Term::Proj(a, _) => child(a),
        Term::Infix(_, a, b) | Term::Let(_, _, a, b) | Term::StructUpdate(a, _, b) => {
            child(a) && child(b)
        }
        Term::App(f, xs) => child(f) && xs.iter().all(child),
        Term::Ite(c, a, b)
        | Term::CIte(_, c, a, b)
        | Term::Dite(_, c, a, b)
        | Term::CDite(_, _, c, a, b) => child(c) && child(a) && child(b),
        Term::Match(v, arms) => child(v) && arms.iter().all(|(_, x)| child(x)),
        Term::StructLit(_, fields) => fields.iter().all(|(_, x)| child(x)),
        Term::ListLit(_, xs) => xs.iter().all(child),
        _ => true,
    }
}
fn frame_key(t: &Term) -> Term {
    if let Some([list, i]) = app(t, "Makoto.Seq.get") {
        let mut base = list;
        while let Some([old, _, _]) = app(base, "Makoto.Seq.update") {
            base = old;
        }
        return ukehi::term::seq_get(base.clone(), i.clone());
    }
    t.clone()
}
fn scan(term: &Term, types: &BTreeMap<Bid, Carrier>) -> Interests {
    let mut seen = Interests {
        seqs: BTreeSet::new(),
        calls: BTreeSet::new(),
        indices: Vec::new(),
        atoms: HashSet::new(),
        stores: HashSet::new(),
        prior_calls: HashSet::new(),
        equal: match term {
            Term::Infix(Op::Eq, a, b) => Some((frame_key(a), frame_key(b))),
            _ => None,
        },
    };
    let mut candidates = Vec::new();
    walk(
        term,
        |t| {
            if let Some([_, _, v]) = app(t, "Makoto.Seq.update") {
                seen.stores.insert(v.clone());
            }
            if let Some([s, i]) = app(t, "Makoto.Seq.get") {
                seen.atoms.insert(t.clone());
                walk(
                    s,
                    |v| {
                        if let Term::Var(b) = v {
                            if matches!(types.get(b), Some(Carrier::List(_))) {
                                seen.seqs.insert(*b);
                            }
                        }
                    },
                    256,
                );
                if scalar(i, types, &mut 32) {
                    candidates.push(i.clone());
                }
            }
            if let Term::App(f, args) = t {
                if let Term::SpecFn { module, name } = f.as_ref() {
                    for (i, arg) in args.iter().enumerate() {
                        if let Some([old, _, _]) = app(arg, "Makoto.Seq.update") {
                            let mut before = args.clone();
                            before[i] = old.clone();
                            seen.prior_calls.insert(Term::App(f.clone(), before));
                        }
                    }
                    seen.calls.insert((module.clone(), name.clone()));
                    seen.atoms.insert(t.clone());
                }
            }
        },
        2048,
    );
    walk(
        term,
        |t| {
            if let Term::Var(b) = t {
                if types.get(b) == Some(&Carrier::Int) {
                    candidates.push(t.clone());
                }
            }
        },
        2048,
    );
    for v in candidates {
        if !seen.indices.contains(&v) && seen.indices.len() < 10 {
            seen.indices.push(v);
        }
    }
    seen
}

fn score(term: &Term, claim: &Interests) -> usize {
    let mut score = 0;
    if let Term::Infix(Op::Eq, a, b) = term {
        if claim.stores.contains(a.as_ref()) || claim.stores.contains(b.as_ref()) {
            score += 512;
        }
    }
    if let (Some((x, y)), Term::Infix(Op::Eq, a, b)) = (&claim.equal, conclusion(term)) {
        let a = frame_key(a);
        let b = frame_key(b);
        if (&a == x && &b == y) || (&a == y && &b == x) {
            score += 2048
        }
    }
    walk(
        term,
        |t| {
            if let Some([s, _]) = app(t, "Makoto.Seq.get") {
                if matches!(s,Term::Var(b) if claim.seqs.contains(b)) {
                    score += 1
                }
                if claim.atoms.contains(t) {
                    score += 8;
                }
            }
            if let Term::App(f, _) = t {
                if let Term::SpecFn { module, name } = f.as_ref() {
                    if claim.prior_calls.contains(t) {
                        score += 4096;
                    }
                    if claim.calls.contains(&(module.clone(), name.clone())) {
                        score += 2;
                    }
                    if claim.atoms.contains(t) {
                        score += 8;
                    }
                }
            }
        },
        1024,
    );
    score
}

// Collect affine constants and identical atoms in their first-occurrence
// order. Every coefficient operation is checked before applying the identity.
fn affine(t: &Term) -> Option<Term> {
    use ukehi::term::{infix, int};
    fn parse(
        t: &Term,
        sign: i128,
        atoms: &mut Vec<(Term, i128)>,
        c: &mut i128,
        left: &mut usize,
    ) -> Option<()> {
        *left = left.checked_sub(1)?;
        match t {
            Term::Int(i) => *c = c.checked_add(sign.checked_mul(i128::try_from(i).ok()?)?)?,
            Term::Infix(Op::Add | Op::Sub, a, b) => {
                parse(a, sign, atoms, c, left)?;
                let rhs = if matches!(t, Term::Infix(Op::Sub, _, _)) {
                    sign.checked_neg()?
                } else {
                    sign
                };
                parse(b, rhs, atoms, c, left)?;
            }
            Term::Neg(x) => parse(x, sign.checked_neg()?, atoms, c, left)?,
            _ if matches!(t, Term::Var(_))
                || matches!(app(t, "Makoto.Seq.len"), Some([Term::Var(_)])) =>
            {
                if let Some((_, n)) = atoms.iter_mut().find(|(x, _)| x == t) {
                    *n = n.checked_add(sign)?
                } else {
                    atoms.push((t.clone(), sign))
                }
            }
            _ => return None,
        }
        Some(())
    }
    if !matches!(t, Term::Infix(Op::Add | Op::Sub, _, _) | Term::Neg(_)) {
        return None;
    }
    let mut atoms = Vec::new();
    let mut c = 0;
    parse(t, 1, &mut atoms, &mut c, &mut 48)?;
    let mut result = None;
    for (atom, n) in atoms {
        if n == 0 {
            continue;
        }
        let term = match n {
            1 => atom,
            -1 => Term::Neg(Box::new(atom)),
            _ => infix(Op::Mul, int(n), atom),
        };
        result = Some(if let Some(v) = result {
            infix(Op::Add, v, term)
        } else {
            term
        });
    }
    Some(match (result, c) {
        (None, n) => int(n),
        (Some(v), 0) => v,
        (Some(v), n) => infix(Op::Add, v, int(n)),
    })
}

// Length is invariant even if a point update is out of range. Propagate
// it through every scoped occurrence before choosing scalar premises.
fn lengths(t: &mut Term, fuel: &mut usize, d: usize) -> R<()> {
    if *fuel == 0 || d > 192 {
        return Err("native proof limit: frame traversal".into());
    }
    *fuel -= 1;
    let mut child = |x: &mut Term| lengths(x, fuel, d + 1);
    match t {
        Term::Infix(_, a, b) => {
            child(a)?;
            child(b)?;
        }
        Term::Neg(x)
        | Term::Not(x)
        | Term::BNot(x)
        | Term::Forall(_, _, x)
        | Term::Exists(_, _, x) => child(x)?,
        Term::App(_, xs) => {
            for x in xs.iter_mut() {
                child(x)?;
            }
            if let Term::App(f, xs) = t {
                if matches!(f.as_ref(), Term::Const("Makoto.Seq.len")) {
                    if let [s] = xs.as_mut_slice() {
                        while let Term::App(h, inner) = s {
                            if !matches!(h.as_ref(), Term::Const("Makoto.Seq.update"))
                                || inner.len() != 3
                            {
                                break;
                            }
                            *s = std::mem::replace(&mut inner[0], Term::Unit);
                        }
                        if let Term::ListLit(_, xs) = s {
                            *t = ukehi::term::int(xs.len());
                        } else if let Some([Term::Nat(n), _]) = app(s, "List.replicate") {
                            *t = Term::Int(n.clone());
                        }
                    }
                }
            }
        }
        _ => {}
    }
    if let Some([list, Term::Int(zero), end]) = app(t, "Makoto.Seq.subrange") {
        if *zero == 0.into() && matches!(app(end,"Makoto.Seq.len"),Some([base]) if base==list) {
            *t = list.clone();
        }
    }
    if let Term::Infix(Op::Sub, sum, offset) = t {
        if let Term::Infix(Op::Add, a, b) = sum.as_ref() {
            if b == offset {
                *t = (**a).clone();
            } else if a == offset {
                *t = (**b).clone();
            }
        }
    }
    if let Some(v) = affine(t) {
        *t = v;
    }
    Ok(())
}

fn conclusion(mut t: &Term) -> &Term {
    while let Term::Infix(Op::Imp, _, body) = t {
        t = body;
    }
    t
}

// A point write outside a half-open subrange does not change the argument
// passed to a pure specification function, including for clipped ranges.
fn sliced_calls(t: &Term, defs: &DefinitionBodies, out: &mut Vec<Hyp>) {
    walk(
        t,
        |n| {
            if out.len() >= 8 {
                return;
            }
            let Term::App(head, args) = n else { return };
            let Term::SpecFn { module, name } = head.as_ref() else {
                return;
            };
            let Some((params, c)) = defs.datatypes().signature(module, name) else {
                return;
            };
            if args.len() != params.len() || !walk(n, |_| {}, 192) {
                return;
            }
            for (j, arg) in args.iter().enumerate() {
                let Some([list, a, b]) = app(arg, "Makoto.Seq.subrange") else {
                    continue;
                };
                let Some([base, i, _]) = app(list, "Makoto.Seq.update") else {
                    continue;
                };
                let guard = ukehi::term::infix(
                    Op::Or,
                    ukehi::term::lt(i.clone(), a.clone()),
                    ukehi::term::le(b.clone(), i.clone()),
                );
                let mut other = args.clone();
                other[j] = ukehi::term::app(
                    Term::Const("Makoto.Seq.subrange"),
                    vec![base.clone(), a.clone(), b.clone()],
                );
                let other = Term::App(head.clone(), other);
                let relation = ukehi::term::infix(
                    if *c == Carrier::Prop { Op::Iff } else { Op::Eq },
                    n.clone(),
                    other,
                );
                let fact = ukehi::term::imp(guard, relation);
                if !out.iter().any(|h| h.term == fact) {
                    out.push(Hyp {
                        term: fact,
                        origin: "unchanged specification subrange argument".into(),
                    });
                }
                if out.len() >= 8 {
                    break;
                }
            }
        },
        2048,
    );
}

// Expose positive verifier-generated conjunctions and universals, including
// short predicate wrappers. Earlier opaque applications remain as premises.
fn predicate_body(t: &Term, defs: &DefinitionBodies) -> Option<Term> {
    let mut body = defs.unfold_head(t).ok()??;
    for _ in 0..3 {
        if matches!(body, Term::Infix(Op::And, _, _) | Term::Forall(..)) {
            return Some(body);
        }
        body = defs.unfold_head(&body).ok()??;
    }
    None
}
fn expose_premises(g: &mut Goal, defs: &DefinitionBodies) -> bool {
    if g.hyps.len() > 1024 {
        return false;
    }
    let mut more = Vec::new();
    let mut known = HashSet::new();
    for h in &g.hyps {
        if let Some(body) = predicate_body(&h.term, defs) {
            if known.insert(body.clone()) {
                more.push(Hyp {
                    term: body,
                    origin: "positive specification definition".into(),
                });
            }
            if more.len() >= 16 {
                break;
            }
        }
    }
    let changed = !more.is_empty();
    g.hyps.extend(more);
    changed
}

pub(super) fn matrices(
    goal: &Goal,
    defs: &DefinitionBodies,
) -> R<(super::Branches, Option<String>)> {
    use ukehi::term::{and, eq, imp, int, le, lt, seq_get, seq_len, Bv};
    let mut fuel = 131072;
    if goal.hyps.len() > 4096
        || goal.binders.len() > 4096
        || !bounded(&goal.claim, &mut fuel, 0)
        || !goal.hyps.iter().all(|h| bounded(&h.term, &mut fuel, 0))
    {
        return Err("native proof limit: frame context".into());
    }
    let selected = selected_some(goal);
    let mut reads = false;
    let mut has_call = false;
    let mut projected = false;
    walk(
        &goal.claim,
        |t| {
            projected |= matches!(t,Term::Proj(_,f) if f.starts_with("f_"));
            reads |= app(t, "Makoto.Seq.get").is_some();
            has_call |= matches!(t,Term::App(f,_) if matches!(f.as_ref(),Term::SpecFn{..}));
        },
        1024,
    );
    let predicate =
        encoding::sufficient(goal, &goal.claim, defs)
        .or_else(|| encoding::chain::sufficient(goal, &goal.claim, defs))
        .or_else(|| predicate_body(&goal.claim, defs));
    let whole_lists =
        matches!(&goal.claim,Term::Infix(Op::Eq,a,b) if int_list(a,goal,0)&&int_list(b,goal,0));
    let split = selected.is_some()
        || predicate.is_some()
        || whole_lists
        || ((reads || has_call || projected) && matches!(goal.claim, Term::Infix(Op::And, _, _)))
        || (projected && matches!(goal.claim, Term::Infix(Op::Or, _, _)));
    if !split {
        return case(goal, defs);
    }
    let mut opened = quantifiers::open_frames(selected.as_ref().unwrap_or(goal))?;
    if let Some(t) = predicate {
        opened.claim = t;
    }
    guards::simplify(&mut opened);
    context::simplify(&mut opened)?;
    if projected {
        if opened.hyps.len() <= 128
            && opened
                .hyps
                .iter()
                .any(|h| matches!(&h.term, Term::Match(..)))
        {
            // All hypotheses are in the same outer scope. Let the option
            // pass see the known constructor before processing its contract.
            opened.hyps.sort_by_key(|h|!matches!(&h.term,Term::Infix(Op::Eq,a,b) if [a,b].iter().any(|t|app(t,"some").is_some() || matches!(t.as_ref(),Term::NoneLit(_)))));
            super::options::simplify(&mut opened)?;
            context::simplify(&mut opened)?;
        }
        records::frame_fields(&mut opened, defs)?;
        closed::simplify(&mut opened)?;
        conditionals::normalize(&mut opened)?;
        context::simplify(&mut opened)?;
    }
    // Normalize equivalent slice endpoints before opening their pointwise proof.
    let mut budget = 131072;
    for h in &mut opened.hyps {
        lengths(&mut h.term, &mut budget, 0)?;
    }
    lengths(&mut opened.claim, &mut budget, 0)?;
    let mut pending = vec![(opened.claim.clone(), true, true)];
    let mut leaves = Vec::new();
    while let Some((t, unfold, ext)) = pending.pop() {
        if pending.len() + leaves.len() > 32 {
            return Err("native proof limit: frame components".into());
        }
        match t {
            Term::True => leaves.push(Term::True),
            Term::Infix(Op::Imp, a, b) if *a == Term::True => pending.push((*b, unfold, ext)),
            Term::Infix(Op::Imp, a, _) if *a == Term::False => leaves.push(Term::True),
            Term::Infix(Op::And, a, b) => {
                pending.push((*b, unfold, ext));
                pending.push((*a, unfold, ext));
            }
            Term::Infix(Op::Eq, a, b)
                if ext && int_list(&a, &opened, 0) && int_list(&b, &opened, 0) =>
            {
                let known = opened.hyps.iter().any(|h| match &h.term {
                    Term::Infix(Op::Eq, x, y) => (x == &a && y == &b) || (x == &b && y == &a),
                    _ => false,
                });
                if a == b || known {
                    leaves.push(Term::True);
                    continue;
                }
                if let Some(v) = subrange_parts(&a, &b) {
                    pending.extend(v.into_iter().rev().map(|t| (t, false, false)));
                    continue;
                }
                let i = Bv::new("pointwise");
                let n = seq_len((*a).clone());
                let all = Term::Forall(
                    i.clone(),
                    Carrier::Int,
                    Box::new(imp(
                        and(le(int(0), i.var()), lt(i.var(), n.clone())),
                        eq(seq_get(*a, i.var()), seq_get((*b).clone(), i.var())),
                    )),
                );
                pending.push((all, false, false));
                pending.push((eq(n, seq_len(*b)), false, false));
            }
            _ => {
                if let Some(conditions) = encoding::chain::sufficient(&opened, &t, defs) {
                    pending.push((conditions, false, false));
                    continue;
                }
                if unfold {
                    if let Some(conditions) = encoding::sufficient(&opened, &t, defs) {
                        pending.push((conditions, false, false));
                        continue;
                    }
                }
                let writing = matches!(&t,Term::App(f,args) if matches!(f.as_ref(),Term::SpecFn {..}) && args.iter().any(|a|app(a,"Makoto.Seq.update").is_some()));
                if unfold && !writing {
                    if let Some(body) = predicate_body(&t, defs) {
                        pending.push((body, false, ext));
                        continue;
                    }
                }
                leaves.push(t);
            }
        }
    }
    let mut branches = Vec::new();
    let mut note = None;
    for t in leaves {
        opened.claim = t;
        if super::congruence::establish(&opened) {
            branches.push(vec![vec![-1]]);
        } else {
            let (b, n) = case(&opened, defs)?;
            branches.extend(b);
            if note.is_none() {
                note = n;
            }
        }
        if branches.len() > 1024 {
            return Err("native proof limit: frame components".into());
        }
    }
    Ok((branches, note))
}

fn case(goal: &Goal, defs: &DefinitionBodies) -> R<(super::Branches, Option<String>)> {
    if goal.hyps.len() > 4096 {
        return Err("native proof limit: frame context".into());
    }
    let mut g = quantifiers::open_frames(goal)?;
    let negative = negative_return(&mut g, defs)?;
    guards::simplify(&mut g);
    context::simplify(&mut g)?;
    if expose_premises(&mut g, defs) {
        context::simplify(&mut g)?;
    }
    let mut traversal = 131072;
    lengths(&mut g.claim, &mut traversal, 0)?;
    for premise in &mut g.hyps {
        lengths(&mut premise.term, &mut traversal, 0)?;
    }
    let types: BTreeMap<_, _> = g
        .binders
        .iter()
        .map(|b| (b.bv.id, b.carrier.clone()))
        .collect();
    let outer: BTreeSet<_> = types.keys().copied().collect();
    let known_ranges: Vec<_> = g
        .hyps
        .iter()
        .filter_map(|h| ukehi::element_range(&h.term))
        .filter(|(s, _, _)| matches!(s,Term::Var(b) if outer.contains(b)))
        .take(128)
        .map(|(s, lo, hi)| (s.clone(), lo, hi))
        .collect();
    let mut interests = scan(&g.claim, &types);
    if negative.is_some() {
        // A mismatching concrete byte is a candidate witness for a universal
        // contract or whole-list equality in the counterexample assumption.
        for h in g.hyps.iter().rev() {
            let t = remove_decide(&h.term).unwrap_or_else(|| h.term.clone());
            if matches!(&t, Term::Infix(Op::Ne, _, _) | Term::Not(_)) {
                let q = scan(&t, &types);
                if !q.atoms.is_empty() {
                    interests = q;
                    break;
                }
            }
        }
    }
    let mut kept = Vec::new();
    let mut framed = Vec::new();
    let mut assignments = BTreeMap::new();
    let mut known = HashSet::new();
    let mut fuel = 65536;
    for h in std::mem::take(&mut g.hyps) {
        let decided = remove_decide(&h.term);
        let boolean_test = decided.is_some();
        let mut t = decided.unwrap_or(h.term);
        if let Term::Not(inner) = &mut t {
            if let Term::Infix(op @ (Op::Eq | Op::Ne), _, _) = inner.as_mut() {
                *op = if *op == Op::Eq { Op::Ne } else { Op::Eq };
                t = std::mem::replace(inner.as_mut(), Term::True);
            }
        }
        if let Term::Infix(Op::Eq, a, b) = &t {
            if let Term::Var(id) = a.as_ref() {
                if !scalar(b, &types, &mut 80) {
                    assignments.entry(*id).or_insert_with(|| t.clone());
                }
            }
        }
        if !known.insert(t.clone()) {
            continue;
        }
        if scalar(&t, &types, &mut 80)
            || (negative.is_some()
                && interests.atoms.is_empty()
                && scalar_logic(&t, &types, &mut 80))
        {
            kept.push(Hyp {
                term: t,
                origin: h.origin,
            });
            continue;
        }
        if let Term::Forall(b, Carrier::Int, body) = &t {
            if outer.contains(&b.id) || score(body, &interests) == 0 {
                continue;
            }
            for idx in &interests.indices {
                if let Some(t) = instantiate::instance(body, &[(b.id, idx)], &outer, 0, &mut fuel)?
                {
                    let mut weight = score(&t, &interests);
                    if matches!(conclusion(&t), Term::Infix(Op::Eq | Op::Iff, _, _)) {
                        weight *= 4;
                    }
                    if weight > 0 && known.insert(t.clone()) {
                        framed.push((weight, t));
                    }
                }
            }
        } else {
            if let Term::Infix(Op::Eq, a, b) = &t {
                if [a,b].iter().any(|s|matches!(s.as_ref(),Term::Var(i) if interests.seqs.contains(i)&&matches!(types.get(i),Some(Carrier::List(c)) if **c==Carrier::Int))) {
                    for idx in interests.indices.iter().take(4) {
                        let observation=ukehi::term::eq(ukehi::term::seq_get((**a).clone(),idx.clone()),ukehi::term::seq_get((**b).clone(),idx.clone()));
                        let w=score(&observation,&interests);
                        if w>0 && known.insert(observation.clone()) {framed.push((4*w,observation));}
                    }
                }
            }
            let mut weight = score(&t, &interests);
            if weight > 0 && boolean_test {
                weight += 1024;
            }
            if weight > 0
                && matches!(
                    t,
                    Term::Infix(Op::Eq | Op::Ne | Op::Iff, _, _) | Term::Not(_) | Term::App(..)
                )
            {
                framed.push((weight, t));
            }
        }
    }
    // Stable order breaks ties using original premise/candidate order.
    framed.sort_by_key(|(w, _)| std::cmp::Reverse(*w));
    if framed.first().is_some_and(|(n, _)| *n >= 2048) {
        framed.retain(|(n, _)| *n >= 512);
        framed.truncate(4);
    } else {
        framed.truncate(6);
    }
    let mut pending = Vec::new();
    let mut seen = BTreeSet::new();
    for t in std::iter::once(&g.claim).chain(framed.iter().map(|(_, t)| t)) {
        walk(
            t,
            |node| {
                if let Term::Var(id) = node {
                    if seen.insert(*id) {
                        pending.push(*id);
                    }
                }
            },
            2048,
        );
    }
    let mut added = 0;
    while let Some(id) = pending.pop() {
        if added >= 12 {
            break;
        }
        if let Some(t) = assignments.get(&id) {
            if !framed.iter().any(|(_, v)| v == t) {
                framed.push((0, t.clone()));
                added += 1;
                walk(
                    t,
                    |node| {
                        if let Term::Var(id) = node {
                            if seen.insert(*id) {
                                pending.push(*id);
                            }
                        }
                    },
                    256,
                );
            }
        }
    }
    let mut inspect = g.clone();
    // Include the chosen frame guards in scalar dependency selection. The
    // original conclusion is restored unchanged before these facts are used.
    let mut terms: Vec<_> = framed.iter().map(|(_, t)| t.clone()).collect();
    terms.push(g.claim.clone());
    if let Some(p) = negative {
        terms.push(p);
    }
    inspect.claim = ukehi::term::conj(terms);
    inspect.hyps = kept;
    let scalar_limit = if interests.atoms.is_empty() { 64 } else { 40 };
    premises::select(&mut inspect, scalar_limit, scalar_limit)?;
    g.hyps = inspect.hyps;
    g.hyps.extend(framed.into_iter().map(|(_, term)| Hyp {
        term,
        origin: "observed frame premise".into(),
    }));
    let mut retained = Vec::new();
    sliced_calls(&g.claim, defs, &mut retained);
    for h in &g.hyps {
        sliced_calls(&h.term, defs, &mut retained);
    }
    let mut attempts = 24;
    footprints::add(&g.claim, defs, &known_ranges, &mut retained, &mut attempts);
    for h in &g.hyps {
        footprints::add(&h.term, defs, &known_ranges, &mut retained, &mut attempts);
    }
    g.hyps.extend(retained);
    records::normalize(&mut g, defs)?;
    closed::simplify(&mut g)?;
    atoms::normalize(&mut g)?;
    reads::frame_observations(&mut g)?;
    conditionals::normalize(&mut g)?;
    lower::lower_with_notes(&g)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ukehi::term::{and, app, eq, imp, int, le, lt, seq_get, seq_len, Bv};
    #[test]
    fn slice_endpoint_cancellation_preserves_independently_bound_sizes() {
        let first = Bv::new("size");
        let second = Bv::new("size");
        let width = Term::Ite(Box::new(Term::True), Box::new(int(8)), Box::new(int(1)));
        let sum = ukehi::term::infix(Op::Add, width.clone(), first.var());
        for (offset, expected) in [(first.var(), true), (second.var(), false)] {
            let mut endpoint = ukehi::term::infix(Op::Sub, sum.clone(), offset);
            lengths(&mut endpoint, &mut 128, 0).unwrap();
            assert_eq!(endpoint == width, expected);
        }
    }

    #[test]
    fn a_failed_return_leaves_a_false_negative_contract_open() {
        use makoto_validate::build::{s_gt, s_int, ProgramBuilder, SpecFnBuilder};
        let mut p = ProgramBuilder::new("fr");
        let mut f = SpecFnBuilder::new("fr", "positive", makoto_core::Ty::Bool);
        let x = f.param("x", makoto_core::Ty::MathInt);
        let body = s_gt(f.var(x), s_int(0));
        p.add_spec_fn(f.finish(None, body));
        let defs = DefinitionBodies::from_program(&p.finish()).unwrap();
        let o = Bv::new("v");
        let n = Bv::new("v");
        let vars = [
            (&o, Carrier::Option(Box::new(Carrier::Int))),
            (&n, Carrier::Int),
        ];
        let predicate = app(
            Term::SpecFn {
                module: "fr".into(),
                name: "positive".into(),
            },
            vec![n.var()],
        );
        let claim = Term::Match(
            Box::new(o.var()),
            vec![
                (ukehi::term::Pat::Some(None), Term::False),
                (ukehi::term::Pat::None, not(predicate)),
            ],
        );
        for (given, valid) in [(0, true), (1, false)] {
            let g = Goal {
                binders: vars
                    .iter()
                    .map(|(b, c)| ukehi::GoalBinder {
                        bv: (*b).clone(),
                        carrier: c.clone(),
                        source: String::new(),
                    })
                    .collect(),
                hyps: vec![
                    eq(o.var(), Term::NoneLit(Carrier::Int)),
                    eq(n.var(), int(given)),
                ]
                .into_iter()
                .map(|term| Hyp {
                    term,
                    origin: String::new(),
                })
                .collect(),
                claim: claim.clone(),
            };
            let (branches, _) = matrices(&g, &defs).unwrap();
            assert_eq!(
                branches.iter().all(|r| super::super::search::refute(r)
                    .is_some_and(|w| super::super::kernel::check(r, &w).unwrap())),
                valid
            );
        }
    }

    #[test]
    fn point_updates_preserve_a_disjoint_prefix_and_keep_the_write_hit() {
        let a = Bv::new("a");
        let b = Bv::new("b");
        let k = Bv::new("k");
        let old = Bv::new("j");
        let q = Bv::new("j");
        let vars = [
            (&a, Carrier::List(Box::new(Carrier::Int))),
            (&b, Carrier::List(Box::new(Carrier::Int))),
            (&k, Carrier::Int),
        ];
        let frame = Term::Forall(
            old.clone(),
            Carrier::Int,
            Box::new(imp(
                and(le(int(0), old.var()), lt(old.var(), k.var())),
                eq(seq_get(a.var(), old.var()), seq_get(b.var(), old.var())),
            )),
        );
        let written = app(
            Term::Const("Makoto.Seq.update"),
            vec![a.var(), k.var(), int(42)],
        );
        for extend in [false, true] {
            let upper = if extend {
                ukehi::term::infix(Op::Add, k.var(), int(1))
            } else {
                k.var()
            };
            let claim = Term::Forall(
                q.clone(),
                Carrier::Int,
                Box::new(imp(
                    and(le(int(0), q.var()), lt(q.var(), upper)),
                    eq(seq_get(written.clone(), q.var()), seq_get(b.var(), q.var())),
                )),
            );
            let g = Goal {
                binders: vars
                    .iter()
                    .map(|(b, c)| ukehi::GoalBinder {
                        bv: (*b).clone(),
                        carrier: c.clone(),
                        source: String::new(),
                    })
                    .collect(),
                hyps: vec![
                    frame.clone(),
                    le(int(0), k.var()),
                    lt(k.var(), seq_len(a.var())),
                ]
                .into_iter()
                .map(|term| Hyp {
                    term,
                    origin: String::new(),
                })
                .collect(),
                claim,
            };
            let (rows, _) = matrices(&g, &DefinitionBodies::default()).unwrap();
            let checked = rows.iter().all(|r| {
                super::super::search::refute(r)
                    .is_some_and(|w| super::super::kernel::check(r, &w).unwrap())
            });
            assert_eq!(checked, !extend);
        }
    }
}
