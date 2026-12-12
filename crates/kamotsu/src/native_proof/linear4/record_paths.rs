//! Eliminate counterexamples on reached paths through owned records.
//! A positive conjunction supplies simultaneous equations. A guarded
//! equation becomes available only after its guard is known on this path.
//! An option split checks both none and some with an arbitrary fresh payload.
//! Every child inherits its parent's facts. We return a trivial arithmetic
//! goal only after ruling out every path to a counterexample. Replay runs
//! this same bounded check on the original proposition.
use super::{applied, conjuncts, subterms, Prep, LIMIT, MAX_FACTS, R};
use ukehi::term::{app, app1, eq, infix, int, le, lt, not, seq_len, Carrier, Op, Pat, Term};
use ukehi::{DefinitionBodies, Goal};

const MAX_BINDERS: usize = 384;
const MAX_NODES: usize = 256;
const MAX_STEPS: usize = 48;
const MAX_PATHS: usize = 16;

// Substitutions come only from equations over outer variables. A pattern
// binder may occur in the arm where it was introduced, never in a rewrite.
fn bounded(t: &Term, allow_match: bool) -> bool {
    let mut nodes = vec![];
    subterms(t, &mut nodes);
    nodes.len() <= MAX_NODES
        && nodes.iter().all(|v| match v {
            Term::Forall(..)
            | Term::Exists(..)
            | Term::Let(..)
            | Term::Dite(..)
            | Term::CDite(..)
            | Term::Hole => false,
            Term::Match(..) => allow_match,
            _ => true,
        })
}

fn field<'a>(p: &'a Prep, t: &Term) -> Option<&'a Carrier> {
    match t {
        Term::Var(id) => p.carriers.get(id),
        Term::Proj(x, key) => p
            .definitions
            .datatypes()
            .fields(field(p, x)?)?
            .iter()
            .find(|(name, _)| name == key)
            .map(|(_, c)| c),
        _ => None,
    }
}

// Use only a regenerated one-step body. Projection helpers are transparent.
// Opening a match is limited to nonrecursive, binder-local arms. In particular
// a guarded definition can never lose its domain test by this step.
fn observation(p: &Prep, t: &Term) -> Option<Term> {
    let Term::App(head, args) = t else {
        return None;
    };
    if !matches!(head.as_ref(), Term::SpecFn { .. }) || args.len() > 3 {
        return None;
    }
    let outer = p.carriers.keys().copied().collect();
    let body = p.definitions.observed_body(t, &outer)?;
    match &body {
        Term::Proj(..) if bounded(&body, false) => Some(body),
        Term::App(f, args)
            if matches!(f.as_ref(), Term::SpecFn { .. })
                && matches!(args.as_slice(), [Term::Proj(..) | Term::Var(_)])
                && bounded(&body, false) =>
        {
            Some(body)
        }
        Term::Match(_, _) if bounded(&body, true) => {
            let mut nodes = vec![];
            subterms(&body, &mut nodes);
            (!nodes.contains(&head.as_ref())).then_some(body)
        }
        _ => None,
    }
}

fn matched(p: &mut Prep, subject: &Term, arms: &[(Pat, Term)]) -> R<Option<Term>> {
    let ((binder, yes), no) = match arms {
        [(Pat::Some(b), y), (Pat::None, n)] | [(Pat::None, n), (Pat::Some(b), y)] => ((b, y), n),
        _ => return Ok(None),
    };
    if matches!(subject, Term::NoneLit(_)) {
        return Ok(Some(no.clone()));
    }
    let Some([v]) = applied(subject, "some") else {
        return Ok(None);
    };
    let Some(b) = binder else {
        return Ok(Some(yes.clone()));
    };
    if p.carriers.contains_key(&b.id) || !p.closed(v) || !bounded(v, false) || !bounded(yes, false)
    {
        return Ok(None);
    }
    let out = p.map(yes.clone(), &mut |_, t| {
        Ok((*t == b.var()).then(|| v.clone()))
    })?;
    if !bounded(&out, false) {
        return Err(LIMIT.into());
    }
    Ok(Some(out))
}

// Sequence identities use the prelude's total take and getD operations.
// The successor identity needs both bounds on the very same read index.
fn sequence(p: &Prep, facts: &[Term], t: &Term) -> Option<Term> {
    if let Some([s, z, i]) = applied(t, "Makoto.Seq.subrange") {
        if *z != int(0) {
            return None;
        }
        if *i == seq_len(s.clone()) {
            return Some(s.clone());
        }
        if *i == int(0) {
            let Carrier::List(c) = p.list_carrier(s)? else {
                return None;
            };
            return Some(Term::ListLit(*c, vec![]));
        }
    }
    if let Some([prefix, value]) = applied(t, "Makoto.Seq.push") {
        let [s, z, i] = applied(prefix, "Makoto.Seq.subrange")? else {
            return None;
        };
        let [xs, j] = applied(value, "Makoto.Seq.get")? else {
            return None;
        };
        if *z == int(0)
            && s == xs
            && i == j
            && facts.contains(&le(int(0), i.clone()))
            && facts.contains(&lt(i.clone(), seq_len(s.clone())))
        {
            return Some(app(
                Term::Const("Makoto.Seq.subrange"),
                vec![s.clone(), int(0), infix(Op::Add, i.clone(), int(1))],
            ));
        }
    }
    if let Some([Term::ListLit(_, left), right]) = applied(t, "Makoto.Seq.concat") {
        if left.is_empty() {
            return Some(right.clone());
        }
    }
    None
}

// V2 maps are functions. The read at a write is decided by equality of
// the two actual keys. Distinct syntax, including different binders, gives
// no evidence of disequality.
fn same_key(facts: &[Term], read: &Term, written: &Term) -> Option<bool> {
    if read == written {
        return Some(true);
    }
    facts.iter().find_map(|fact| {
        let (a, b, equal) = match fact {
            Term::Infix(Op::Eq, a, b) => (a, b, true),
            Term::Infix(Op::Ne, a, b) => (a, b, false),
            Term::Not(inner) => {
                let Term::Infix(Op::Eq, a, b) = inner.as_ref() else {
                    return None;
                };
                (a, b, false)
            }
            _ => return None,
        };
        ((a.as_ref() == read && b.as_ref() == written)
            || (a.as_ref() == written && b.as_ref() == read))
            .then_some(equal)
    })
}

// Obtain the value carrier from the typed empty map or an outer map
// variable/field. Insert and remove preserve it.
fn map_value<'a>(p: &'a Prep, m: &'a Term) -> Option<&'a Carrier> {
    if let Some(Carrier::Map(_, value)) = field(p, m) {
        return Some(value);
    }
    match m {
        Term::App(head, args) => match (head.as_ref(), args.as_slice()) {
            (Term::Const("@Makoto.V2.Map.empty"), [Term::Type(_), Term::Type(v)]) => Some(v),
            (Term::Const("Makoto.V2.Map.insert"), [base, _, _])
            | (Term::Const("Makoto.V2.Map.remove"), [base, _]) => map_value(p, base),
            _ => None,
        },
        _ => None,
    }
}

fn lookup(p: &Prep, facts: &[Term], m: &Term, key: &Term) -> Option<Term> {
    use Term::*;
    let App(head, args) = m else { return None };
    let (base, written, value) = match (head.as_ref(), args.as_slice()) {
        (Const("@Makoto.V2.Map.empty"), [Type(_), Type(v)]) => return Some(NoneLit(v.clone())),
        (Const("Makoto.V2.Map.insert"), [base, k, v]) => (base, k, Some(v)),
        (Const("Makoto.V2.Map.remove"), [base, k]) => (base, k, None),
        _ => return None,
    };
    match (same_key(facts, key, written)?, value) {
        (true, Some(v)) => Some(app1("some", v.clone())),
        (true, None) => Some(NoneLit(map_value(p, base)?.clone())),
        (false, _) => Some(app(
            Const("Makoto.V2.Map.get"),
            vec![base.clone(), key.clone()],
        )),
    }
}

fn fold(p: &Prep, facts: &[Term], t: &Term) -> Option<Term> {
    use Term::*;
    let truth = |b| if b { True } else { False };
    match t {
        Infix(op, a, b) => match (op, a.as_ref(), b.as_ref()) {
            (Op::Eq | Op::Iff | Op::Le, x, y) if x == y => Some(True),
            (Op::Eq, Int(i), Int(j)) => Some(truth(i == j)),
            (Op::Eq, BTrue, BFalse) | (Op::Eq, BFalse, BTrue) => Some(False),
            (Op::Eq | Op::Ne, x, NoneLit(_)) | (Op::Eq | Op::Ne, NoneLit(_), x)
                if matches!(applied(x,"some"),Some([_])) => Some(truth(*op==Op::Ne)),
            (Op::Ne, x, NoneLit(_)) if facts.iter().any(|v| {
                matches!(v, Match(s,arms) if s.as_ref()==x && matches!(arms.as_slice(),
                    [(Pat::Some(_),_), (Pat::None, False)] | [(Pat::None, False), (Pat::Some(_),_)]))
            }) => Some(True),
            (Op::Eq, x, y) if applied(x,"some").is_some() => {
                let [u] = applied(x,"some")? else {return None};
                let [v] = applied(y,"some")? else {return None};
                Some(eq(u.clone(),v.clone()))
            }
            (Op::Eq, x, y @ (BTrue | BFalse)) | (Op::Eq, y @ (BTrue | BFalse), x)
                if applied(x, "decide").is_some() => {
                let [v] = applied(x,"decide")? else {return None};
                Some(if *y == BTrue {v.clone()} else {not(v.clone())})
            }
            (Op::Lt, x, Infix(Op::Add,y,k)) if x == y.as_ref() && **k == int(1) => Some(True),
            (Op::Iff, True, y) | (Op::Iff, y, True) => Some(y.clone()),
            (Op::Iff, False, y) | (Op::Iff, y, False) => Some(not(y.clone())),
            (Op::Imp, False, _) | (Op::Imp, _, True) => Some(True),
            (Op::Imp, x, y) if *x == True || facts.contains(x) => Some(y.clone()),
            (Op::And, True, y) | (Op::And, y, True) => Some(y.clone()),
            (Op::Or, False, y) | (Op::Or, y, False) => Some(y.clone()),
            (Op::Or, True, _) | (Op::Or, _, True) => Some(True),
            _ => None,
        },
        Not(x) if **x == True => Some(False),
        Not(x) if **x == False => Some(True),
        Ite(g, y, _) | CIte(_, g, y, _) if **g == True || facts.contains(g) => Some(*y.clone()),
        Ite(g, _, n) | CIte(_, g, _, n) if **g == False => Some(*n.clone()),
        Proj(x, k) => match x.as_ref() {
            StructUpdate(_, name, v) if name == k => Some(*v.clone()),
            StructUpdate(base, _, _) => Some(Proj(base.clone(), k.clone())),
            StructLit(c, fs) => {
                let declared = p.definitions.datatypes().fields(c)?;
                if !declared.iter().map(|f| &f.0).eq(fs.iter().map(|f| &f.0)) {
                    return None;
                }
                fs.iter().find(|(n,_)| n == k).map(|(_,v)| v.clone())
            }
            _ => None,
        },
        App(f, xs) => match (f.as_ref(),xs.as_slice()) {
            // The list spine and the integer are literal. Elements may be
            // symbolic. Out-of-bounds reads never select a default here.
            (Const("Makoto.Seq.get"), [ListLit(_, xs), Int(i)]) => {
                xs.get(usize::try_from(i).ok()?).cloned()
            }
            (Const("Makoto.Seq.len"), [ListLit(_, xs)]) => Some(int(xs.len())),
            (Const("Makoto.V2.Map.get"), [m,k]) => lookup(p,facts,m,k),
            // V2.Map.dom is the isSome predicate on the original function.
            (Const("Makoto.V2.Set.contains"), [dom, k]) => {
                let [m] = applied(dom, "Makoto.V2.Map.dom")? else {return None};
                Some(app1("Option.isSome", app(Const("Makoto.V2.Map.get"),vec![m.clone(),k.clone()])))
            }
            (Const("Option.isSome"), [NoneLit(_)]) => Some(BFalse),
            (Const("Option.isSome"), [x]) if matches!(applied(x,"some"),Some([_])) => Some(BTrue),
            (Const("Option.getD"), [NoneLit(_), d]) => Some(d.clone()),
            (Const("Option.getD"), [x, _]) => {
                let [v] = applied(x,"some")? else {return None};
                Some(v.clone())
            }
            (Const(helper), [v]) => p.definitions.datatypes().constructor_observation(helper,v),
            (SpecFn {..}, _) => observation(p,t),
            _ => sequence(p,facts,t),
        },
        _ => None,
    }
}

fn rules(p: &Prep, facts: &[Term]) -> Vec<(Term, Term)> {
    let mut out = vec![];
    for t in facts {
        let (a, b) = match t {
            Term::Infix(Op::Eq, a, b) if applied(b, "decide").is_none() => (a, b),
            // At loop exit the negated strict test and the invariant force equality.
            Term::Infix(Op::Le, a, b) if facts.contains(&not(lt(*a.clone(), *b.clone()))) => (a, b),
            _ => continue,
        };
        if !(matches!(a.as_ref(), Term::Var(_) | Term::Proj(..))
            || matches!(applied(a, "Makoto.V2.Map.get"), Some([_, _])))
            || !p.closed(a)
            || !p.closed(b)
            || !bounded(b, false)
        {
            continue;
        }
        let mut nodes = vec![];
        subterms(b, &mut nodes);
        if !nodes.contains(&a.as_ref()) {
            out.push((*a.clone(), *b.clone()));
        }
    }
    out
}

fn split(p: &mut Prep, facts: &[Term], claim: &Term) -> R<[Term; 2]> {
    let mut nodes = vec![];
    subterms(claim, &mut nodes);
    for t in nodes.into_iter().chain(facts) {
        let Term::Match(subject, _) = t else { continue };
        let Some(Carrier::Option(c)) = field(p, subject) else {
            continue;
        };
        let c = *c.clone();
        let payload = p.fresh("payload", c.clone(), "value in the Some case")?;
        return Ok([
            eq(*subject.clone(), Term::NoneLit(c)),
            eq(*subject.clone(), app1("some", payload)),
        ]);
    }
    for t in facts {
        if let Term::Infix(Op::Or, a, b) = t {
            if !facts.contains(a) && !facts.contains(b) {
                return Ok([*a.clone(), *b.clone()]);
            }
        }
    }
    Err("unresolved record path".into())
}

fn learn(t: Term, facts: &mut Vec<Term>) -> R<()> {
    match t {
        Term::Infix(Op::And, a, b) => {
            learn(*a, facts)?;
            learn(*b, facts)?;
        }
        Term::True => {}
        t if !facts.contains(&t) => {
            if facts.len() >= MAX_FACTS {
                return Err(LIMIT.into());
            }
            facts.push(t);
        }
        _ => {}
    }
    Ok(())
}

fn proven(facts: &[Term], claim: &Term) -> bool {
    match claim {
        Term::True => true,
        Term::Infix(Op::And, a, b) => proven(facts, a) && proven(facts, b),
        Term::Infix(Op::Eq, a, b) if !facts.contains(claim) => facts.iter().any(|t| {
            let Term::Infix(Op::Eq, l, r) = t else {
                return false;
            };
            l == a && facts.contains(&eq(*r.clone(), *b.clone()))
        }),
        _ => facts.contains(claim),
    }
}

fn solve(p: &mut Prep, mut facts: Vec<Term>, mut claim: Term, budget: &mut usize) -> R<()> {
    *budget = budget.checked_sub(1).ok_or(LIMIT)?;
    for _ in 0..MAX_STEPS {
        if facts.len() > MAX_FACTS
            || !bounded(&claim, true)
            || facts.iter().any(|t| !bounded(t, true))
        {
            return Err(LIMIT.into());
        }
        if proven(&facts, &claim) || facts.contains(&Term::False) {
            return Ok(());
        }
        let links = rules(p, &facts);
        let mut reduce = |p: &mut Prep, t: &Term| {
            if let Some((_, v)) = links.iter().find(|(k, _)| k == t) {
                return Ok(Some(v.clone()));
            }
            match t {
                Term::Match(subject, arms) => matched(p, subject, arms),
                _ => Ok(fold(p, &facts, t)),
            }
        };
        let next_claim = p.map(claim.clone(), &mut reduce)?;
        let mut next = vec![];
        for t in &facts {
            // A later substitution can reintroduce a link's left side.
            // Retain each equality in its original form instead of
            // immediately rewriting it to reflexivity.
            if let Term::Infix(Op::Eq, a, b) = t {
                if links
                    .iter()
                    .any(|(x, y)| a.as_ref() == x && b.as_ref() == y)
                {
                    learn(t.clone(), &mut next)?;
                    continue;
                }
            }
            let value = p.map(t.clone(), &mut reduce)?;
            if !bounded(&value, true) {
                return Err(LIMIT.into());
            }
            learn(value, &mut next)?;
        }
        if next == facts && next_claim == claim {
            for case in split(p, &facts, &claim)? {
                let mut child = facts.clone();
                child.insert(0, case);
                solve(p, child, claim.clone(), budget)?;
            }
            return Ok(());
        }
        facts = next;
        claim = next_claim;
    }
    Err(LIMIT.into())
}

fn map_observation(goal: &Goal) -> bool {
    if !goal
        .binders
        .iter()
        .any(|b| matches!(b.carrier, Carrier::Map(..) | Carrier::List(_)))
    {
        return false;
    }
    let mut nodes = vec![];
    subterms(&goal.claim, &mut nodes);
    nodes.into_iter().any(|t| {
        matches!(applied(t, "Makoto.V2.Map.get"), Some([_, _]))
            || matches!(applied(t, "Makoto.V2.Map.dom"), Some([_]))
    })
}

pub(super) fn prepare(goal: &Goal, definitions: &DefinitionBodies) -> R<Goal> {
    if goal.binders.len() > MAX_BINDERS
        || goal.hyps.len() > MAX_FACTS
        || !bounded(&goal.claim, true)
        || !map_observation(goal)
            && !goal.binders.iter().any(|b| {
                matches!(b.carrier, Carrier::Option(_) | Carrier::Vector(_))
                    || definitions.datatypes().fields(&b.carrier).is_some()
            })
    {
        return Err("no bounded record path".into());
    }
    // Omit unsupported conjuncts, weakening the premises. Never skip a
    // subgoal of the claim, a branch, or part of a guarded premise.
    let facts = conjuncts(goal)
        .into_iter()
        .filter(|t| bounded(t, true))
        .cloned()
        .collect();
    let mut prep = Prep::new(goal.clone(), definitions);
    let mut budget = MAX_PATHS;
    solve(&mut prep, facts, goal.claim.clone(), &mut budget)?;
    Ok(Goal {
        binders: goal.binders.clone(),
        hyps: vec![],
        claim: Term::True,
    })
}
