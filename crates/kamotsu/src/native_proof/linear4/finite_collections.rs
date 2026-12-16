//! Reduce concrete finite functions, as defined in Makoto.V2. The verifier
//! reconstructs the support from the typed empty literal and all its updates.
//! No key comparison uses binder names, hashing, or assumptions from a path.
use super::{Prep, LIMIT, MAX_FACTS, R};
use ukehi::term::{app1, int, Carrier, Op, Term};
use ukehi::{DefinitionBodies, Goal};

const MAX_UPDATES: usize = 64;
const MAX_LIST: usize = 256;

fn scalar(c: &Carrier, t: &Term) -> bool {
    matches!(
        (c, t),
        (Carrier::Int, Term::Int(_))
            | (Carrier::Bool, Term::BTrue | Term::BFalse)
            | (Carrier::Unit, Term::Unit)
    )
}

// This grammar gives exactly one representation for each supported value
// of a fixed carrier. In particular, two different terms outside the grammar
// are never inferred to denote different keys.
fn literal(c: &Carrier, t: &Term) -> bool {
    match (c, t) {
        (Carrier::List(e), Term::ListLit(ty, xs)) => {
            e.as_ref() == ty && xs.len() <= MAX_LIST && xs.iter().all(|x| scalar(ty, x))
        }
        _ => scalar(c, t),
    }
}

fn call(t: &Term) -> Option<(&'static str, &[Term])> {
    let Term::App(f, xs) = t else { return None };
    let Term::Const(name) = f.as_ref() else {
        return None;
    };
    Some((*name, xs))
}

struct Support<'a> {
    key: &'a Carrier,
    // No value carrier denotes a set. Its members have no attached value.
    value: Option<&'a Carrier>,
    entries: Vec<(&'a Term, Option<&'a Term>)>,
}

impl<'a> Support<'a> {
    fn read(t: &'a Term, fuel: usize) -> Option<Self> {
        let (parent, k, v, map) = match call(t)? {
            ("@Makoto.V2.Map.empty", [Term::Type(key), Term::Type(v)]) => {
                return Some(Self {
                    key,
                    value: Some(v),
                    entries: vec![],
                });
            }
            ("@Makoto.V2.Set.empty", [Term::Type(key)]) => {
                return Some(Self {
                    key,
                    value: None,
                    entries: vec![],
                });
            }
            ("Makoto.V2.Map.dom", [m]) => {
                let mut s = Self::read(m, fuel.checked_sub(1)?)?;
                s.value.take()?;
                for (_, value) in &mut s.entries {
                    *value = None;
                }
                return Some(s);
            }
            ("Makoto.V2.Map.insert", [m, k, v]) => (m, k, Some(Some(v)), true),
            ("Makoto.V2.Map.remove", [m, k]) => (m, k, None, true),
            ("Makoto.V2.Set.insert", [s, k]) => (s, k, Some(None), false),
            ("Makoto.V2.Set.remove", [s, k]) => (s, k, None, false),
            _ => return None,
        };
        let mut s = Self::read(parent, fuel.checked_sub(1)?)?;
        if map != s.value.is_some() || !literal(s.key, k) {
            return None;
        }
        s.entries.retain(|(other, _)| *other != k);
        if let Some(entry) = v {
            if let Some(value) = entry {
                if !literal(s.value?, value) {
                    return None;
                }
            }
            s.entries.push((k, entry));
        }
        Some(s)
    }
}

fn observe(t: &Term) -> Option<Term> {
    if let Term::Infix(Op::Eq, a, b) = t {
        let left = Support::read(a, MAX_UPDATES)?;
        let right = Support::read(b, MAX_UPDATES)?;
        if left.key != right.key || left.value != right.value {
            return None;
        }
        let same = left.entries.len() == right.entries.len()
            && left.entries.iter().all(|p| right.entries.contains(p));
        return Some(if same { Term::True } else { Term::False });
    }
    match call(t)? {
        ("Makoto.V2.Map.get", [m, k]) => {
            let s = Support::read(m, MAX_UPDATES)?;
            let ty = s.value?;
            if !literal(s.key, k) {
                return None;
            }
            Some(match s.entries.iter().find(|(key, _)| *key == k) {
                Some((_, Some(v))) => app1("some", (*v).clone()),
                None => Term::NoneLit(ty.clone()),
                _ => return None,
            })
        }
        ("Makoto.V2.Set.contains", [set, k]) => {
            let s = Support::read(set, MAX_UPDATES)?;
            if s.value.is_some() || !literal(s.key, k) {
                return None;
            }
            Some(if s.entries.iter().any(|(key, _)| *key == k) {
                Term::BTrue
            } else {
                Term::BFalse
            })
        }
        (op @ ("Makoto.V2.Set.len" | "Makoto.V2.Set.finite"), [set]) => {
            let s = Support::read(set, MAX_UPDATES)?;
            if s.value.is_some() {
                return None;
            }
            Some(if op == "Makoto.V2.Set.len" {
                int(s.entries.len())
            } else {
                Term::True
            })
        }
        _ => None,
    }
}

// Check precisely the two guarded universal forms emitted by wf. Every
// supported point must satisfy the original body. Outside the support the
// guard is false. A partial evaluation can never certify a point.
fn universal(p: &mut Prep, t: &Term) -> R<Option<Term>> {
    let Term::Forall(k, kc, body) = t else {
        return Ok(None);
    };
    let (binding, body) = match body.as_ref() {
        Term::Forall(v, vc, inner) if v.id != k.id => (Some((v.id, vc)), inner.as_ref()),
        inner => (None, inner),
    };
    let Term::Infix(Op::Imp, premise, claim) = body else {
        return Ok(None);
    };
    let Term::Infix(Op::Eq, lhs, rhs) = premise.as_ref() else {
        return Ok(None);
    };
    let base = match (call(lhs), binding) {
        (Some(("Makoto.V2.Map.get", [m, key])), Some((id, _)))
            if *key == k.var() && **rhs == app1("some", Term::Var(id)) =>
        {
            m
        }
        (Some(("Makoto.V2.Set.contains", [s, key])), None)
            if *key == k.var() && **rhs == Term::BTrue =>
        {
            s
        }
        _ => return Ok(None),
    };
    let Some(s) = Support::read(base, MAX_UPDATES) else {
        return Ok(None);
    };
    if kc != s.key || binding.map(|(_, ty)| ty) != s.value {
        return Ok(None);
    }
    for (key, value) in s.entries {
        let term = p.map((**claim).clone(), &mut |p, t| {
            let point = match t {
                Term::Var(id) if *id == k.id => key,
                Term::Var(id) if Some(*id) == binding.map(|b| b.0) => value.ok_or(LIMIT)?,
                _ => return Ok(None),
            };
            if let Term::ListLit(_, xs) = point {
                p.visits = p.visits.checked_sub(xs.len()).ok_or(LIMIT)?;
            }
            Ok(Some(point.clone()))
        })?;
        let mut point = Goal {
            binders: vec![],
            hyps: vec![],
            claim: term,
        };
        p.definitions.compute(&mut point);
        if !point.claim.is_true() {
            return Ok(None);
        }
    }
    Ok(Some(Term::True))
}

pub(super) fn prepare(goal: &Goal, definitions: &DefinitionBodies) -> R<Goal> {
    if goal.hyps.len() > MAX_FACTS {
        return Err(LIMIT.into());
    }
    let mut p = Prep::new(definitions.unfold(goal)?, definitions);
    let mut count = 0;
    // Only the conclusion changes. An earlier assertion about a collection
    // never authorizes a lookup or an assumption about a missing point.
    let claim = std::mem::replace(&mut p.goal.claim, Term::True);
    p.goal.claim = p.map(claim, &mut |p, t| {
        let result = if matches!(t, Term::Forall(..)) {
            universal(p, t)?
        } else {
            observe(t)
        };
        if result.is_some() {
            count += 1;
            if count > MAX_FACTS {
                return Err(LIMIT.into());
            }
        }
        Ok(result)
    })?;
    if count == 0 {
        return Err("no concrete collection observation".into());
    }
    // Weakening is always safe. Keeping only the claim also ensures that
    // concrete examples are independent of unrelated unsupported hypotheses.
    p.goal.hyps.clear();
    definitions.compute(&mut p.goal);
    super::prepare(&p.goal, definitions)
}
