//! Universal elimination on whole positive integer premises. Instances retain
//! the entire body, including the range guard of a bounded quantifier.
use std::collections::BTreeSet;
use ukehi::term::{imp, Bid, Carrier, Op, Term};
use ukehi::{Goal, Hyp};

const MAX_CANDIDATES: usize = 8;
const MAX_INSTANCES: usize = 16;
const MAX_HYPS: usize = 128;
const MAX_VISITS: usize = 4096;
const MAX_DEPTH: usize = 128;

fn visit(remaining: &mut usize, depth: usize) -> Result<(), String> {
    if *remaining == 0 || depth > MAX_DEPTH {
        return Err("native proof limit: universal instantiation traversal".into());
    }
    *remaining -= 1;
    Ok(())
}

#[derive(Default)]
struct Candidates {
    indices: Vec<Term>,
    ordinary: Vec<Term>,
}

impl Candidates {
    fn collect(
        &mut self,
        term: &Term,
        integers: &BTreeSet<Bid>,
        at_index: bool,
        depth: usize,
        remaining: &mut usize,
    ) -> Result<(), String> {
        visit(remaining, depth)?;
        // Substitute the observed index itself. Instantiating only its variables
        // loses, for example, the premise about bytes[4 * (n - 1)].
        if at_index && integer_index(term, integers) {
            self.record(term, true);
            return Ok(());
        }
        match term {
            Term::Var(id) if integers.contains(id) => self.record(term, at_index),
            Term::Int(n) if i128::try_from(n).is_ok() => self.record(term, at_index),
            Term::Neg(t) | Term::Not(t) | Term::BNot(t) => {
                self.collect(t, integers, at_index, depth + 1, remaining)?;
            }
            Term::Infix(_, a, b) => {
                self.collect(a, integers, at_index, depth + 1, remaining)?;
                self.collect(b, integers, at_index, depth + 1, remaining)?;
            }
            Term::App(f, args) => {
                let indexed = matches!(
                    f.as_ref(),
                    Term::Const("Makoto.Seq.get" | "Makoto.Seq.update")
                );
                for (i, t) in args.iter().enumerate() {
                    self.collect(
                        t,
                        integers,
                        at_index || (indexed && i == 1),
                        depth + 1,
                        remaining,
                    )?;
                }
            }
            // Leave locally scoped variables and all their enclosing syntax alone.
            _ => {}
        }
        Ok(())
    }

    fn record(&mut self, term: &Term, at_index: bool) {
        let list = if at_index {
            &mut self.indices
        } else {
            &mut self.ordinary
        };
        if list.len() < MAX_CANDIDATES && !list.contains(term) {
            list.push(term.clone());
        }
    }
}

// Accepted templates contain no inner binders. Replace occurrences of exactly
// the specified binding identities simultaneously. Each candidate is a checked
// integer term over outer variables, and no local binder is crossed.
pub(super) fn instance(
    term: &Term,
    replacements: &[(Bid, &Term)],
    outer: &BTreeSet<Bid>,
    depth: usize,
    remaining: &mut usize,
) -> Result<Option<Term>, String> {
    visit(remaining, depth)?;
    let mut child = |t: &Term| instance(t, replacements, outer, depth + 1, remaining);
    Ok(Some(match term {
        Term::Var(id) => {
            if let Some((_, value)) = replacements.iter().find(|(b, _)| b == id) {
                (*value).clone()
            } else if outer.contains(id) {
                term.clone()
            } else {
                return Err("unbound variable in universal premise".into());
            }
        }
        Term::Int(_)
        | Term::Nat(_)
        | Term::True
        | Term::False
        | Term::BTrue
        | Term::BFalse
        | Term::Const(_)
        | Term::SpecFn { .. } => term.clone(),
        Term::Infix(op, a, b) => {
            let Some(a) = child(a)? else { return Ok(None) };
            let Some(b) = child(b)? else { return Ok(None) };
            Term::Infix(*op, Box::new(a), Box::new(b))
        }
        Term::Not(t) | Term::BNot(t) | Term::Neg(t) => {
            let Some(t) = child(t)? else { return Ok(None) };
            let t = Box::new(t);
            match term {
                Term::Not(_) => Term::Not(t),
                Term::BNot(_) => Term::BNot(t),
                _ => Term::Neg(t),
            }
        }
        Term::App(f, args) => {
            let Some(f) = child(f)? else { return Ok(None) };
            let mut applied = Vec::new();
            for t in args {
                let Some(t) = child(t)? else { return Ok(None) };
                applied.push(t);
            }
            Term::App(Box::new(f), applied)
        }
        Term::Ctor { .. } | Term::Unit | Term::NoneLit(_) => term.clone(),
        Term::Proj(s, f) => {
            let Some(v) = child(s)? else {
                return Ok(None);
            };
            Term::Proj(Box::new(v), f.clone())
        }
        Term::Ite(c, a, b) | Term::CIte(_, c, a, b) => {
            let (Some(c), Some(a), Some(b)) = (child(c)?, child(a)?, child(b)?) else {
                return Ok(None);
            };
            match term {
                Term::CIte(k, ..) => Term::CIte(k.clone(), Box::new(c), Box::new(a), Box::new(b)),
                _ => Term::Ite(Box::new(c), Box::new(a), Box::new(b)),
            }
        }
        _ => return Ok(None),
    }))
}

fn read(term: &Term) -> Option<(&Term, &Term)> {
    match term {
        Term::App(head, args) if matches!(head.as_ref(), Term::Const("Makoto.Seq.get")) => {
            let [sequence, index] = args.as_slice() else {
                return None;
            };
            Some((sequence, index))
        }
        _ => None,
    }
}

fn consequent(mut term: &Term) -> Option<&Term> {
    for _ in 0..MAX_DEPTH {
        match term {
            Term::Infix(Op::Imp, _, body) => term = body,
            _ => return Some(term),
        }
    }
    None
}

// For a bound on a read, seek a related read on the same sequence that already
// appears in a positive premise. E.g. a[i] < target uses a[i] ≤ a[mid],
// and a[i] > target uses a[mid] ≤ a[i]. This only selects instances.
fn read_bound(term: &Term) -> Option<(&Term, &Term, bool)> {
    let Term::Infix(op @ (Op::Le | Op::Lt | Op::Ge | Op::Gt), a, b) = term else {
        return None;
    };
    let upper = matches!(op, Op::Le | Op::Lt);
    read(a)
        .map(|(s, i)| (s, i, upper))
        .or_else(|| read(b).map(|(s, i)| (s, i, !upper)))
}

fn observed_indices<'a>(
    t: &'a Term,
    sequence: &Term,
    integers: &BTreeSet<Bid>,
    result: &mut Vec<&'a Term>,
    depth: usize,
    remaining: &mut usize,
) -> Result<(), String> {
    visit(remaining, depth)?;
    if result.len() == MAX_CANDIDATES {
        return Ok(());
    }
    if let Term::Infix(Op::And, a, b) = t {
        observed_indices(a, sequence, integers, result, depth + 1, remaining)?;
        observed_indices(b, sequence, integers, result, depth + 1, remaining)?;
    } else if let Term::Infix(Op::Eq | Op::Ne | Op::Le | Op::Lt | Op::Ge | Op::Gt, a, b) = t {
        for side in [a, b] {
            if let Some((s, index)) = read(side) {
                if s == sequence
                    && integer_index(index, integers)
                    && !result.contains(&index)
                    && result.len() < MAX_CANDIDATES
                {
                    result.push(index);
                }
            }
        }
    }
    Ok(())
}

pub(super) fn integer_index(t: &Term, integers: &BTreeSet<Bid>) -> bool {
    fn check(t: &Term, integers: &BTreeSet<Bid>, remaining: &mut usize) -> bool {
        if *remaining == 0 {
            return false;
        }
        *remaining -= 1;
        match t {
            Term::Var(id) => integers.contains(id),
            Term::Int(n) => i128::try_from(n).is_ok(),
            Term::Neg(x) => check(x, integers, remaining),
            Term::Infix(Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Mod, a, b) => {
                check(a, integers, remaining) && check(b, integers, remaining)
            }
            _ => false,
        }
    }
    check(t, integers, &mut 32)
}

// Specialize ∀i. A(i) → ∀j. B(i,j) at two outer integer indices. Every
// antecedent preceding the second binder is retained in its original scope.
// The terminal template describes an ordered relation between reads on the
// same sequence, with one read for each of its two bound indices.
fn ordered_instance(
    body: &Term,
    first: Bid,
    sequence: &Term,
    values: [&Term; 2],
    outer: &BTreeSet<Bid>,
    remaining: &mut usize,
) -> Result<Option<Term>, String> {
    let mut tail = body;
    let mut guards = Vec::new();
    while let Term::Infix(Op::Imp, guard, next) = tail {
        visit(remaining, guards.len())?;
        guards.push(guard);
        tail = next;
    }
    let Term::Forall(second, Carrier::Int, predicate) = tail else {
        return Ok(None);
    };
    if first == second.id || outer.contains(&first) || outer.contains(&second.id) {
        return Err("universal premise binder collides with an active binder".into());
    }
    let Some(Term::Infix(Op::Le | Op::Lt, lhs, rhs)) = consequent(predicate) else {
        return Ok(None);
    };
    if read(lhs) != Some((sequence, &Term::Var(first)))
        || read(rhs) != Some((sequence, &second.var()))
    {
        return Ok(None);
    }
    let substitutions = [(first, values[0]), (second.id, values[1])];
    let Some(mut result) = instance(predicate, &substitutions, outer, 0, remaining)? else {
        return Ok(None);
    };
    for guard in guards.into_iter().rev() {
        let Some(guard) = instance(guard, &substitutions[..1], outer, 0, remaining)? else {
            return Ok(None);
        };
        result = imp(guard, result);
    }
    Ok(Some(result))
}

// For a frame claim comparing two sequence observations, prefer premises
// describing the same relation. Omitting an instance only weakens the context.
fn relates_reads(t: &Term) -> bool {
    matches!(consequent(t), Some(Term::Infix(Op::Eq, a, b)) if read(a).is_some() && read(b).is_some())
}

/// Specialize pointwise frame equalities at a potential differing index.
/// An instance keeps all the original range and path conditions.
pub(super) fn at_list_differences(goal: &mut Goal, indices: &[Bid]) -> Result<(), String> {
    if indices.is_empty() || goal.hyps.len() >= MAX_HYPS {
        return Ok(());
    }
    let outer: BTreeSet<_> = goal.binders.iter().map(|b| b.bv.id).collect();
    let mut budget = MAX_VISITS;
    let mut derived = Vec::new();
    for &i in indices.iter().take(MAX_CANDIDATES) {
        if !goal
            .binders
            .iter()
            .any(|b| b.bv.id == i && b.carrier == Carrier::Int)
        {
            return Err("invalid sequence difference index".into());
        }
        for h in &goal.hyps {
            let Term::Forall(b, Carrier::Int, body) = &h.term else {
                continue;
            };
            if !relates_reads(body) || outer.contains(&b.id) {
                continue;
            }
            if let Some(term) = instance(body, &[(b.id, &Term::Var(i))], &outer, 0, &mut budget)? {
                derived.push(Hyp {
                    term,
                    origin: "pointwise sequence equality".into(),
                });
                if derived.len() >= MAX_INSTANCES.min(MAX_HYPS - goal.hyps.len()) {
                    break;
                }
            }
        }
        if derived.len() >= MAX_INSTANCES.min(MAX_HYPS - goal.hyps.len()) {
            break;
        }
    }
    goal.hyps.extend(derived);
    Ok(())
}

pub(super) fn extend(goal: &mut Goal) -> Result<(), String> {
    if goal.binders.len() > 4096 || goal.hyps.len() > MAX_HYPS {
        return Err("native proof limit: universal instantiation context".into());
    }
    if !goal
        .hyps
        .iter()
        .any(|h| matches!(h.term, Term::Forall(_, Carrier::Int, _)))
    {
        return Ok(());
    }
    let outer: BTreeSet<_> = goal.binders.iter().map(|b| b.bv.id).collect();
    if outer.len() != goal.binders.len() {
        return Err("duplicate outer binder in universal instantiation".into());
    }
    let integers = goal
        .binders
        .iter()
        .filter(|b| b.carrier == Carrier::Int)
        .map(|b| b.bv.id)
        .collect();
    let mut candidates = Candidates::default();
    let mut remaining = MAX_VISITS;
    candidates.collect(&goal.claim, &integers, false, 0, &mut remaining)?;
    // A sequence claim usually needs its read index. Instantiating every
    // bound as well would add a new guarded disjunction for each of them.
    let candidates = if candidates.indices.is_empty() {
        candidates.ordinary
    } else {
        candidates.indices
    };
    let frame = relates_reads(&goal.claim)
        && goal
            .hyps
            .iter()
            .any(|h| matches!(&h.term, Term::Forall(_, Carrier::Int, body) if relates_reads(body)));
    let limit = MAX_INSTANCES.min(MAX_HYPS - goal.hyps.len());
    let mut derived: Vec<Hyp> = Vec::new();
    'candidates: for candidate in candidates {
        for h in &goal.hyps {
            if derived.len() == limit {
                break 'candidates;
            }
            let Term::Forall(b, Carrier::Int, body) = &h.term else {
                continue;
            };
            if frame && !relates_reads(body) {
                continue;
            }
            if outer.contains(&b.id) {
                return Err("universal premise binder collides with an outer binder".into());
            }
            if let Some(term) = instance(body, &[(b.id, &candidate)], &outer, 0, &mut remaining)? {
                if !goal.hyps.iter().chain(&derived).any(|h| h.term == term) {
                    derived.push(Hyp {
                        origin: "integer universal instantiation".into(),
                        term,
                    });
                }
            }
        }
    }
    if let Some((sequence @ Term::Var(id), index, upper)) = read_bound(&goal.claim) {
        let integer_list = goal.binders.iter().any(|b| {
            b.bv.id == *id && matches!(&b.carrier, Carrier::List(item) if **item == Carrier::Int)
        });
        if integer_list && integer_index(index, &integers) {
            let mut observed = Vec::new();
            for h in &goal.hyps {
                observed_indices(
                    &h.term,
                    sequence,
                    &integers,
                    &mut observed,
                    0,
                    &mut remaining,
                )?;
            }
            for other in observed.into_iter().filter(|other| *other != index) {
                let values = if upper {
                    [index, other]
                } else {
                    [other, index]
                };
                for h in &goal.hyps {
                    if derived.len() >= limit {
                        break;
                    }
                    let Term::Forall(b, Carrier::Int, body) = &h.term else {
                        continue;
                    };
                    if let Some(term) =
                        ordered_instance(body, b.id, sequence, values, &outer, &mut remaining)?
                    {
                        if !goal.hyps.iter().chain(&derived).any(|h| h.term == term) {
                            derived.push(Hyp {
                                origin: "ordered sequence universal instantiation".into(),
                                term,
                            });
                        }
                    }
                }
            }
        }
    }
    goal.hyps.extend(derived);
    Ok(())
}

/// A newly opened implication can quantify the elements of a list even
/// when its Boolean conclusion mentions no index. Use actual scalar branch
/// observations of the same list to specialize that antecedent.
pub(super) fn branch_reads(g: &mut Goal, before: usize) -> Result<bool, String> {
    if g.hyps.len() <= before || g.hyps.len() > 512 {
        return Ok(false);
    }
    let mut pending: Vec<_> = g.hyps[before..].iter().map(|h| &h.term).collect();
    let outer = g.binders.iter().map(|b| b.bv.id).collect();
    let ints = g
        .binders
        .iter()
        .filter(|b| b.carrier == Carrier::Int)
        .map(|b| b.bv.id)
        .collect();
    let mut derived = vec![];
    let mut fuel = MAX_VISITS;
    while let Some(term) = pending.pop() {
        visit(&mut fuel, 0)?;
        if let Term::Infix(Op::And, a, b) = term {
            pending.extend([b.as_ref(), a.as_ref()]);
            continue;
        }
        let Term::Forall(b, Carrier::Int, body) = term else {
            continue;
        };
        let Some((list, idx, _)) = consequent(body).and_then(read_bound) else {
            continue;
        };
        if idx != &b.var() {
            continue;
        }
        for h in g.hyps[..before].iter().rev() {
            visit(&mut fuel, 0)?;
            let condition = match &h.term {
                Term::Infix(Op::Eq, l, r) if matches!(r.as_ref(), Term::BTrue | Term::BFalse) => {
                    let Term::App(f, xs) = l.as_ref() else {
                        continue;
                    };
                    let [cond] = xs.as_slice() else {
                        continue;
                    };
                    if !matches!(f.as_ref(), Term::Const("decide" | "Makoto.toBool")) {
                        continue;
                    }
                    cond
                }
                t => t,
            };
            let Some((observed, index, _)) = read_bound(condition) else {
                continue;
            };
            if observed != list || !integer_index(index, &ints) {
                continue;
            }
            if let Some(fact) = instance(body, &[(b.id, index)], &outer, 0, &mut fuel)? {
                if !derived.iter().any(|h: &Hyp| h.term == fact) {
                    derived.push(Hyp {
                        term: fact,
                        origin: "branch read instantiation".into(),
                    });
                }
            }
            if derived.len() >= MAX_CANDIDATES {
                break;
            }
        }
        if derived.len() >= MAX_CANDIDATES {
            break;
        }
    }
    let changed = !derived.is_empty();
    g.hyps.extend(derived);
    Ok(changed)
}

/// A half-open universal implies its guarded first instance. Conversely an
/// empty interval satisfies the universal, for any predicate within its scope.
/// Both facts hold even when the quantified formula occurs under an iff.
pub(super) fn bounded_endpoints(g: &mut Goal) -> Result<(), String> {
    if g.hyps.len() > 384 || g.binders.len() > 4096 {
        return Ok(());
    }
    let outer = g.binders.iter().map(|b| b.bv.id).collect::<BTreeSet<_>>();
    let integers = g
        .binders
        .iter()
        .filter(|b| b.carrier == Carrier::Int)
        .map(|b| b.bv.id)
        .collect();
    let mut pending: Vec<_> = g.hyps.iter().map(|h| &h.term).collect();
    pending.push(&g.claim);
    let mut budget = MAX_VISITS;
    let mut derived = vec![];
    let mut seen = vec![];
    while let Some(term) = pending.pop() {
        if derived.len() >= MAX_INSTANCES || budget < 256 {
            break;
        }
        visit(&mut budget, 0)?;
        if let Term::Infix(Op::Iff | Op::And | Op::Imp, a, b) = term {
            pending.extend([a.as_ref(), b.as_ref()]);
            continue;
        }
        let Term::Forall(b, Carrier::Int, body) = term else {
            continue;
        };
        let Term::Infix(Op::Imp, range, _) = body.as_ref() else {
            continue;
        };
        let Term::Infix(Op::And, lo, hi) = range.as_ref() else {
            continue;
        };
        let (Term::Infix(Op::Le, start, i), Term::Infix(Op::Lt, j, end)) =
            (lo.as_ref(), hi.as_ref())
        else {
            continue;
        };
        if outer.contains(&b.id)
            || i.as_ref() != &b.var()
            || j.as_ref() != &b.var()
            || !integer_index(start, &integers)
            || !integer_index(end, &integers)
            || seen.contains(&term)
        {
            continue;
        }
        if let Some(first) = instance(body, &[(b.id, start)], &outer, 0, &mut budget)? {
            seen.push(term);
            derived.push(Hyp {
                term: imp(term.clone(), first),
                origin: "first element of a bounded universal".into(),
            });
            derived.push(Hyp {
                term: imp(ukehi::term::le(*end.clone(), *start.clone()), term.clone()),
                origin: "empty half-open integer interval".into(),
            });
        }
    }
    g.hyps.extend(derived);
    Ok(())
}

pub(super) fn point_observation(g: &mut Goal, index: Bid) -> Result<(), String> {
    if g.hyps.len() > 384
        || !g
            .binders
            .iter()
            .any(|b| b.bv.id == index && b.carrier == Carrier::Int)
    {
        return Ok(());
    }
    let Term::Infix(Op::Eq, l, r) = &g.claim else {
        return Ok(());
    };
    let Some((list, _)) = read(l).or_else(|| read(r)) else {
        return Ok(());
    };
    let outer = g.binders.iter().map(|b| b.bv.id).collect();
    let mut budget = MAX_VISITS;
    let mut derived = vec![];
    for h in &g.hyps {
        let Term::Forall(b, Carrier::Int, body) = &h.term else {
            continue;
        };
        let Some(Term::Infix(Op::Eq, a, c)) = consequent(body) else {
            continue;
        };
        if ![a, c]
            .into_iter()
            .any(|t| read(t).is_some_and(|(s, i)| s == list && *i == b.var()))
        {
            continue;
        }
        if let Some(term) = instance(body, &[(b.id, &Term::Var(index))], &outer, 0, &mut budget)? {
            derived.push(Hyp {
                term,
                origin: "pointwise list observation".into(),
            });
        }
        if derived.len() == 8 {
            break;
        }
    }
    g.hyps.extend(derived);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use ukehi::term::{eq, imp, infix, int, le, lt, seq_get, Bv, Op};
    use ukehi::GoalBinder;

    fn forall(x: &Bv, body: Term) -> Term {
        Term::Forall(x.clone(), Carrier::Int, Box::new(body))
    }

    #[test]
    fn antecedent_read_instantiation_preserves_its_range_and_ignores_other_lists() {
        let (data, other, i, j) = (
            Bv::new("data"),
            Bv::new("other"),
            Bv::new("i"),
            Bv::new("j"),
        );
        let list = Carrier::List(Box::new(Carrier::Int));
        let template = |k: Term| imp(lt(k.clone(), int(4)), lt(seq_get(data.var(), k), int(128)));
        let universal = forall(&j, template(j.var()));
        let mut g = goal(
            &[(&data, list.clone()), (&other, list), (&i, Carrier::Int)],
            &[
                lt(int(200), seq_get(other.var(), i.var())),
                universal.clone(),
            ],
            Term::False,
        );
        assert!(!branch_reads(&mut g, 1).unwrap());
        g.hyps[0].term = lt(int(200), seq_get(data.var(), i.var()));
        assert!(branch_reads(&mut g, 1).unwrap());
        assert_eq!(g.hyps.last().unwrap().term, template(i.var()));
        let old = forall(
            &j,
            imp(
                lt(j.var(), int(4)),
                eq(seq_get(data.var(), j.var()), int(0)),
            ),
        );
        g.hyps = vec![Hyp {
            term: old,
            origin: "prior".into(),
        }];
        g.claim = eq(seq_get(data.var(), i.var()), int(0));
        point_observation(&mut g, i.id).unwrap();
        assert_eq!(
            g.hyps[1].term,
            imp(
                lt(i.var(), int(4)),
                eq(seq_get(data.var(), i.var()), int(0))
            )
        );
    }

    #[test]
    fn the_first_instance_stays_conditional_and_an_empty_range_is_vacuous() {
        let i = Bv::new("i");
        let flag = Bv::new("p");
        let predicate = |lo: i128, hi: i128| {
            forall(
                &i,
                imp(
                    ukehi::term::and(le(int(lo), i.var()), lt(i.var(), int(hi))),
                    eq(i.var(), int(3)),
                ),
            )
        };
        for (lo, hi, truth) in [(1, 1, true), (2, 1, true), (1, 2, false), (3, 4, true)] {
            let term = predicate(lo, hi);
            let relation = ukehi::term::infix(Op::Iff, flag.var(), term.clone());
            let mut g = goal(&[(&flag, Carrier::Prop)], &[relation], Term::False);
            bounded_endpoints(&mut g).unwrap();
            assert_eq!(g.hyps.len(), 3);
            let Term::Infix(Op::Imp, antecedent, instance) = &g.hyps[1].term else {
                panic!("unguarded instance")
            };
            assert_eq!(antecedent.as_ref(), &term);
            assert_eq!(
                instance.as_ref(),
                &imp(
                    ukehi::term::and(le(int(lo), int(lo)), lt(int(lo), int(hi))),
                    eq(int(lo), int(3))
                )
            );
            assert_eq!(g.hyps[2].term, imp(le(int(hi), int(lo)), term.clone()));
            // In the concrete interpretation of this predicate, both added
            // implications hold whether the surrounding flag is true or false.
            assert_eq!(truth, (lo..hi).all(|value| value == 3));
            assert!(!truth || lo >= hi || lo == 3);
            assert!(hi > lo || truth);
        }
        let locals_in_bound = forall(
            &i,
            imp(
                ukehi::term::and(le(i.var(), i.var()), lt(i.var(), int(4))),
                Term::False,
            ),
        );
        let mut g = goal(&[], &[locals_in_bound], Term::False);
        bounded_endpoints(&mut g).unwrap();
        assert_eq!(g.hyps.len(), 1);
    }

    fn goal(binders: &[(&Bv, Carrier)], hyps: &[Term], claim: Term) -> Goal {
        Goal {
            binders: binders
                .iter()
                .map(|(b, c)| GoalBinder {
                    bv: (*b).clone(),
                    carrier: c.clone(),
                    source: String::new(),
                })
                .collect(),
            hyps: hyps
                .iter()
                .map(|t| Hyp {
                    origin: String::new(),
                    term: t.clone(),
                })
                .collect(),
            claim,
        }
    }

    #[test]
    fn a_read_selects_its_index_and_keeps_the_guard_and_outer_binding() {
        let i = Bv::new("i");
        let k = Bv::new("i");
        let a = Bv::new("a");
        let binders = [
            (&a, Carrier::List(Box::new(Carrier::Int))),
            (&i, Carrier::Int),
        ];
        let body = imp(le(int(0), k.var()), eq(seq_get(a.var(), k.var()), i.var()));
        let claim = eq(seq_get(a.var(), i.var()), int(9));
        let mut g = goal(&binders, &[forall(&k, body)], claim);
        extend(&mut g).unwrap();
        assert_eq!(g.hyps.len(), 2);
        assert_eq!(
            g.hyps[1].term,
            imp(le(int(0), i.var()), eq(seq_get(a.var(), i.var()), i.var()))
        );
    }

    #[test]
    fn a_counterexample_outside_the_guard_survives_instantiation() {
        let k = Bv::new("k");
        let x = Bv::new("x");
        let impossible = le(k.var(), infix(Op::Sub, k.var(), int(1)));
        let prem = forall(&k, imp(impossible, le(int(0), x.var())));
        let mut g = goal(&[(&x, Carrier::Int)], &[prem], le(int(0), x.var()));
        // The range is empty, so x=-1 satisfies the premise and falsifies the claim.
        extend(&mut g).unwrap();
        let branches = super::super::lower::lower(&g).unwrap();
        assert!(branches
            .iter()
            .any(|rows| rows.iter().all(|row| row[0] - row[1] >= 0)));
    }

    #[test]
    fn a_literal_from_the_claim_can_discharge_an_applicable_guard() {
        let k = Bv::new("k");
        let x = Bv::new("x");
        let conclusion = le(int(7), x.var());
        let premise = forall(&k, imp(eq(k.var(), int(7)), le(k.var(), x.var())));
        let mut g = goal(&[(&x, Carrier::Int)], &[premise], conclusion);
        let accepted = |goal: &Goal| {
            super::super::lower::lower(goal)
                .unwrap()
                .iter()
                .all(|rows| {
                    super::super::search::refute(rows)
                        .is_some_and(|weights| super::super::kernel::check(rows, &weights).unwrap())
                })
        };
        assert!(!accepted(&g));
        extend(&mut g).unwrap();
        assert!(accepted(&g));
    }

    #[test]
    fn ordered_reads_specialize_both_indices_and_preserve_all_guards() {
        let a = Bv::new("a");
        let i = Bv::new("index");
        let j = Bv::new("index");
        let at = |index| seq_get(a.var(), index);
        let sorted = forall(
            &i,
            imp(
                le(int(0), i.var()),
                forall(
                    &j,
                    imp(
                        le(i.var(), j.var()),
                        imp(lt(j.var(), int(4)), le(at(i.var()), at(j.var()))),
                    ),
                ),
            ),
        );
        let binders = [(&a, Carrier::List(Box::new(Carrier::Int)))];
        for (op, index, neighbor, expected) in [
            (Op::Lt, 1, 2, true),
            (Op::Gt, 2, 1, true),
            // The order is reversed, the first index lies outside the lower
            // guard, or the second index lies outside the upper guard.
            (Op::Lt, 3, 2, false),
            (Op::Lt, -1, 2, false),
            (Op::Gt, 4, 1, false),
        ] {
            let threshold = if index == -1 { 0 } else { 9 };
            let fact = infix(op, at(int(neighbor)), int(threshold));
            let claim = infix(op, at(int(index)), int(threshold));
            let mut g = goal(&binders, &[sorted.clone(), fact], claim);
            extend(&mut g).unwrap();
            let (x, y) = if op == Op::Lt {
                (index, neighbor)
            } else {
                (neighbor, index)
            };
            assert_eq!(g.hyps.len(), 3);
            assert_eq!(
                g.hyps[2].term,
                imp(
                    le(int(0), int(x)),
                    imp(
                        le(int(x), int(y)),
                        imp(lt(int(y), int(4)), le(at(int(x)), at(int(y))))
                    )
                )
            );
            super::super::reads::normalize(&mut g).unwrap();
            let proved = super::super::lower::lower(&g).unwrap().iter().all(|rows| {
                super::super::search::refute(rows)
                    .is_some_and(|w| super::super::kernel::check(rows, &w).unwrap())
            });
            assert_eq!(proved, expected, "{op:?} {index} {neighbor}");
        }
    }

    #[test]
    fn nested_binders_cannot_capture_outer_indices_or_escape_their_guard() {
        let a = Bv::new("a");
        let outer = Bv::new("index");
        let i = Bv::new("index");
        let j = Bv::new("index");
        let at = |k| seq_get(a.var(), k);
        let binds = [
            (&a, Carrier::List(Box::new(Carrier::Int))),
            (&outer, Carrier::Int),
        ];
        let test = |inner: &Bv, guard| {
            let premise = forall(
                &i,
                imp(guard, forall(inner, le(at(i.var()), at(inner.var())))),
            );
            let mid = lt(at(int(2)), int(6));
            let mut g = goal(&binds, &[premise, mid], lt(at(outer.var()), int(6)));
            assert!(extend(&mut g).is_err());
            assert_eq!(g.hyps.len(), 2);
        };
        test(&outer, Term::True);
        test(&j, le(j.var(), i.var()));
    }

    #[test]
    fn ignores_negation_and_arbitrary_nested_templates() {
        let k = Bv::new("k");
        let i = Bv::new("k");
        let eq0 = eq(k.var(), int(0));
        let negative = Term::Not(Box::new(forall(&k, eq0.clone())));
        let nested = forall(&k, forall(&i, eq(i.var(), k.var())));
        let mut g = goal(&[], &[negative, nested], eq(int(1), int(0)));
        extend(&mut g).unwrap();
        assert_eq!(g.hyps.len(), 2);
        let mut collision = goal(
            &[(&k, Carrier::Int)],
            &[forall(&k, eq0)],
            eq(k.var(), int(0)),
        );
        assert!(extend(&mut collision).is_err());
        assert_eq!(collision.hyps.len(), 1);
    }
}
