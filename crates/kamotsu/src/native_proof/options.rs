//! Eliminate integer options in regenerated terms. For an arbitrary Option Int,
//! choose its actual tag and (if present) its actual payload. The fresh payload
//! on the None branch is irrelevant to equality and to pattern matching.
use std::collections::{BTreeMap, BTreeSet};
use ukehi::term::{and, eq, imp, int, not, Bid, Bv, Carrier, Op, Pat, Term};
use ukehi::{Goal, GoalBinder};

const MAX_VISITS: usize = 65_536;
const MAX_DEPTH: usize = 128;
const MAX_PAIRS: usize = 32;
const MAX_PAYLOAD: usize = 32;
const LIMIT: &str = "native proof limit: option simplification";
type Result<T> = std::result::Result<T, String>;

#[derive(Clone)]
struct Parts {
    tag: Term,   // Bool
    value: Term, // Int, meaningful only for Some
}

fn none() -> Parts {
    Parts {
        tag: Term::BFalse,
        value: int(0),
    }
}
fn some(value: Term) -> Parts {
    Parts {
        tag: Term::BTrue,
        value,
    }
}

fn tag_is_true(tag: &Term) -> Term {
    match tag {
        Term::BFalse => Term::False,
        Term::BTrue => Term::True,
        _ => eq(tag.clone(), Term::BTrue),
    }
}

fn equality(a: Parts, b: Parts) -> Term {
    match (&a.tag, &b.tag) {
        (Term::BFalse, _) => not(tag_is_true(&b.tag)),
        (_, Term::BFalse) => not(tag_is_true(&a.tag)),
        (Term::BTrue, Term::BTrue) => eq(a.value, b.value),
        (Term::BTrue, _) => and(tag_is_true(&b.tag), eq(a.value, b.value)),
        (_, Term::BTrue) => and(tag_is_true(&a.tag), eq(a.value, b.value)),
        _ => and(
            eq(a.tag.clone(), b.tag),
            imp(tag_is_true(&a.tag), eq(a.value, b.value)),
        ),
    }
}

struct Options {
    // Active names include the surrounding generated goal, nested typed
    // binders, and pattern variables currently being substituted.
    active: BTreeSet<Bid>,
    integers: BTreeSet<Bid>,
    option_vars: BTreeSet<Bid>,
    known: BTreeMap<Bid, Parts>,
    pairs: BTreeMap<Bid, Parts>,
    replacements: BTreeMap<Bid, Term>,
    fresh: Vec<GoalBinder>,
    remaining: usize,
}

impl Options {
    fn visit(&mut self, depth: usize) -> Result<()> {
        if depth > MAX_DEPTH || self.remaining == 0 {
            return Err(LIMIT.into());
        }
        self.remaining -= 1;
        Ok(())
    }

    // Only copy small integer expressions with known types and scoped free
    // variables. Substitution can never introduce a new binder.
    fn integer(&self, t: &Term, budget: &mut usize) -> bool {
        if *budget == 0 {
            return false;
        }
        *budget -= 1;
        match t {
            Term::Int(n) => i128::try_from(n).is_ok(),
            Term::Var(id) => self.integers.contains(id),
            Term::Neg(x) => self.integer(x, budget),
            Term::Infix(Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Mod, a, b) => {
                self.integer(a, budget) && self.integer(b, budget)
            }
            Term::App(f, args) if matches!(f.as_ref(), Term::Const("Int.tdiv" | "Int.tmod")) => {
                args.len() == 2 && args.iter().all(|arg| self.integer(arg, budget))
            }
            _ => false,
        }
    }

    fn literal(&mut self, t: &Term) -> Result<Option<Parts>> {
        match t {
            Term::NoneLit(Carrier::Int) => Ok(Some(none())),
            Term::App(f, args) if matches!(f.as_ref(), Term::Const("some")) && args.len() == 1 => {
                let mut available = MAX_PAYLOAD;
                let valid = self.integer(&args[0], &mut available);
                self.remaining = self
                    .remaining
                    .checked_sub(MAX_PAYLOAD - available)
                    .ok_or(LIMIT)?;
                Ok(valid.then(|| some(args[0].clone())))
            }
            _ => Ok(None),
        }
    }

    fn parts(&mut self, t: &Term) -> Result<Option<Parts>> {
        let Term::Var(id) = t else {
            return self.literal(t);
        };
        if !self.option_vars.contains(id) {
            return Ok(None);
        }
        if let Some(parts) = self.known.get(id).or_else(|| self.pairs.get(id)) {
            return Ok(Some(parts.clone()));
        }
        if self.pairs.len() >= MAX_PAIRS {
            return Err(LIMIT.into());
        }
        let tag = Bv::new("present");
        let payload = Bv::new("payload");
        let parts = Parts {
            tag: tag.var(),
            value: payload.var(),
        };
        self.integers.insert(payload.id);
        for (bv, carrier) in [(tag, Carrier::Bool), (payload, Carrier::Int)] {
            if !self.active.insert(bv.id) {
                return Err("fresh option variable collides with an active binder".into());
            }
            self.fresh.push(GoalBinder {
                bv,
                carrier,
                source: "option constructor".into(),
            });
        }
        self.pairs.insert(*id, parts.clone());
        Ok(Some(parts))
    }

    fn enter(&mut self, id: Bid, is_int: bool) -> Result<()> {
        // Ukehi assigns globally unique binder identities. Reject reuse; an
        // inserted outer payload can therefore never become captured locally.
        if !self.active.insert(id) {
            return Err("option simplification encountered a colliding binder identity".into());
        }
        if is_int {
            self.integers.insert(id);
        }
        Ok(())
    }
    fn leave(&mut self, id: Bid) {
        self.active.remove(&id);
        self.integers.remove(&id);
        self.replacements.remove(&id);
    }

    fn branch(
        &mut self,
        pat: &Pat,
        term: &mut Term,
        parts: &Parts,
        prop: bool,
        depth: usize,
    ) -> Result<()> {
        if let Pat::Some(Some(b)) = pat {
            self.enter(b.id, true)?;
            self.replacements.insert(b.id, parts.value.clone());
            let result = self.rewrite(term, prop, depth + 1);
            self.leave(b.id);
            result
        } else {
            self.rewrite(term, prop, depth + 1)
        }
    }

    // Ukehi's well-formedness guard for Option is ∀ x, o = some x → P(x).
    // The None case is vacuous; the Some case checks exactly its one payload.
    // Inspect o before entering x so a dependent scrutinee cannot qualify.
    fn payload_guard(
        &mut self,
        subject: &Term,
        binder: Bid,
        depth: usize,
    ) -> Result<Option<Parts>> {
        let Term::Infix(Op::Eq, lhs, rhs) = subject else {
            return Ok(None);
        };
        for (candidate, pattern) in [(lhs, rhs), (rhs, lhs)] {
            if let Term::App(head, args) = pattern.as_ref() {
                if matches!(head.as_ref(), Term::Const("some"))
                    && matches!(args.as_slice(), [Term::Var(id)] if *id == binder)
                {
                    let Some(mut parts) = self.parts(candidate)? else {
                        return Ok(None);
                    };
                    self.rewrite(&mut parts.value, false, depth + 1)?;
                    return Ok(Some(parts));
                }
            }
        }
        Ok(None)
    }

    fn rewrite(&mut self, t: &mut Term, prop: bool, depth: usize) -> Result<()> {
        self.visit(depth)?;
        let next = depth + 1;
        match t {
            Term::Var(id) => {
                if let Some(v) = self.replacements.get(id) {
                    self.remaining = self.remaining.checked_sub(MAX_PAYLOAD).ok_or(LIMIT)?;
                    *t = v.clone();
                }
            }
            Term::Match(subject, arms) => {
                self.rewrite(subject, false, next)?;
                let parts = self.parts(subject)?;
                // Match only exhaustive, unambiguous option patterns. A final
                // wildcard complements the first constructor in source order.
                let indices = match &arms[..] {
                    [(Pat::Some(_), _), (Pat::None | Pat::Wild, _)] => Some((0, 1)),
                    [(Pat::None, _), (Pat::Some(_) | Pat::Wild, _)] => Some((1, 0)),
                    _ => None,
                };
                if let (Some(parts), Some((si, ni))) = (parts, indices) {
                    let chosen = match &parts.tag {
                        Term::BTrue => Some(si),
                        Term::BFalse => Some(ni),
                        _ => None,
                    };
                    if let Some(i) = chosen {
                        let (pat, mut body) = arms.swap_remove(i);
                        self.branch(&pat, &mut body, &parts, prop, depth)?;
                        *t = body;
                        return Ok(());
                    }
                    let mut take = |i: usize| {
                        let (pat, term) = &mut arms[i];
                        self.branch(pat, term, &parts, prop, depth)?;
                        Ok::<_, String>(std::mem::replace(term, Term::Unit))
                    };
                    let yes = take(si)?;
                    let no = take(ni)?;
                    let tag = tag_is_true(&parts.tag);
                    *t = if prop {
                        and(imp(tag.clone(), yes), imp(not(tag), no))
                    } else {
                        Term::Ite(Box::new(tag), Box::new(yes), Box::new(no))
                    };
                    return Ok(());
                }
                // An unreduced match within a selected branch can still refer
                // to its outer pattern variable. Traverse every arm in scope.
                for (pat, body) in arms {
                    if let Pat::Some(Some(b)) = pat {
                        self.enter(b.id, false)?;
                        self.rewrite(body, prop, next)?;
                        self.leave(b.id);
                    } else {
                        self.rewrite(body, prop, next)?;
                    }
                }
            }
            Term::Infix(op, a, b) => {
                let sub_prop = matches!(op, Op::And | Op::Or | Op::Imp | Op::Iff);
                self.rewrite(a, sub_prop, next)?;
                self.rewrite(b, sub_prop, next)?;
                if matches!(op, Op::Eq | Op::Ne) {
                    if let (Some(a), Some(b)) = (self.parts(a)?, self.parts(b)?) {
                        let equal = equality(a, b);
                        *t = if *op == Op::Eq { equal } else { not(equal) };
                    }
                }
            }
            Term::App(f, args) => {
                self.rewrite(f, false, next)?;
                let prop_arg = matches!(f.as_ref(), Term::Const("decide" | "Makoto.toBool"));
                for a in args.iter_mut() {
                    self.rewrite(a, prop_arg, next)?;
                }
                if matches!(f.as_ref(), Term::Const("Option.isSome")) {
                    if let [arg] = args.as_slice() {
                        if let Some(parts) = self.parts(arg)? {
                            *t = parts.tag;
                        }
                    }
                }
            }
            Term::Forall(b, Carrier::Int, body)
                if matches!(body.as_ref(), Term::Infix(Op::Imp, ..)) =>
            {
                let Term::Infix(Op::Imp, premise, consequence) = body.as_mut() else {
                    unreachable!()
                };
                if self.active.contains(&b.id) {
                    return Err("quantified option payload collides with an active binder".into());
                }
                if let Some(parts) = self.payload_guard(premise, b.id, depth)? {
                    if matches!(parts.tag, Term::BFalse) {
                        *t = Term::True;
                    } else {
                        self.enter(b.id, true)?;
                        self.replacements.insert(b.id, parts.value);
                        self.rewrite(consequence, true, next)?;
                        self.leave(b.id);
                        let claim = std::mem::replace(consequence.as_mut(), Term::True);
                        *t = if matches!(parts.tag, Term::BTrue) {
                            claim
                        } else {
                            imp(tag_is_true(&parts.tag), claim)
                        };
                    }
                } else {
                    self.enter(b.id, true)?;
                    self.rewrite(body, true, next)?;
                    self.leave(b.id);
                }
            }
            Term::Forall(b, c, body) | Term::Exists(b, c, body) => {
                self.enter(b.id, *c == Carrier::Int)?;
                self.rewrite(body, true, next)?;
                self.leave(b.id);
            }
            Term::Let(b, c, val, body) => {
                self.rewrite(val, *c == Carrier::Prop, next)?;
                self.enter(b.id, *c == Carrier::Int)?;
                self.rewrite(body, prop, next)?;
                self.leave(b.id);
            }
            Term::Dite(b, c, a, z) | Term::CDite(_, b, c, a, z) => {
                self.rewrite(c, true, next)?;
                self.enter(b.id, false)?;
                self.rewrite(a, prop, next)?;
                self.rewrite(z, prop, next)?;
                self.leave(b.id);
            }
            Term::Ite(c, a, b) | Term::CIte(_, c, a, b) => {
                self.rewrite(c, true, next)?;
                self.rewrite(a, prop, next)?;
                self.rewrite(b, prop, next)?;
            }
            Term::Not(x) => self.rewrite(x, true, next)?,
            Term::Neg(x) | Term::BNot(x) | Term::Proj(x, _) => self.rewrite(x, false, next)?,
            Term::ListLit(_, xs) => {
                for x in xs {
                    self.rewrite(x, false, next)?;
                }
            }
            Term::StructLit(_, fs) => {
                for (_, x) in fs {
                    self.rewrite(x, false, next)?;
                }
            }
            Term::StructUpdate(x, _, y) => {
                self.rewrite(x, false, next)?;
                self.rewrite(y, false, next)?;
            }
            Term::Const(_)
            | Term::Hole
            | Term::Ctor { .. }
            | Term::SpecFn { .. }
            | Term::Int(_)
            | Term::Nat(_)
            | Term::True
            | Term::False
            | Term::BTrue
            | Term::BFalse
            | Term::Unit
            | Term::Type(_)
            | Term::NoneLit(_) => {}
        }
        Ok(())
    }

    fn fact(&mut self, premise: &Term) -> Result<Option<(Bid, Parts)>> {
        let Term::Infix(Op::Eq, a, b) = premise else {
            return Ok(None);
        };
        for (var, value) in [(a, b), (b, a)] {
            if let Term::Var(id) = var.as_ref() {
                if self.option_vars.contains(id) {
                    if let Some(parts) = self.literal(value)? {
                        return Ok(Some((*id, parts)));
                    }
                }
            }
        }
        Ok(None)
    }
}

pub(super) fn simplify(goal: &mut Goal) -> Result<()> {
    if goal.binders.len() > 4096 || goal.hyps.len() > 128 {
        return Err(LIMIT.into());
    }
    let mut options = Options {
        active: BTreeSet::new(),
        integers: BTreeSet::new(),
        option_vars: BTreeSet::new(),
        known: BTreeMap::new(),
        pairs: BTreeMap::new(),
        replacements: BTreeMap::new(),
        fresh: vec![],
        remaining: MAX_VISITS,
    };
    for b in &goal.binders {
        options.enter(b.bv.id, b.carrier == Carrier::Int)?;
        if matches!(&b.carrier,Carrier::Option(e) if **e==Carrier::Int) {
            options.option_vars.insert(b.bv.id);
        }
    }
    for h in &mut goal.hyps {
        let fact = options.fact(&h.term)?;
        options.rewrite(&mut h.term, true, 0)?;
        if let Some((id, parts)) = fact {
            options.known.entry(id).or_insert(parts);
        }
    }
    options.rewrite(&mut goal.claim, true, 0)?;
    if goal.binders.len() + options.fresh.len() > 4096 {
        return Err(LIMIT.into());
    }
    goal.binders.extend(options.fresh);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native_proof::{closed, kernel, lower, search};
    use ukehi::term::{app1, infix, seq_len, Bv};
    use ukehi::Hyp;

    fn opt() -> Carrier {
        Carrier::Option(Box::new(Carrier::Int))
    }
    fn value(x: Term) -> Term {
        app1("some", x)
    }
    fn empty() -> Term {
        Term::NoneLit(Carrier::Int)
    }
    fn goal(vars: &[(&Bv, Carrier)], premises: Vec<Term>, claim: Term) -> Goal {
        Goal {
            binders: vars
                .iter()
                .map(|(b, c)| GoalBinder {
                    bv: (*b).clone(),
                    carrier: c.clone(),
                    source: String::new(),
                })
                .collect(),
            hyps: premises
                .into_iter()
                .map(|term| Hyp {
                    term,
                    origin: String::new(),
                })
                .collect(),
            claim,
        }
    }
    fn accepted(mut g: Goal) -> bool {
        simplify(&mut g).unwrap();
        closed::simplify(&mut g).unwrap();
        lower::lower(&g)
            .unwrap()
            .iter()
            .all(|rows| search::refute(rows).is_some_and(|w| kernel::check(rows, &w).unwrap()))
    }
    fn with_match(scrutinee: Term, payload: &Bv, present: Term, absent: Term) -> Term {
        Term::Match(
            Box::new(scrutinee),
            vec![
                (Pat::Some(Some(payload.clone())), present),
                (Pat::None, absent),
            ],
        )
    }

    #[test]
    fn symbolic_option_data_matches_use_the_tag_and_real_payload() {
        let o = Bv::new("o");
        let x = Bv::new("x");
        let result = with_match(o.var(), &x, x.var(), int(-1));
        let mut base = goal(&[(&o, opt())], vec![], eq(result.clone(), int(-1)));
        simplify(&mut base).unwrap();
        assert!(
            matches!(base.claim,Term::Infix(Op::Eq,ref a,_) if matches!(a.as_ref(),Term::Ite(..)))
        );
        super::super::conditionals::normalize(&mut base).unwrap();
        assert!(lower::lower(&base)
            .unwrap()
            .iter()
            .any(|r| search::refute(r).is_none()));
        assert!(accepted(goal(
            &[(&o, opt())],
            vec![eq(o.var(), value(int(17)))],
            eq(result.clone(), int(17))
        )));
        assert!(accepted(goal(
            &[(&o, opt())],
            vec![eq(o.var(), empty())],
            eq(result, int(-1))
        )));
    }

    #[test]
    fn constructors_are_disjoint_and_some_is_injective() {
        assert!(accepted(goal(
            &[],
            vec![],
            infix(Op::Ne, empty(), value(int(0)))
        )));
        assert!(!accepted(goal(&[], vec![], eq(empty(), value(int(0))))));
        assert!(accepted(goal(
            &[],
            vec![],
            eq(value(int(3)), value(int(3)))
        )));
        assert!(!accepted(goal(
            &[],
            vec![],
            eq(value(int(3)), value(int(4)))
        )));
        assert!(accepted(goal(
            &[],
            vec![],
            eq(app1("Option.isSome", empty()), Term::BFalse)
        )));
        let alias = Bv::new("o");
        let x = Bv::new("x");
        let claim = with_match(alias.var(), &x, eq(x.var(), int(8)), Term::False);
        let vars = [(&alias, opt())];
        assert!(accepted(goal(
            &vars,
            vec![eq(value(int(8)), alias.var())],
            claim.clone()
        )));
        assert!(!accepted(goal(
            &vars,
            vec![eq(alias.var(), value(int(7)))],
            claim.clone()
        )));
        assert!(!accepted(goal(
            &vars,
            vec![imp(Term::False, eq(alias.var(), value(int(8))))],
            claim
        )));
    }

    #[test]
    fn arbitrary_options_compare_payloads_only_when_present() {
        let a = Bv::new("a");
        let b = Bv::new("b");
        let x = Bv::new("x");
        let vars = [(&a, opt()), (&b, opt())];
        let none_a = eq(app1("Option.isSome", a.var()), Term::BFalse);
        let none_b = eq(app1("Option.isSome", b.var()), Term::BFalse);
        assert!(accepted(goal(
            &vars,
            vec![none_a.clone(), none_b.clone()],
            eq(a.var(), b.var())
        )));
        assert!(!accepted(goal(&vars, vec![none_a], eq(a.var(), b.var()))));
        assert!(accepted(goal(
            &vars,
            vec![eq(a.var(), b.var()), eq(b.var(), value(int(4)))],
            with_match(a.var(), &x, eq(x.var(), int(4)), Term::False)
        )));
        assert!(!accepted(goal(
            &vars,
            vec![eq(a.var(), value(int(2))), eq(b.var(), value(int(5)))],
            eq(a.var(), b.var())
        )));
        // None selects an arm regardless of the value of the fresh payload.
        assert!(accepted(goal(
            &vars,
            vec![none_b],
            with_match(b.var(), &x, Term::False, Term::True)
        )));
    }

    #[test]
    fn substitution_respects_nested_binders_and_payload_types() {
        let x = Bv::new("x");
        let x_in = Bv::new("x");
        let outer = Bv::new("x");
        let captured = with_match(
            value(outer.var()),
            &x,
            Term::Forall(
                outer.clone(),
                Carrier::Int,
                Box::new(eq(x.var(), outer.var())),
            ),
            Term::False,
        );
        assert!(simplify(&mut goal(&[(&outer, Carrier::Int)], vec![], captured)).is_err());
        let inner = Term::Forall(
            x_in.clone(),
            Carrier::Int,
            Box::new(eq(x.var(), x_in.var())),
        );
        let mut g = goal(
            &[(&outer, Carrier::Int)],
            vec![],
            with_match(value(outer.var()), &x, inner, Term::False),
        );
        simplify(&mut g).unwrap();
        assert_eq!(
            g.claim,
            Term::Forall(
                x_in.clone(),
                Carrier::Int,
                Box::new(eq(outer.var(), x_in.var()))
            )
        );
        let unknown = with_match(value(Term::BTrue), &x, Term::True, Term::False);
        let mut g = goal(&[], vec![], unknown.clone());
        simplify(&mut g).unwrap();
        assert_eq!(g.claim, unknown);
        let original = eq(seq_len(value(int(3))), int(1));
        let mut g = goal(&[], vec![], original.clone());
        simplify(&mut g).unwrap();
        assert_eq!(g.claim, original);
    }
    #[test]
    fn quantified_payload_guard_requires_a_fixed_option_and_checks_its_actual_value() {
        let a = Bv::new("a");
        let x = Bv::new("x");
        let forall = |premise, predicate| {
            Term::Forall(x.clone(), Carrier::Int, Box::new(imp(premise, predicate)))
        };
        let test = forall(eq(a.var(), value(x.var())), eq(x.var(), int(4)));
        let vars = [(&a, opt())];
        assert!(accepted(goal(
            &vars,
            vec![eq(a.var(), empty())],
            test.clone()
        )));
        assert!(accepted(goal(
            &vars,
            vec![eq(a.var(), value(int(4)))],
            test.clone()
        )));
        assert!(!accepted(goal(
            &vars,
            vec![eq(a.var(), value(int(3)))],
            test
        )));
        // The left option also depends on x, so treating it as a single fixed
        // payload would be unsound.
        let dependent = forall(eq(value(x.var()), value(x.var())), eq(x.var(), int(4)));
        let mut g = goal(&[], vec![], dependent);
        simplify(&mut g).unwrap();
        assert!(matches!(g.claim, Term::Forall(..)));
    }
}
