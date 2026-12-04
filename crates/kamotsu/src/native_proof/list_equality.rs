//! Compare the integer lists observed in an outer scope. Give equal concrete
//! lists the same integer identity, and distinct concrete lists different
//! identities. For every compared pair of equal length that differs, one
//! index witnesses the differing elements. Any concrete counterexample can
//! therefore extend to a counterexample of the generated formula.
use std::collections::{BTreeSet, HashMap};
use ukehi::term::{
    and, eq, imp, infix, int, le, lt, not, seq_get, seq_len, Bid, Bv, Carrier, Op, Term,
};
use ukehi::{Goal, GoalBinder, Hyp};

const LIMIT: &str = "native proof limit: sequence equality";
const MAX_TERMS: usize = 64;
const MAX_PAIRS: usize = 32;
type R<T> = Result<T, String>;

struct Lists {
    lists: BTreeSet<Bid>,
    integers: BTreeSet<Bid>,
    outer: BTreeSet<Bid>,
    terms: HashMap<Term, Bv>,
    pairs: BTreeSet<(Bid, Bid)>,
    new: Vec<GoalBinder>,
    differences: Vec<Bid>,
    facts: Vec<Hyp>,
    work: usize,
}

fn args<'a>(t: &'a Term, name: &str) -> Option<&'a [Term]> {
    match t {
        Term::App(f, xs) if matches!(f.as_ref(),Term::Const(n) if *n==name) => Some(xs),
        _ => None,
    }
}

impl Lists {
    fn eligible(&self, t: &Term, depth: usize) -> bool {
        if depth > 32 {
            return false;
        }
        match t {
            Term::Var(i) => self.lists.contains(i),
            Term::ListLit(Carrier::Int, _) => true,
            Term::CIte(Carrier::List(c), _, a, b) if **c == Carrier::Int => {
                self.eligible(a, depth + 1) && self.eligible(b, depth + 1)
            }
            Term::Ite(_, a, b) => self.eligible(a, depth + 1) && self.eligible(b, depth + 1),
            Term::App(f, xs) => match (f.as_ref(), xs.as_slice()) {
                (Term::Const("List.replicate"), [Term::Nat(n), v]) => {
                    i128::try_from(n).is_ok_and(|n| n >= 0)
                        && (matches!(v, Term::Int(_))
                            || matches!(v,Term::Var(i) if self.integers.contains(i)))
                }
                (Term::Const("Makoto.Seq.update" | "Makoto.Seq.subrange"), [s, _, _])
                | (Term::Const("Makoto.Seq.push"), [s, _]) => self.eligible(s, depth + 1),
                (Term::Const("Makoto.Seq.concat"), [a, b]) => {
                    self.eligible(a, depth + 1) && self.eligible(b, depth + 1)
                }
                _ => false,
            },
            _ => false,
        }
    }

    fn small(&self, t: &Term, left: &mut usize) -> bool {
        if *left == 0 {
            return false;
        }
        *left -= 1;
        let mut ch = |v: &Term| self.small(v, left);
        match t {
            Term::Var(i) => self.outer.contains(i),
            Term::Int(_)
            | Term::Nat(_)
            | Term::Const(_)
            | Term::BTrue
            | Term::BFalse
            | Term::True
            | Term::False => true,
            Term::CIte(_, c, a, b) | Term::Ite(c, a, b) => ch(c) && ch(a) && ch(b),
            Term::Not(x) | Term::BNot(x) => ch(x),
            Term::Infix(_, a, b) => ch(a) && ch(b),
            Term::Neg(x) => ch(x),
            Term::App(f, x) => ch(f) && x.iter().all(ch),
            Term::ListLit(_, xs) => xs.iter().all(ch),
            _ => false,
        }
    }
    fn fact(&mut self, term: Term) {
        self.facts.push(Hyp {
            term,
            origin: "integer list equality".into(),
        });
    }
    fn fresh(&mut self, name: &str) -> Bv {
        let b = Bv::new(name);
        self.new.push(GoalBinder {
            bv: b.clone(),
            carrier: Carrier::Int,
            source: name.into(),
        });
        b
    }
    fn identity(&mut self, s: &Term) -> R<Bv> {
        if let Some(v) = self.terms.get(s) {
            return Ok(v.clone());
        }
        if self.terms.len() >= MAX_TERMS {
            return Err(LIMIT.into());
        }
        let b = self.fresh("list_identity");
        self.terms.insert(s.clone(), b.clone());
        Ok(b)
    }
    fn equal(&mut self, a: &Term, b: &Term, claim: bool) -> R<Option<Term>> {
        if !self.eligible(a, 0)
            || !self.eligible(b, 0)
            || !self.small(a, &mut 192)
            || !self.small(b, &mut 192)
        {
            return Ok(None);
        }
        if a == b {
            return Ok(Some(Term::True));
        }
        self.work = self.work.checked_sub(1).ok_or(LIMIT)?;
        // For equal lengths, a nonempty replicate is determined by its
        // repeated element. At zero length the element is unobservable.
        let rep = |s: &Term| {
            if let Some([Term::Nat(n), v]) = args(s, "List.replicate") {
                Some((n.clone(), v.clone()))
            } else {
                None
            }
        };
        if let (Some((n, x)), Some((m, y))) = (rep(a), rep(b)) {
            return Ok(Some(if n != m {
                Term::False
            } else if n == 0.into() {
                Term::True
            } else {
                eq(x, y)
            }));
        }
        for (fixed, other) in [(a, b), (b, a)] {
            if let (Some((n, v)), Term::ListLit(_, xs)) = (rep(fixed), other) {
                return Ok(Some(if n == xs.len().into() {
                    ukehi::term::conj(xs.iter().map(|x| eq(x.clone(), v.clone())).collect())
                } else {
                    Term::False
                }));
            }
            if let Term::Ite(c, yes, no) | Term::CIte(_, c, yes, no) = fixed {
                if let (Some(a), Some(b)) = (
                    self.equal(yes, other, claim)?,
                    self.equal(no, other, claim)?,
                ) {
                    return Ok(Some(and(imp((**c).clone(), a), imp(not((**c).clone()), b))));
                }
            }
        }
        // Equality with one's own point update uses exactly the three cases
        // of the pinned List.set operation, including negative indices.
        for (s, w) in [(a, b), (b, a)] {
            if let Some([base, i, v]) = args(w, "Makoto.Seq.update") {
                if base == s {
                    return Ok(Some(ukehi::term::disj(vec![
                        lt(i.clone(), int(0)),
                        le(seq_len(s.clone()), i.clone()),
                        eq(seq_get(s.clone(), i.clone()), v.clone()),
                    ])));
                }
            }
        }
        if let (Term::ListLit(_, xs), Term::ListLit(_, ys)) = (a, b) {
            if xs.len() != ys.len() {
                return Ok(Some(Term::False));
            }
            return Ok(Some(ukehi::term::conj(
                xs.iter()
                    .zip(ys)
                    .map(|(x, y)| eq(x.clone(), y.clone()))
                    .collect(),
            )));
        }
        let ai = self.identity(a)?;
        let bi = self.identity(b)?;
        let equal = eq(ai.var(), bi.var());
        // Keying equalities by outer list identities avoids using the
        // allocation order of process-global binder IDs to emit facts.
        let pair = (ai.id.min(bi.id), ai.id.max(bi.id));
        if self.pairs.insert(pair) {
            if self.pairs.len() > MAX_PAIRS {
                return Err(LIMIT.into());
            }
            let lens = eq(seq_len(a.clone()), seq_len(b.clone()));
            if claim {
                let i = self.fresh("list_difference");
                self.differences.push(i.id);
                let in_bounds = and(le(int(0), i.var()), lt(i.var(), seq_len(a.clone())));
                let same = eq(seq_get(a.clone(), i.var()), seq_get(b.clone(), i.var()));
                self.fact(infix(
                    Op::Iff,
                    equal.clone(),
                    and(lens, imp(in_bounds, same)),
                ));
            } else {
                self.fact(imp(equal.clone(), lens));
            }
        }
        Ok(Some(equal))
    }

    fn rewrite(&mut self, t: &mut Term, claim: bool, positive: bool, depth: usize) -> R<bool> {
        self.work = self.work.checked_sub(1).ok_or(LIMIT)?;
        if depth > 128 {
            return Err(LIMIT.into());
        }
        let d = depth + 1;
        match t {
            Term::Infix(op @ (Op::Eq | Op::Ne), a, b) => {
                if let Some(e) = self.equal(a, b, claim)? {
                    if positive
                        && *op == Op::Eq
                        && (matches!(**a, Term::Var(_)) || matches!(**b, Term::Var(_)))
                    {
                        // Preserve actual list assignments for the independent
                        // alias and read normalizer that runs immediately next.
                        self.fact(eq((**a).clone(), (**b).clone()));
                    }
                    *t = if *op == Op::Ne { not(e) } else { e };
                    return Ok(true);
                }
            }
            Term::Infix(op, a, b) => {
                let pos = positive && *op == Op::And;
                let left = self.rewrite(a, claim, pos, d)?;
                let right = self.rewrite(b, claim, pos, d)?;
                return Ok(left || right);
            }
            Term::Not(x) => return self.rewrite(x, claim, false, d),
            _ => {}
        }
        Ok(false)
    }
}

pub(super) fn normalize(goal: &mut Goal) -> R<()> {
    let mut pass = Lists {
        lists: goal
            .binders
            .iter()
            .filter(|b| matches!(&b.carrier,Carrier::List(c) if **c==Carrier::Int))
            .map(|b| b.bv.id)
            .collect(),
        integers: goal
            .binders
            .iter()
            .filter(|b| b.carrier == Carrier::Int)
            .map(|b| b.bv.id)
            .collect(),
        outer: goal.binders.iter().map(|b| b.bv.id).collect(),
        terms: HashMap::new(),
        pairs: BTreeSet::new(),
        new: vec![],
        differences: vec![],
        facts: vec![],
        work: 16384,
    };
    if !pass.rewrite(&mut goal.claim, true, false, 0)? {
        return Ok(());
    }
    for h in &mut goal.hyps {
        pass.rewrite(&mut h.term, false, true, 0)?;
    }
    goal.binders.extend(pass.new);
    goal.hyps.extend(pass.facts);
    super::instantiate::at_list_differences(goal, &pass.differences)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native_proof::{closed, kernel, lower, reads, search};
    use ukehi::term::app;

    fn checked(vars: &[&Bv], hyps: Vec<Term>, claim: Term) -> bool {
        let mut goal = Goal {
            binders: vars
                .iter()
                .map(|b| GoalBinder {
                    bv: (*b).clone(),
                    carrier: Carrier::List(Box::new(Carrier::Int)),
                    source: String::new(),
                })
                .collect(),
            hyps: hyps
                .into_iter()
                .map(|term| Hyp {
                    term,
                    origin: String::new(),
                })
                .collect(),
            claim,
        };
        normalize(&mut goal).unwrap();
        reads::normalize(&mut goal).unwrap();
        closed::simplify(&mut goal).unwrap();
        lower::lower(&goal).is_ok_and(|branches| {
            branches
                .iter()
                .all(|rs| search::refute(rs).is_some_and(|w| kernel::check(rs, &w).unwrap()))
        })
    }
    #[test]
    fn identity_relates_whole_equalities_but_distinct_lists_can_share_a_length() {
        let a = Bv::new("x");
        let b = Bv::new("x");
        let c = Bv::new("x");
        let vars = [&a, &b, &c];
        assert!(checked(
            &vars,
            vec![eq(a.var(), b.var()), eq(b.var(), c.var())],
            eq(a.var(), c.var())
        ));
        assert!(!checked(
            &vars,
            vec![eq(seq_len(a.var()), seq_len(c.var()))],
            eq(a.var(), c.var())
        ));
        assert!(!checked(&vars, vec![], infix(Op::Ne, a.var(), c.var())));
    }
    #[test]
    fn pointwise_equality_at_every_index_still_needs_equal_lengths() {
        let a = Bv::new("s");
        let b = Bv::new("s");
        let i = Bv::new("s");
        let ours = eq(seq_get(a.var(), i.var()), seq_get(b.var(), i.var()));
        let points = Term::Forall(
            i.clone(),
            Carrier::Int,
            Box::new(imp(
                le(int(0), i.var()),
                imp(lt(i.var(), seq_len(a.var())), ours),
            )),
        );
        let lens = eq(seq_len(a.var()), seq_len(b.var()));
        let equal = eq(a.var(), b.var());
        assert!(checked(
            &[&a, &b],
            vec![lens, points.clone()],
            equal.clone()
        ));
        assert!(!checked(&[&a, &b], vec![points], equal));
    }

    #[test]
    fn replicated_and_conditional_lists_keep_each_branch_and_payload() {
        let rep = |n: i32, x: i32| {
            app(
                Term::Const("List.replicate"),
                vec![Term::Nat(n.into()), int(x)],
            )
        };
        let lit = |xs: &[i32]| Term::ListLit(Carrier::Int, xs.iter().map(|x| int(*x)).collect());
        assert!(checked(&[], vec![], eq(rep(0, 8), rep(0, 7))));
        assert!(!checked(&[], vec![], eq(rep(2, 8), rep(2, 7))));
        assert!(checked(&[], vec![], eq(rep(2, 7), lit(&[7, 7]))));
        assert!(!checked(&[], vec![], eq(lit(&[7, 8]), rep(2, 7))));
        let a = Bv::new("a");
        let condition = lt(int(0), seq_len(a.var()));
        let pick = Term::CIte(
            Carrier::List(Box::new(Carrier::Int)),
            Box::new(condition.clone()),
            Box::new(rep(2, 7)),
            Box::new(rep(2, 8)),
        );
        assert!(checked(&[&a], vec![condition], eq(pick.clone(), rep(2, 7))));
        assert!(!checked(&[&a], vec![], eq(pick, rep(2, 7))));
    }

    #[test]
    fn update_equality_holds_exactly_for_a_miss_or_an_unchanged_cell() {
        let a = Bv::new("a");
        let vars = [&a];
        let write = |i, v| {
            app(
                Term::Const("Makoto.Seq.update"),
                vec![a.var(), int(i), int(v)],
            )
        };
        assert!(checked(&vars, vec![], eq(a.var(), write(-1, 9))));
        assert!(checked(
            &vars,
            vec![eq(seq_get(a.var(), int(0)), int(9))],
            eq(write(0, 9), a.var())
        ));
        assert!(!checked(
            &vars,
            vec![
                lt(int(0), seq_len(a.var())),
                eq(seq_get(a.var(), int(0)), int(8))
            ],
            eq(write(0, 9), a.var())
        ));
    }
}
