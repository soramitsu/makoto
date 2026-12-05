//! Abstract integer reads at the indices occurring in a regenerated goal.
//! Facts describe the pinned prelude's total lookup and point update. Every
//! concrete list valuation extends to the fresh variables by performing the reads.
use std::collections::{BTreeSet, HashMap, HashSet};
use ukehi::term::{and, disj, eq, imp, infix, int, not, seq_len, Bid, Bv, Carrier, Op, Term};
use ukehi::{Goal, GoalBinder, Hyp};

const MAX_VISITS: usize = 16_384;
const MAX_DEPTH: usize = 128;
const MAX_READS: usize = 48;
const MAX_LITERAL: usize = 16;
const MAX_FACTS: usize = 128;

fn arguments<'a>(t: &'a Term, name: &str) -> Option<&'a [Term]> {
    if let Term::App(head, args) = t {
        if matches!(head.as_ref(), Term::Const(n) if *n == name) {
            return Some(args);
        }
    }
    None
}

fn number(t: &Term) -> Option<i128> {
    if let Term::Int(n) = t {
        i128::try_from(n).ok()
    } else {
        None
    }
}

struct Reads {
    lists: BTreeSet<Bid>,
    integers: BTreeSet<Bid>,
    // A directed rewrite justified by an unconditional original premise.
    aliases: HashMap<Bid, Term>,
    positive: HashSet<Term>,
    unequal: HashSet<(Term, Term)>,
    by_key: HashMap<(Term, Term), Term>,
    // Keep fact and auxiliary declaration order independent of hash iteration.
    observations: Vec<(Term, Term, Term)>,
    binders: Vec<GoalBinder>,
    facts: Vec<Hyp>,
    visits: usize,
    frame: bool,
}

impl Reads {
    fn visit(&mut self, depth: usize) -> Result<(), String> {
        self.visits += 1;
        if depth > MAX_DEPTH || self.visits > MAX_VISITS {
            Err("native proof limit: sequence read traversal".into())
        } else {
            Ok(())
        }
    }

    fn integer(&mut self, t: &Term, depth: usize) -> Result<bool, String> {
        self.visit(depth)?;
        Ok(match t {
            Term::Int(n) => i128::try_from(n).is_ok(),
            Term::Var(id) => self.integers.contains(id),
            Term::Neg(x) => self.integer(x, depth + 1)?,
            Term::Infix(Op::Sub | Op::Add | Op::Mul, a, b) => {
                self.integer(a, depth + 1)? && self.integer(b, depth + 1)?
            }
            _ => {
                matches!(arguments(t, "Makoto.Seq.len"), Some([Term::Var(id)]) if self.lists.contains(id))
            }
        })
    }

    fn learn(&mut self, premise: &Term, depth: usize) -> Result<(), String> {
        self.visit(depth)?;
        match premise {
            Term::Infix(Op::And, a, b) => {
                self.learn(a, depth + 1)?;
                self.learn(b, depth + 1)?;
            }
            Term::Infix(Op::Eq, a, b) => {
                // Only a list-typed variable can be substituted. Validate the
                // chosen right-hand side's list shape when resolving it.
                for (var, value) in [(a, b), (b, a)] {
                    if let Term::Var(id) = var.as_ref() {
                        if self.lists.contains(id) && a != b {
                            self.aliases.entry(*id).or_insert_with(|| (**value).clone());
                            break;
                        }
                    }
                }
            }
            Term::Infix(Op::Ne, a, b) => {
                self.unequal.insert(((**a).clone(), (**b).clone()));
            }
            Term::Not(inner) => {
                if let Term::Infix(Op::Eq, a, b) = inner.as_ref() {
                    self.unequal.insert(((**a).clone(), (**b).clone()));
                }
            }
            // Recognize unconditional range facts to avoid redundant case splits.
            Term::Infix(Op::Le | Op::Lt, _, _) => {
                self.positive.insert(premise.clone());
            }
            _ => {}
        }
        Ok(())
    }

    fn sequence(
        &mut self,
        s: &Term,
        depth: usize,
        path: &mut BTreeSet<Bid>,
    ) -> Result<Option<Term>, String> {
        self.visit(depth)?;
        if let Term::Var(id) = s {
            if !self.lists.contains(id) {
                return Ok(None);
            }
            if path.insert(*id) {
                let alias = self.aliases.get(id).cloned();
                let result = match alias {
                    Some(alias) => self.sequence(&alias, depth + 1, path)?,
                    None => None,
                };
                path.remove(id);
                if result.is_some() {
                    return Ok(result);
                }
            }
            return Ok(Some(s.clone()));
        }
        if let Term::ListLit(Carrier::Int, values) = s {
            if values.len() <= 128 {
                for value in values {
                    if !self.integer(value, depth + 1)? {
                        return Ok(None);
                    }
                }
                return Ok(Some(s.clone()));
            }
        }
        if let Term::Ite(c, a, b) | Term::CIte(_, c, a, b) = s {
            fn bounded_guard(t: &Term, left: &mut usize) -> bool {
                if *left == 0 {
                    return false;
                }
                *left -= 1;
                let mut child = |x: &Term| bounded_guard(x, left);
                match t {
                    Term::Var(_)
                    | Term::Int(_)
                    | Term::True
                    | Term::False
                    | Term::BTrue
                    | Term::BFalse
                    | Term::Const(_) => true,
                    Term::Not(x) | Term::BNot(x) | Term::Neg(x) => child(x),
                    Term::Infix(_, a, b) => child(a) && child(b),
                    Term::App(f, xs) => child(f) && xs.iter().all(child),
                    _ => false,
                }
            }
            if bounded_guard(c, &mut 64) {
                if let (Some(a), Some(b)) = (
                    self.sequence(a, depth + 1, path)?,
                    self.sequence(b, depth + 1, path)?,
                ) {
                    return Ok(Some(Term::Ite(c.clone(), Box::new(a), Box::new(b))));
                }
            }
        }
        if let Some([Term::Nat(n), value]) = arguments(s, "List.replicate") {
            if i128::try_from(n).is_ok_and(|n| n >= 0) && self.integer(value, depth + 1)? {
                return Ok(Some(s.clone()));
            }
        }
        if let Some([base, index, value]) = arguments(s, "Makoto.Seq.update") {
            if self.integer(index, depth + 1)? && self.integer(value, depth + 1)? {
                if let Some(base) = self.sequence(base, depth + 1, path)? {
                    return Ok(Some(ukehi::term::app(
                        Term::Const("Makoto.Seq.update"),
                        vec![base, index.clone(), value.clone()],
                    )));
                }
            }
        }
        if let Term::App(head, xs) = s {
            let rewritten = match (head.as_ref(), xs.as_slice()) {
                (Term::Const("Makoto.Seq.push"), [base, v]) if self.integer(v, depth + 1)? => self
                    .sequence(base, depth + 1, path)?
                    .map(|a| vec![a, v.clone()]),
                (Term::Const("Makoto.Seq.concat"), [base, tail]) => {
                    let a = self.sequence(base, depth + 1, path)?;
                    let b = self.sequence(tail, depth + 1, path)?;
                    a.zip(b).map(|(a, b)| vec![a, b])
                }
                (Term::Const("Makoto.Seq.subrange"), [base, a, b])
                    if self.integer(a, depth + 1)? && self.integer(b, depth + 1)? =>
                {
                    self.sequence(base, depth + 1, path)?
                        .map(|s| vec![s, a.clone(), b.clone()])
                }
                _ => None,
            };
            if let Some(args) = rewritten {
                return Ok(Some(Term::App(head.clone(), args)));
            }
        }
        Ok(None)
    }

    fn fact(&mut self, t: Term) -> Result<(), String> {
        if self.facts.len() >= MAX_FACTS {
            return Err("native proof limit: sequence read facts".into());
        }
        self.facts.push(Hyp {
            term: t,
            origin: "integer sequence lookup".into(),
        });
        Ok(())
    }

    fn both(a: Term, b: Term) -> Term {
        match (a, b) {
            (Term::False, _) | (_, Term::False) => Term::False,
            (Term::True, b) => b,
            (a, Term::True) => a,
            (a, b) => and(a, b),
        }
    }

    fn relation(&self, op: Op, a: Term, b: Term) -> Term {
        if let (Some(x), Some(y)) = (number(&a), number(&b)) {
            let yes = match op {
                Op::Eq => x == y,
                Op::Le => x <= y,
                Op::Lt => x < y,
                _ => unreachable!(),
            };
            return if yes { Term::True } else { Term::False };
        }
        if a == b {
            return if op == Op::Lt {
                Term::False
            } else {
                Term::True
            };
        }
        if op == Op::Eq
            && (self.unequal.contains(&(a.clone(), b.clone()))
                || self.unequal.contains(&(b.clone(), a.clone())))
        {
            return Term::False;
        }
        let t = infix(op, a, b);
        if self.positive.contains(&t) {
            Term::True
        } else {
            t
        }
    }

    fn choose(guard: Term, yes: Term, no: Term) -> Term {
        match guard {
            Term::True => yes,
            Term::False => no,
            _ if yes == no => yes,
            _ => Term::CIte(Carrier::Int, Box::new(guard), Box::new(yes), Box::new(no)),
        }
    }
    fn length(&self, s: &Term) -> Term {
        if let Term::Ite(c, a, b) = s {
            Self::choose(
                (**c).clone(),
                seq_len((**a).clone()),
                seq_len((**b).clone()),
            )
        } else if let Term::ListLit(_, xs) = s {
            int(xs.len())
        } else if let Some([Term::Nat(n), _]) = arguments(s, "List.replicate") {
            Term::Int(n.clone())
        } else if let Some([base, a, b]) = arguments(s, "Makoto.Seq.subrange") {
            // min(length, b) - max(0,a), clipped below at zero, also
            // describes negative or reversed endpoints in drop/take.
            let end = seq_len(base.clone());
            let top = Self::choose(
                self.relation(Op::Le, b.clone(), end.clone()),
                b.clone(),
                end,
            );
            let start = Self::choose(self.relation(Op::Lt, a.clone(), int(0)), int(0), a.clone());
            Self::choose(
                self.relation(Op::Le, top.clone(), start.clone()),
                int(0),
                infix(Op::Sub, top, start),
            )
        } else {
            seq_len(s.clone())
        }
    }
    fn in_bounds(&self, s: &Term, i: &Term) -> Term {
        Self::both(
            self.relation(Op::Le, int(0), i.clone()),
            self.relation(Op::Lt, i.clone(), self.length(s)),
        )
    }

    fn fresh_read(&mut self, seq: &Term, index: &Term) -> Result<Term, String> {
        if self.binders.len() >= MAX_READS {
            return Err("native proof limit: sequence read values".into());
        }
        let binder = Bv::new("element");
        let value = binder.var();
        self.integers.insert(binder.id);
        self.binders.push(GoalBinder {
            bv: binder,
            carrier: Carrier::Int,
            source: "sequence element".into(),
        });
        let mut congruences = Vec::new();
        for (other_seq, other_index, other_value) in &self.observations {
            if other_seq == seq
                && self.relation(Op::Eq, index.clone(), other_index.clone()) != Term::False
            {
                congruences.push(imp(
                    eq(index.clone(), other_index.clone()),
                    eq(value.clone(), other_value.clone()),
                ));
            }
        }
        for fact in congruences {
            self.fact(fact)?;
        }
        self.observations
            .push((seq.clone(), index.clone(), value.clone()));
        Ok(value)
    }

    fn read(&mut self, s: &Term, i: &Term, depth: usize) -> Result<Term, String> {
        self.visit(depth)?;
        let key = (s.clone(), i.clone());
        if let Some(value) = self.by_key.get(&key) {
            return Ok(value.clone());
        }
        let range = self.in_bounds(s, i);
        if range == Term::False {
            return Ok(int(0));
        }
        if let (Term::ListLit(_, xs), Some(n)) = (s, number(i)) {
            return Ok(usize::try_from(n)
                .ok()
                .and_then(|n| xs.get(n))
                .cloned()
                .unwrap_or_else(|| int(0)));
        }
        let value = if let Term::Ite(c, a, b) = s {
            Self::choose(
                (**c).clone(),
                self.read(a, i, depth + 1)?,
                self.read(b, i, depth + 1)?,
            )
        } else if let Some([Term::Nat(_), x]) = arguments(s, "List.replicate") {
            if range == Term::True || number(x) == Some(0) {
                x.clone()
            } else {
                let result = self.fresh_read(s, i)?;
                self.fact(and(
                    imp(range.clone(), eq(result.clone(), x.clone())),
                    imp(not(range), eq(result.clone(), int(0))),
                ))?;
                result
            }
        } else if let Some([base, x]) = arguments(s, "Makoto.Seq.push") {
            let guard = self.relation(Op::Eq, i.clone(), self.length(base));
            Self::choose(guard, x.clone(), self.read(base, i, depth + 1)?)
        } else if let Some([base, tail]) = arguments(s, "Makoto.Seq.concat") {
            let n = self.length(base);
            let guard = self.relation(Op::Lt, i.clone(), n.clone());
            match guard {
                Term::True => self.read(base, i, depth + 1)?,
                Term::False => self.read(tail, &infix(Op::Sub, i.clone(), n), depth + 1)?,
                _ => Self::choose(
                    guard,
                    self.read(base, i, depth + 1)?,
                    self.read(tail, &infix(Op::Sub, i.clone(), n), depth + 1)?,
                ),
            }
        } else if let Some([base, a, b]) = arguments(s, "Makoto.Seq.subrange") {
            let start = Self::choose(self.relation(Op::Lt, a.clone(), int(0)), int(0), a.clone());
            let at = infix(Op::Add, start, i.clone());
            let guard = Self::both(
                self.relation(Op::Le, int(0), i.clone()),
                self.relation(Op::Lt, at.clone(), b.clone()),
            );
            if guard == Term::False {
                int(0)
            } else {
                Self::choose(guard, self.read(base, &at, depth + 1)?, int(0))
            }
        } else if let Some([base, at, new]) = arguments(s, "Makoto.Seq.update") {
            let hit = Self::both(
                self.relation(Op::Eq, at.clone(), i.clone()),
                self.in_bounds(base, at),
            );
            if hit == Term::True {
                new.clone()
            } else {
                let old = self.read(base, i, depth + 1)?;
                if hit == Term::False {
                    old
                } else {
                    let result = self.fresh_read(s, i)?;
                    self.fact(disj(vec![
                        and(hit.clone(), eq(result.clone(), new.clone())),
                        and(not(hit), eq(result.clone(), old)),
                    ]))?;
                    result
                }
            }
        } else {
            let result = self.fresh_read(s, i)?;
            if let Term::ListLit(_, xs) = s {
                if xs.len() > MAX_LITERAL {
                    // Exact lookup for a concrete index was handled above.
                    // Avoid enumerating a large literal at a symbolic index.
                    self.fact(disj(vec![range, eq(result.clone(), int(0))]))?;
                    self.by_key.insert(key, result.clone());
                    return Ok(result);
                }
                let mut cases: Vec<_> = xs
                    .iter()
                    .enumerate()
                    .map(|(j, x)| and(eq(i.clone(), int(j)), eq(result.clone(), x.clone())))
                    .collect();
                cases.push(and(not(range), eq(result.clone(), int(0))));
                self.fact(disj(cases))?;
            } else if !self.frame && range != Term::True {
                // In range the element is arbitrary. Everywhere else its value is zero.
                self.fact(disj(vec![range, eq(result.clone(), int(0))]))?;
            }
            result
        };
        self.by_key.insert(key, value.clone());
        Ok(value)
    }

    fn rewrite(&mut self, t: &mut Term, depth: usize) -> Result<(), String> {
        self.visit(depth)?;
        match t {
            Term::App(_, args) => {
                for a in args {
                    self.rewrite(a, depth + 1)?;
                }
                if let Some([s]) = arguments(t, "Makoto.Seq.len") {
                    if matches!(s, Term::Ite(..) | Term::CIte(..))
                        || arguments(s, "List.replicate").is_some()
                        || arguments(s, "Makoto.Seq.subrange").is_some()
                    {
                        if let Some(list) = self.sequence(s, depth + 1, &mut BTreeSet::new())? {
                            *t = self.length(&list);
                        }
                    }
                }
                if let Some([s, i]) = arguments(t, "Makoto.Seq.get") {
                    if self.integer(i, depth + 1)? {
                        if let Some(list) = self.sequence(s, depth + 1, &mut BTreeSet::new())? {
                            *t = self.read(&list, i, 0)?;
                        }
                    }
                }
            }
            Term::Infix(_, a, b) => {
                self.rewrite(a, depth + 1)?;
                self.rewrite(b, depth + 1)?;
            }
            Term::Neg(x) | Term::Not(x) | Term::BNot(x) => self.rewrite(x, depth + 1)?,
            // Scoped binders and branches are outside the top-level facts.
            _ => {}
        }
        Ok(())
    }
}

pub(super) fn normalize(goal: &mut Goal) -> Result<(), String> {
    normalize_reads(goal, false)
}

/// At an arbitrary base list, retain read congruence while allowing arbitrary
/// values outside the domain. This weakening avoids splitting on an unrelated
/// byte's bounds when a pointwise invariant already identifies that byte.
pub(super) fn frame_observations(goal: &mut Goal) -> Result<(), String> {
    normalize_reads(goal, true)
}

fn normalize_reads(goal: &mut Goal, frame: bool) -> Result<(), String> {
    let mut reads = Reads {
        lists: BTreeSet::new(),
        integers: BTreeSet::new(),
        aliases: HashMap::new(),
        positive: HashSet::new(),
        unequal: HashSet::new(),
        by_key: HashMap::new(),
        observations: Vec::new(),
        binders: Vec::new(),
        facts: Vec::new(),
        visits: 0,
        frame,
    };
    for b in &goal.binders {
        if matches!(&b.carrier, Carrier::List(e) if **e == Carrier::Int) {
            reads.lists.insert(b.bv.id);
        }
        if b.carrier == Carrier::Int {
            reads.integers.insert(b.bv.id);
        }
    }
    for h in &goal.hyps {
        reads.learn(&h.term, 0)?;
    }
    reads.rewrite(&mut goal.claim, 0)?;
    for h in &mut goal.hyps {
        reads.rewrite(&mut h.term, 0)?;
    }
    goal.binders.extend(reads.binders);
    goal.hyps.extend(reads.facts);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native_proof::{kernel, lower, search};
    use ukehi::term::{app, le, lt, seq_get};

    fn list() -> Carrier {
        Carrier::List(Box::new(Carrier::Int))
    }
    fn update(s: Term, i: Term, v: Term) -> Term {
        app(Term::Const("Makoto.Seq.update"), vec![s, i, v])
    }
    fn goal(vars: &[(&Bv, Carrier)], premises: Vec<Term>, claim: Term) -> Goal {
        Goal {
            binders: vars
                .iter()
                .map(|(b, carrier)| GoalBinder {
                    bv: (*b).clone(),
                    carrier: carrier.clone(),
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
        normalize(&mut g).unwrap();
        lower::lower(&g)
            .unwrap()
            .iter()
            .all(|rows| search::refute(rows).is_some_and(|w| kernel::check(rows, &w).unwrap()))
    }

    #[test]
    fn dynamic_reads_have_the_integer_default_only_outside_the_list() {
        let s = Bv::new("s");
        let i = Bv::new("i");
        let vars = [(&s, list()), (&i, Carrier::Int)];
        let is_zero = eq(seq_get(s.var(), i.var()), int(0));
        for premise in [lt(i.var(), int(0)), le(seq_len(s.var()), i.var())] {
            assert!(accepted(goal(&vars, vec![premise], is_zero.clone())));
        }
        assert!(!accepted(goal(&vars, vec![], is_zero)));
    }

    #[test]
    fn reads_after_a_write_obey_hit_miss_and_out_of_bounds_guards() {
        let s = Bv::new("s");
        let i = Bv::new("i");
        let j = Bv::new("j");
        let vars = [(&s, list()), (&i, Carrier::Int), (&j, Carrier::Int)];
        let at_i = seq_get(update(s.var(), i.var(), int(7)), i.var());
        let inside = and(le(int(0), i.var()), lt(i.var(), seq_len(s.var())));
        assert!(accepted(goal(
            &vars,
            vec![inside],
            eq(at_i.clone(), int(7))
        )));
        assert!(!accepted(goal(&vars, vec![], eq(at_i.clone(), int(7)))));
        assert!(accepted(goal(
            &vars,
            vec![le(seq_len(s.var()), i.var())],
            eq(at_i, int(0))
        )));
        let at_j = seq_get(update(s.var(), i.var(), int(7)), j.var());
        let unchanged = eq(at_j, seq_get(s.var(), j.var()));
        assert!(accepted(goal(
            &vars,
            vec![infix(Op::Ne, i.var(), j.var())],
            unchanged.clone()
        )));
        assert!(!accepted(goal(&vars, vec![], unchanged)));
    }

    #[test]
    fn only_unconditional_disequality_discards_the_read_hit() {
        let (s, i, j) = (Bv::new("s"), Bv::new("i"), Bv::new("j"));
        let vars = [(&s, list()), (&i, Carrier::Int), (&j, Carrier::Int)];
        let distinct = not(eq(j.var(), i.var()));
        let unchanged = eq(
            seq_get(update(s.var(), i.var(), int(7)), j.var()),
            seq_get(s.var(), j.var()),
        );
        let mut g = goal(
            &vars,
            vec![and(Term::True, distinct.clone())],
            unchanged.clone(),
        );
        normalize(&mut g).unwrap();
        assert!(matches!(g.claim, Term::Infix(Op::Eq, a, b) if a == b));
        assert!(!accepted(goal(
            &vars,
            vec![imp(Term::False, distinct)],
            unchanged
        )));
    }

    #[test]
    fn requires_both_index_and_sequence_congruence() {
        let a = Bv::new("a");
        let b = Bv::new("b");
        let i = Bv::new("i");
        let j = Bv::new("j");
        let vars = [
            (&a, list()),
            (&b, list()),
            (&i, Carrier::Int),
            (&j, Carrier::Int),
        ];
        let same_list = eq(a.var(), b.var());
        let same_index = eq(i.var(), j.var());
        let claim = eq(seq_get(a.var(), i.var()), seq_get(b.var(), j.var()));
        assert!(accepted(goal(
            &vars,
            vec![same_list.clone(), same_index.clone()],
            claim.clone()
        )));
        assert!(!accepted(goal(&vars, vec![same_list], claim.clone())));
        assert!(!accepted(goal(
            &vars,
            vec![same_index.clone()],
            claim.clone()
        )));
        // A list equality nested in an implication is unavailable unconditionally.
        assert!(!accepted(goal(
            &vars,
            vec![same_index, imp(Term::False, eq(a.var(), b.var()))],
            claim
        )));
    }

    #[test]
    fn repeat_reads_and_clipped_subranges_use_the_exact_prelude_indices() {
        fn checks(mut g: Goal) -> bool {
            normalize(&mut g).unwrap();
            super::super::closed::simplify(&mut g).unwrap();
            super::super::conditionals::normalize(&mut g).unwrap();
            lower::lower(&g)
                .unwrap()
                .iter()
                .all(|rows| search::refute(rows).is_some_and(|w| kernel::check(rows, &w).unwrap()))
        }
        let i = Bv::new("i");
        let v = Bv::new("v");
        let vars = [(&i, Carrier::Int), (&v, Carrier::Int)];
        let rep = app(
            Term::Const("List.replicate"),
            vec![Term::Nat(19.into()), v.var()],
        );
        let get = |s: Term, idx: Term| seq_get(s, idx);
        assert!(checks(goal(
            &vars,
            vec![and(le(int(0), i.var()), lt(i.var(), int(19)))],
            eq(get(rep.clone(), i.var()), v.var())
        )));
        for index in [-1, 19, 20] {
            assert!(checks(goal(
                &vars,
                vec![],
                eq(get(rep.clone(), int(index)), int(0))
            )));
        }
        assert!(!checks(goal(&vars, vec![], eq(get(rep, int(19)), v.var()))));
        let base = Term::ListLit(Carrier::Int, vec![int(7), int(9), int(13)]);
        let sub = |a, b| {
            app(
                Term::Const("Makoto.Seq.subrange"),
                vec![base.clone(), int(a), int(b)],
            )
        };
        for (a, b, index, actual) in [
            (-2, 2, 0, 7),
            (-3, -1, 0, 0),
            (2, 9, 0, 13),
            (2, 9, 1, 0),
            (1, 0, 0, 0),
            (0, 2, -1, 0),
            (1, 2, 1, 0),
        ] {
            let t = get(sub(a, b), int(index));
            assert!(checks(goal(&[], vec![], eq(t.clone(), int(actual)))));
            assert!(!checks(goal(&[], vec![], eq(t, int(actual + 1)))));
        }
        let tail = Term::ListLit(Carrier::Int, vec![int(42)]);
        let push = app(Term::Const("Makoto.Seq.push"), vec![base.clone(), int(42)]);
        let concat = app(Term::Const("Makoto.Seq.concat"), vec![base, tail]);
        let left = Term::ListLit(Carrier::Int, vec![int(9)]);
        let right = Term::ListLit(Carrier::Int, vec![int(17)]);
        let cond = lt(int(0), i.var());
        let conditional = Term::CIte(
            list(),
            Box::new(cond.clone()),
            Box::new(left),
            Box::new(right),
        );
        assert!(checks(goal(
            &vars,
            vec![cond],
            eq(get(conditional.clone(), int(0)), int(9))
        )));
        assert!(!checks(goal(
            &vars,
            vec![],
            eq(get(conditional, int(0)), int(9))
        )));
        for term in [push, concat] {
            for (j, x) in [(-1, 0), (0, 7), (2, 13), (3, 42), (4, 0)] {
                assert!(checks(goal(
                    &[],
                    vec![],
                    eq(get(term.clone(), int(j)), int(x))
                )));
            }
        }
    }

    #[test]
    fn concrete_and_symbolic_literal_reads() {
        let i = Bv::new("i");
        let vars = [(&i, Carrier::Int)];
        let literal = Term::ListLit(Carrier::Int, vec![int(4), int(8)]);
        for (index, value) in [(-1, 0), (0, 4), (1, 8), (2, 0), (5, 0)] {
            assert!(accepted(goal(
                &vars,
                vec![],
                eq(seq_get(literal.clone(), int(index)), int(value))
            )));
            assert!(accepted(goal(
                &vars,
                vec![eq(i.var(), int(index))],
                eq(seq_get(literal.clone(), i.var()), int(value))
            )));
        }
        assert!(!accepted(goal(
            &vars,
            vec![eq(i.var(), int(1))],
            eq(seq_get(literal, i.var()), int(4))
        )));
    }

    #[test]
    fn skips_other_element_carriers_and_keeps_read_binders_local() {
        let a = Bv::new("a");
        let i = Bv::new("i");
        let original = goal(
            &[(&a, Carrier::List(Box::new(Carrier::Bool)))],
            vec![],
            Term::Forall(
                i.clone(),
                Carrier::Int,
                Box::new(eq(seq_get(a.var(), i.var()), Term::BFalse)),
            ),
        );
        let mut g = original.clone();
        normalize(&mut g).unwrap();
        assert_eq!(g, original);
        let original = goal(
            &[(&a, Carrier::List(Box::new(Carrier::Bool)))],
            vec![],
            eq(seq_get(a.var(), int(-1)), Term::BTrue),
        );
        let mut g = original.clone();
        normalize(&mut g).unwrap();
        assert_eq!(g, original);
    }
}
