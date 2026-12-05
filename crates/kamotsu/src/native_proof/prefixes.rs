//! Interpret the integer-list prefix subrange(s, 0, len(s)-1) as dropping
//! the last slot. Prelude subrange clips a negative upper endpoint to zero.
use std::collections::{BTreeMap, BTreeSet, HashSet};
use ukehi::term::{
    and, app, disj, eq, imp, infix, int, le, lt, seq_get, seq_len, Bid, Bv, Carrier, Op, Term,
};
use ukehi::{Goal, GoalBinder, Hyp};

const LIMIT: &str = "native proof limit: sequence prefixes";
const MAX_PREFIXES: usize = 32;
const MAX_READS: usize = 48;

fn args<'a>(term: &'a Term, name: &str) -> Option<&'a [Term]> {
    match term {
        Term::App(f, args) if matches!(&**f, Term::Const(n) if *n == name) => Some(args),
        _ => None,
    }
}

fn update(s: Term, i: Term, v: Term) -> Term {
    app(Term::Const("Makoto.Seq.update"), vec![s, i, v])
}

fn last(s: Term) -> Term {
    infix(Op::Sub, seq_len(s), int(1))
}

fn root(mut s: &Term) -> &Term {
    while let Some([base, _, _]) = args(s, "Makoto.Seq.update") {
        s = base;
    }
    s
}

fn list() -> Carrier {
    Carrier::List(Box::new(Carrier::Int))
}

struct Prefixes {
    lists: BTreeSet<Bid>,
    integers: BTreeSet<Bid>,
    prefixes: BTreeMap<Bid, Bv>,
    bases: BTreeMap<Bid, Bid>,
    reads: HashSet<(Bid, Term)>,
    binders: Vec<GoalBinder>,
    facts: Vec<Hyp>,
    remaining: usize,
}

impl Prefixes {
    // Bound the size of each operand we copy into a rule. Only integer leaves
    // over this goal's outer binders and direct list lengths enter the rule.
    fn scalar(&self, t: &Term, left: &mut usize) -> bool {
        if *left == 0 {
            return false;
        }
        *left -= 1;
        match t {
            Term::Int(_) => true,
            Term::Var(id) => self.integers.contains(id),
            Term::Neg(x) => self.scalar(x, left),
            Term::Infix(Op::Add | Op::Sub | Op::Mul, a, b) => {
                self.scalar(a, left) && self.scalar(b, left)
            }
            _ => {
                matches!(args(t, "Makoto.Seq.len"), Some([Term::Var(v)]) if self.lists.contains(v))
            }
        }
    }

    fn fact(&mut self, term: Term) {
        self.facts.push(Hyp {
            term,
            origin: "drop-last sequence prefix".into(),
        });
    }

    fn prefix(&mut self, s: &Term, left: &mut usize) -> Result<Option<Term>, String> {
        if *left == 0 {
            return Ok(None);
        }
        *left -= 1;
        if let Term::Var(id) = s {
            if !self.lists.contains(id) {
                return Ok(None);
            }
            if let Some(prefix) = self.prefixes.get(id) {
                return Ok(Some(prefix.var()));
            }
            if self.prefixes.len() >= MAX_PREFIXES {
                return Err(LIMIT.into());
            }
            let p = Bv::new("prefix");
            self.binders.push(GoalBinder {
                bv: p.clone(),
                carrier: list(),
                source: "drop-last sequence prefix".into(),
            });
            self.lists.insert(p.id);
            self.prefixes.insert(*id, p.clone());
            self.bases.insert(p.id, *id);
            let len = seq_len(s.clone());
            let plen = seq_len(p.var());
            self.fact(disj(vec![
                and(eq(len.clone(), int(0)), eq(plen.clone(), int(0))),
                and(lt(int(0), len), eq(plen, last(s.clone()))),
            ]));
            return Ok(Some(p.var()));
        }
        if let Term::ListLit(Carrier::Int, elements) = s {
            if elements.iter().all(|x| self.scalar(x, left)) {
                return Ok(Some(Term::ListLit(
                    Carrier::Int,
                    elements[..elements.len().saturating_sub(1)].to_vec(),
                )));
            }
        }
        if let Some([base, i, v]) = args(s, "Makoto.Seq.update") {
            if self.scalar(i, left) && self.scalar(v, left) {
                // List.set outside the prefix is the identity, including
                // replacement of the original last slot or a negative index.
                return Ok(self
                    .prefix(base, left)?
                    .map(|p| update(p, i.clone(), v.clone())));
            }
        }
        Ok(None)
    }

    fn observe(&mut self, s: &Term, index: &Term) -> Result<(), String> {
        let Term::Var(mut p) = *root(s) else {
            return Ok(());
        };
        if !self.bases.contains_key(&p) || !self.scalar(index, &mut 32) {
            return Ok(());
        }
        // Each generated prefix was created after its base. Repeatedly dropping
        // the last element therefore yields a finite chain of read agreements.
        while let Some(&base) = self.bases.get(&p) {
            if !self.reads.insert((p, index.clone())) {
                break;
            }
            if self.reads.len() > MAX_READS {
                return Err(LIMIT.into());
            }
            let inside = and(
                le(int(0), index.clone()),
                lt(index.clone(), seq_len(Term::Var(p))),
            );
            self.fact(imp(
                inside,
                eq(
                    seq_get(Term::Var(p), index.clone()),
                    seq_get(Term::Var(base), index.clone()),
                ),
            ));
            // Outside the prefix reads::normalize supplies the default-zero
            // law for its fresh list, including at the original last slot.
            p = base;
        }
        Ok(())
    }

    fn rewrite(&mut self, t: &mut Term, depth: usize) -> Result<(), String> {
        self.remaining = self.remaining.checked_sub(1).ok_or(LIMIT)?;
        if depth > 128 {
            return Err(LIMIT.into());
        }
        let child = depth + 1;
        match t {
            Term::App(_, a) | Term::ListLit(_, a) => {
                for operand in a {
                    self.rewrite(operand, child)?;
                }
            }
            Term::Infix(_, a, b) => {
                self.rewrite(a, child)?;
                self.rewrite(b, child)?;
            }
            Term::Neg(a) | Term::Not(a) | Term::BNot(a) => self.rewrite(a, child)?,
            // No abstract value or fact crosses a local binder.
            _ => return Ok(()),
        }
        if let Some([s, lo, Term::Infix(Op::Sub, len, one)]) = args(t, "Makoto.Seq.subrange") {
            if *lo == int(0) && **one == int(1) {
                if let Some([measured]) = args(len, "Makoto.Seq.len") {
                    // Updates, wherever applied, preserve length. Equality of
                    // the root terms suffices for this drop-last endpoint.
                    if root(s) == root(measured) {
                        if let Some(p) = self.prefix(s, &mut 32)? {
                            *t = p;
                        }
                    }
                }
            }
        }
        if let Some([s, i]) = args(t, "Makoto.Seq.get") {
            self.observe(s, i)?;
        }
        if let Term::Infix(Op::Eq, a, b) = t {
            // Work only with equalities of our generated prefix lists, including
            // a point update of such a list. Equality with its own update holds
            // precisely when the index misses or the old value already equals v.
            let mut simplified = None;
            for (written, other) in [(&**a, &**b), (&**b, &**a)] {
                if let Some([p @ Term::Var(id), i, v]) = args(written, "Makoto.Seq.update") {
                    if self.bases.contains_key(id)
                        && self.scalar(i, &mut 32)
                        && self.scalar(v, &mut 32)
                    {
                        if p == other {
                            self.observe(p, i)?;
                            simplified = Some(disj(vec![
                                lt(i.clone(), int(0)),
                                le(seq_len(p.clone()), i.clone()),
                                eq(seq_get(p.clone(), i.clone()), v.clone()),
                            ]));
                            break;
                        }
                        if written == other {
                            simplified = Some(Term::True);
                            break;
                        }
                    }
                }
            }
            if let Some(result) = simplified {
                *t = result;
            }
        }
        Ok(())
    }
}

pub(super) fn normalize(goal: &mut Goal) -> Result<(), String> {
    let mut pass = Prefixes {
        lists: goal
            .binders
            .iter()
            .filter(|b| b.carrier == list())
            .map(|b| b.bv.id)
            .collect(),
        integers: goal
            .binders
            .iter()
            .filter(|b| b.carrier == Carrier::Int)
            .map(|b| b.bv.id)
            .collect(),
        prefixes: BTreeMap::new(),
        bases: BTreeMap::new(),
        reads: HashSet::new(),
        binders: vec![],
        facts: vec![],
        remaining: 16_384,
    };
    for h in &mut goal.hyps {
        pass.rewrite(&mut h.term, 0)?;
    }
    pass.rewrite(&mut goal.claim, 0)?;
    goal.hyps.extend(pass.facts);
    goal.binders.extend(pass.binders);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native_proof::{kernel, lower, reads, search};

    fn subrange(s: Term, hi: Term) -> Term {
        app(Term::Const("Makoto.Seq.subrange"), vec![s, int(0), hi])
    }

    fn refutes(s: &Bv, hyps: Vec<Term>, claim: Term) -> bool {
        let mut goal = Goal {
            binders: vec![GoalBinder {
                bv: s.clone(),
                carrier: list(),
                source: "s".into(),
            }],
            hyps: hyps
                .into_iter()
                .map(|term| Hyp {
                    term,
                    origin: "given".into(),
                })
                .collect(),
            claim,
        };
        normalize(&mut goal).unwrap();
        reads::normalize(&mut goal).unwrap();
        lower::lower(&goal).unwrap().iter().all(|rows| {
            search::refute(rows).is_some_and(|weights| kernel::check(rows, &weights).unwrap())
        })
    }

    #[test]
    fn clipped_prefix_lengths_and_reads_agree_with_concrete_lists() {
        let s = Bv::new("s");
        let cut = last(s.var());
        let prefix = subrange(s.var(), cut);
        for len in 0..=3i32 {
            let n = eq(seq_len(s.var()), int(len));
            assert!(refutes(
                &s,
                vec![n.clone()],
                eq(seq_len(prefix.clone()), int((len - 1).max(0)))
            ));
            assert!(!refutes(
                &s,
                vec![n.clone()],
                eq(seq_len(prefix.clone()), int(len + 1))
            ));
            for i in -1..=len + 1 {
                let mut hyps = vec![n.clone()];
                if (0..len).contains(&i) {
                    hyps.push(eq(seq_get(s.var(), int(i)), int(i + 7)));
                }
                let expected = if (0..len - 1).contains(&i) { i + 7 } else { 0 };
                let read = seq_get(prefix.clone(), int(i));
                assert!(
                    refutes(&s, hyps.clone(), eq(read.clone(), int(expected))),
                    "len {len}, index {i}"
                );
                assert!(
                    !refutes(&s, hyps, eq(read, int(expected + 1))),
                    "false read at {len},{i}"
                );
            }
        }
    }

    #[test]
    fn prefix_and_update_commute_at_every_slot_including_outside() {
        let s = Bv::new("s");
        let cut = last(s.var());
        let prefix = subrange(s.var(), cut.clone());
        for len in 0..=3i32 {
            for i in -1..=len + 1 {
                let changed = subrange(update(s.var(), int(i), int(9)), cut.clone());
                let n = eq(seq_len(s.var()), int(len));
                assert!(refutes(
                    &s,
                    vec![n.clone()],
                    eq(changed.clone(), update(prefix.clone(), int(i), int(9)))
                ));
                let mut hyps = vec![n];
                if (0..len).contains(&i) {
                    hyps.push(eq(seq_get(s.var(), int(i)), int(8)));
                }
                let unchanged = eq(changed, prefix.clone());
                assert_eq!(
                    refutes(&s, hyps.clone(), unchanged.clone()),
                    !(0..len - 1).contains(&i)
                );
                assert_eq!(
                    refutes(&s, hyps, ukehi::term::not(unchanged)),
                    (0..len - 1).contains(&i)
                );
            }
        }
    }

    #[test]
    fn a_different_upper_endpoint_is_preserved() {
        let s = Bv::new("s");
        let other = Bv::new("other");
        let original = subrange(s.var(), last(other.var()));
        let mut goal = Goal {
            binders: [&s, &other]
                .into_iter()
                .map(|v| GoalBinder {
                    bv: v.clone(),
                    carrier: list(),
                    source: "base".into(),
                })
                .collect(),
            claim: eq(seq_len(original.clone()), int(0)),
            hyps: vec![],
        };
        normalize(&mut goal).unwrap();
        assert_eq!(goal.claim, eq(seq_len(original), int(0)));
        assert_eq!(goal.binders.len(), 2);
        assert!(goal.hyps.is_empty());
    }
}
