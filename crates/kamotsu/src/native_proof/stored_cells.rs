//! Evaluate fixed integer-list slots using unconditional SSA store identities.
//! A hit needs a proved valid slot; a store to any distinct index preserves it.
use std::collections::{BTreeMap, BTreeSet, HashSet};
use ukehi::term::{seq_get, Bid, Carrier, Op, Term};
use ukehi::Goal;
fn args<'a>(t: &'a Term, n: &'static str) -> Option<&'a [Term]> {
    match t {
        Term::App(f, x) if **f == Term::Const(n) => Some(x),
        _ => None,
    }
}
fn store(t: &Term) -> Option<(&Term, &Term, &Term)> {
    let [s, k, v] = args(t, "Makoto.Seq.update")? else {
        return None;
    };
    Some((s, k, v))
}
fn root(mut t: &Term) -> &Term {
    while let Some((s, _, _)) = store(t) {
        t = s;
    }
    t
}
struct Stores<'a> {
    aliases: BTreeMap<Bid, &'a Term>,
    sizes: Vec<(&'a Term, i128)>,
    valid: HashSet<(&'a Term, i128)>,
    fuel: usize,
}
impl Stores<'_> {
    fn resolve(&mut self, list: &Term, i: i128) -> Option<Term> {
        let mut s = list;
        let mut seen = BTreeSet::new();
        for _ in 0..32 {
            self.fuel = self.fuel.checked_sub(1)?;
            if let Term::Var(v) = s {
                if !seen.insert(*v) {
                    return None;
                }
                if let Some(rhs) = self.aliases.get(v) {
                    s = rhs;
                    continue;
                }
            }
            if let Some((base, idx, val)) = store(s) {
                let Term::Int(k) = idx else {
                    return None;
                };
                if i128::try_from(k).ok()? != i {
                    s = base;
                    continue;
                }
                if self
                    .sizes
                    .iter()
                    .any(|(s, n)| *s == root(base) && i >= 0 && i < *n)
                    || i >= 0 && self.valid.contains(&(root(base), i))
                {
                    return super::prefix_copy::bounded(val, &mut 128).then(|| val.clone());
                }
                return None;
            }
            return (s != list).then(|| seq_get(s.clone(), ukehi::term::int(i)));
        }
        None
    }
    fn rewrite(&mut self, t: &mut Term, depth: usize) -> Option<()> {
        if depth > 48 {
            return None;
        }
        self.fuel = self.fuel.checked_sub(1)?;
        if let Some([s, Term::Int(n)]) = args(t, "Makoto.Seq.get") {
            if let Some(mut v) = self.resolve(s, i128::try_from(n).ok()?) {
                self.rewrite(&mut v, depth + 1)?;
                *t = v;
                return Some(());
            }
        }
        match t {
            Term::Infix(_, a, b) => {
                self.rewrite(a, depth + 1)?;
                self.rewrite(b, depth + 1)?;
            }
            Term::App(_, xs) => {
                for x in xs {
                    self.rewrite(x, depth + 1)?;
                }
            }
            Term::Proj(a, _) | Term::Neg(a) | Term::Not(a) => self.rewrite(a, depth + 1)?,
            _ => {}
        }
        Some(())
    }
}
pub(super) fn on_claim(goal: &mut Goal) {
    let mut pass = Stores {
        aliases: BTreeMap::new(),
        sizes: vec![],
        valid: HashSet::new(),
        fuel: 2048,
    };
    if goal.hyps.len() > 512 {
        return;
    }
    let lists: BTreeSet<_> = goal
        .binders
        .iter()
        .filter(|b| matches!(&b.carrier,Carrier::List(c)if **c==Carrier::Int))
        .map(|b| b.bv.id)
        .collect();
    for h in &goal.hyps {
        if let Term::Infix(Op::Eq, l, r) = &h.term {
            for (a, b) in [(l, r), (r, l)] {
                if let Term::Var(v) = a.as_ref() {
                    if lists.contains(v) && store(b).is_some() {
                        pass.aliases.entry(*v).or_insert(b);
                    }
                }
                if let (Some([s]), Term::Int(n)) = (args(a, "Makoto.Seq.len"), b.as_ref()) {
                    if let Ok(n) = i128::try_from(n) {
                        pass.sizes.push((root(s), n));
                    }
                }
            }
        }
        if let Term::Infix(Op::Lt, i, b) = &h.term {
            if let (Term::Int(i), Some([s])) = (i.as_ref(), args(b, "Makoto.Seq.len")) {
                if let Ok(i) = i128::try_from(i) {
                    pass.valid.insert((root(s), i));
                }
            }
        }
    }
    if !pass.aliases.is_empty() {
        let mut out = goal.claim.clone();
        if pass.rewrite(&mut out, 0).is_some() {
            goal.claim = out;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ukehi::term::{app, eq, int, seq_len, Bv};
    use ukehi::{GoalBinder, Hyp};
    #[test]
    fn a_symbolic_store_cannot_supply_the_value_at_another_or_invalid_slot() {
        use ukehi::term::{le, lt};
        let (s, i, j) = (Bv::new("s"), Bv::new("i"), Bv::new("j"));
        let updated = app(
            Term::Const("Makoto.Seq.update"),
            vec![s.var(), i.var(), int(42)],
        );
        let h = |term| Hyp {
            term,
            origin: "test".into(),
        };
        let mut g = Goal {
            binders: [
                (&s, Carrier::List(Box::new(Carrier::Int))),
                (&i, Carrier::Int),
                (&j, Carrier::Int),
            ]
            .into_iter()
            .map(|(bv, carrier)| GoalBinder {
                bv: bv.clone(),
                carrier,
                source: "test".into(),
            })
            .collect(),
            hyps: vec![
                h(le(int(0), i.var())),
                h(lt(i.var(), seq_len(s.var()))),
                h(eq(i.var(), j.var())),
            ],
            claim: eq(seq_get(updated, j.var()), int(42)),
        };
        let d = ukehi::DefinitionBodies::default();
        let accepts = |g: &Goal| {
            symbolic_hit(g, &d)
                .is_some_and(|m| m.iter().all(|r| super::super::search::refute(r).is_some()))
        };
        assert!(accepts(&g));
        g.hyps.pop();
        assert!(!accepts(&g));
        g.hyps = vec![h(eq(i.var(), j.var())), h(eq(i.var(), int(-1)))];
        assert!(!accepts(&g));
    }

    #[test]
    fn a_store_hit_needs_a_valid_slot_and_distinct_indices_are_preserved() {
        let list = Carrier::List(Box::new(Carrier::Int));
        let (s, a) = (Bv::new("base"), Bv::new("changed"));
        let store = |v| {
            app(
                Term::Const("Makoto.Seq.update"),
                vec![s.var(), int(2), int(v)],
            )
        };
        let mut g = Goal {
            binders: [&s, &a]
                .into_iter()
                .map(|b| GoalBinder {
                    bv: b.clone(),
                    carrier: list.clone(),
                    source: "test".into(),
                })
                .collect(),
            hyps: vec![Hyp {
                term: eq(a.var(), store(17)),
                origin: "store".into(),
            }],
            claim: seq_get(a.var(), int(2)),
        };
        on_claim(&mut g);
        assert_eq!(g.claim, seq_get(a.var(), int(2)));
        g.claim = seq_get(a.var(), int(1));
        on_claim(&mut g);
        assert_eq!(g.claim, seq_get(s.var(), int(1)));
        g.hyps.push(Hyp {
            term: eq(seq_len(s.var()), int(2)),
            origin: "out of bounds".into(),
        });
        g.claim = seq_get(a.var(), int(2));
        on_claim(&mut g);
        assert_eq!(g.claim, seq_get(a.var(), int(2)));
        g.hyps.pop();
        g.hyps.push(Hyp {
            term: eq(seq_len(s.var()), int(3)),
            origin: "in bounds".into(),
        });
        on_claim(&mut g);
        assert_eq!(g.claim, int(17));
    }
}

/// Expose the value of a symbolic store in a claimed read equality. The
/// matching-index and range requirements stay as antecedents of the read law.
pub(super) fn symbolic_hit(
    input: &Goal,
    defs: &ukehi::DefinitionBodies,
) -> Option<super::Branches> {
    use ukehi::term::{and, eq, imp, int, le, lt, seq_len};
    let mut g = input.clone();
    if g.hyps.len() > 256 || g.binders.len() > 4096 {
        return None;
    }
    let Term::Infix(Op::Eq, a, b) = &g.claim else {
        return None;
    };
    if args(a, "Makoto.Seq.get").is_none() && args(b, "Makoto.Seq.get").is_none() {
        return None;
    }
    super::context::simplify(&mut g).ok()?;
    super::packed::normalize(&mut g).ok()?;
    let Term::Infix(Op::Eq, a, b) = &g.claim else {
        return None;
    };
    let (s, i) = [a, b]
        .into_iter()
        .find_map(|t| match args(t, "Makoto.Seq.get")? {
            [s, i] => Some((s, i)),
            _ => None,
        })?;
    let (s, i) = (s.clone(), i.clone());
    let update = store(&s).or_else(|| {
        g.hyps.iter().rev().find_map(|h| match &h.term {
            Term::Infix(Op::Eq, l, r) if **l == s => store(r),
            Term::Infix(Op::Eq, l, r) if **r == s => store(l),
            _ => None,
        })
    })?;
    let (base, k, v) = (update.0.clone(), update.1.clone(), update.2.clone());
    let same = eq(i.clone(), k.clone());
    let valid = and(le(int(0), k.clone()), lt(k.clone(), seq_len(base)));
    let mut rows = vec![];
    let mut matched = g.clone();
    matched.claim = same.clone();
    if let Some(m) = super::linear_slice::branches(&matched) {
        rows.extend(m);
        g.hyps.push(ukehi::Hyp {
            term: same.clone(),
            origin: "checked equality of store and read indices".into(),
        });
    }
    g.hyps.push(ukehi::Hyp {
        term: imp(and(same, valid), eq(seq_get(s, i), v)),
        origin: "symbolic in-range store read".into(),
    });
    defs.compute(&mut g);
    if super::congruence::ordered(&g) {
        rows.push(vec![vec![-1]]);
        return Some(rows);
    }
    let (mut rest, _) = super::congruence::arithmetic::matrices(&g, defs).ok()?;
    rows.append(&mut rest);
    Some(rows)
}
