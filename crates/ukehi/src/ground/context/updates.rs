//! Concrete cells survive a store to a different in-range index. Respect the
//! prelude's out-of-range no-op and never reverse an overwritten cell.
use super::*;
use crate::term::{seq_get, seq_len};

impl Known<'_> {
    fn list_pair(&self, a: &Term, b: &Term) -> Option<(Bid, Bid)> {
        let (Term::Var(i), Term::Var(j)) = (a, b) else {
            return None;
        };
        let (i, j) = (self.root(*i), self.root(*j));
        if !matches!(self.outer.get(&i), Some(Carrier::List(_)))
            || self.outer.get(&i) != self.outer.get(&j)
        {
            return None;
        }
        Some((i.min(j), i.max(j)))
    }
    pub(super) fn list_equality(&mut self, a: &Term, b: &Term) {
        let Some((i, j)) = self.list_pair(a, b) else {
            return;
        };
        if i != j && self.equal_lists.len() < 256 {
            self.changed |= self.equal_lists.insert((i, j));
        }
    }
    pub(super) fn same_list(&self, a: &Term, b: &Term) -> bool {
        if self.schemas.is_none() {
            return false;
        }
        let Some((i, j)) = self.list_pair(a, b) else {
            return false;
        };
        if i == j {
            return true;
        }
        let mut seen = BTreeSet::new();
        let mut pending = vec![i];
        while let Some(at) = pending.pop() {
            if at == j {
                return true;
            }
            if !seen.insert(at) {
                continue;
            }
            for &(l, r) in &self.equal_lists {
                if l == at {
                    pending.push(r);
                }
                if r == at {
                    pending.push(l);
                }
            }
        }
        false
    }

    pub(super) fn update_fact(&mut self, lhs: &Term, rhs: &Term, ev: &mut Eval, depth: usize) {
        let (Term::Var(after), Term::App(f, args)) = (lhs, rhs) else {
            return;
        };
        let (Term::Const("Makoto.Seq.update"), [Term::Var(before), idx, rhs]) =
            (f.as_ref(), args.as_slice())
        else {
            return;
        };
        if !matches!(self.outer.get(after), Some(Carrier::List(_)))
            || self.outer.get(before) != self.outer.get(after)
        {
            return;
        }
        let before = Term::Var(*before);
        let after = Term::Var(*after);
        let Some(n) = self
            .read(&seq_len(before.clone()), ev, depth + 1)
            .or_else(|| self.read(&seq_len(after.clone()), ev, depth + 1))
            .and_then(|v| v.number())
            .filter(|n| (0..=512).contains(n))
        else {
            return;
        };
        for seq in [&before, &after] {
            self.value_at(&seq_len(seq.clone()), V::Int(n), ev, depth + 1);
        }
        let Some(i) = self.read(idx, ev, depth + 1).and_then(|v| v.number()) else {
            return;
        };
        for j in 0..n {
            if ev.fuel == 0 || self.conflict {
                return;
            }
            let dest = seq_get(after.clone(), int(j));
            let src = if i == j {
                rhs.clone()
            } else {
                seq_get(before.clone(), int(j))
            };
            if let Some(v) = self.read(&src, ev, depth + 1) {
                self.value_at(&dest, v.clone(), ev, depth + 1);
                self.conflict |= self
                    .read(&dest, ev, depth + 1)
                    .is_some_and(|actual| actual != v);
            } else if let Some(v) = self.read(&dest, ev, depth + 1) {
                self.value_at(&src, v, ev, depth + 1);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::term::{app, eq, Bv};
    use crate::{GoalBinder, Hyp};
    #[test]
    fn an_unchanged_symbolic_buffer_survives_only_selected_returns() {
        let a = Bv::new("before");
        let b = Bv::new("middle");
        let c = Bv::new("after");
        let flag = Bv::new("returned");
        let list = Carrier::List(Box::new(Carrier::Int));
        for returned in [true, false] {
            let chosen = eq(flag.var(), Term::BTrue);
            let mut g = Goal {
                binders: [
                    (&a, list.clone()),
                    (&b, list.clone()),
                    (&c, list.clone()),
                    (&flag, Carrier::Bool),
                ]
                .into_iter()
                .map(|(v, carrier)| GoalBinder {
                    bv: v.clone(),
                    carrier,
                    source: String::new(),
                })
                .collect(),
                hyps: [
                    eq(
                        flag.var(),
                        if returned { Term::BTrue } else { Term::BFalse },
                    ),
                    crate::term::imp(chosen.clone(), eq(a.var(), b.var())),
                    crate::term::imp(chosen, eq(b.var(), c.var())),
                ]
                .into_iter()
                .map(|term| Hyp {
                    term,
                    origin: String::new(),
                })
                .collect(),
                claim: eq(a.var(), c.var()),
            };
            crate::DefinitionBodies::default().evaluate_encodings(&mut g);
            assert_eq!(g.claim == Term::True, returned);
        }
    }
    #[test]
    fn store_transports_known_cells_but_never_the_overwritten_value() {
        let a = Bv::new("before");
        let b = Bv::new("after");
        let c = Carrier::List(Box::new(Carrier::Int));
        let defs = crate::DefinitionBodies::default();
        for (i, at, want, accepted) in [
            (1, 1, 7, true),
            (1, 1, 4, false),
            (1, 0, 3, true),
            (12, 0, 3, true),
            (-1, 0, 3, true),
        ] {
            let mut g = Goal {
                binders: [&a, &b]
                    .iter()
                    .map(|b| GoalBinder {
                        bv: (**b).clone(),
                        carrier: c.clone(),
                        source: String::new(),
                    })
                    .collect(),
                hyps: [
                    eq(seq_len(a.var()), int(4)),
                    eq(seq_get(a.var(), int(0)), int(3)),
                    eq(
                        b.var(),
                        app(
                            Term::Const("Makoto.Seq.update"),
                            vec![a.var(), int(i), int(7)],
                        ),
                    ),
                ]
                .into_iter()
                .map(|term| Hyp {
                    term,
                    origin: String::new(),
                })
                .collect(),
                claim: eq(seq_get(b.var(), int(at)), int(want)),
            };
            defs.evaluate_encodings(&mut g);
            assert_eq!(g.claim == Term::True, accepted, "index {i}, read {at}");
        }
    }
}
