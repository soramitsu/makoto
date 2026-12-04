//! Exact low-mask identities and guarded remainder removal. A positive
//! divisor d satisfies x % d = x on 0 <= x < d. When an interval cannot
//! establish the guard, check both cases with the original counterexample
//! rules, preserving the remainder in the complement.
use super::{cases, ranges};
use std::collections::{BTreeSet, HashSet};
use ukehi::term::{and, infix, int, le, lt, not, Bid, Op, Term};
use ukehi::{DefinitionBodies, Goal, Hyp};
type R<T> = Result<T, String>;
const LIMIT: &str = "native proof limit: word identity cases";

struct Pass<'a> {
    outer: BTreeSet<Bid>,
    pending: Vec<(Term, Term)>,
    seen: HashSet<Term>,
    apply: Option<&'a Term>,
    fuel: usize,
    changed: bool,
}
impl Pass<'_> {
    fn walk(&mut self, t: &mut Term, d: usize) -> R<()> {
        if d > 128 {
            return Err(LIMIT.into());
        }
        self.fuel = self.fuel.checked_sub(1).ok_or(LIMIT)?;
        if self.apply == Some(t) {
            let Term::Infix(Op::Mod, n, _) = t else {
                return Err(LIMIT.into());
            };
            *t = (**n).clone();
            self.changed = true;
            return Ok(());
        }
        let mut ch = |x: &mut Term| self.walk(x, d + 1);
        match t {
            Term::Infix(_, a, b) | Term::StructUpdate(a, _, b) => {
                ch(a)?;
                ch(b)?;
            }
            Term::Not(a) | Term::Neg(a) | Term::BNot(a) | Term::Proj(a, _) => ch(a)?,
            Term::Ite(c, a, b) | Term::CIte(_, c, a, b) => {
                ch(c)?;
                ch(a)?;
                ch(b)?;
            }
            Term::App(_, xs) | Term::ListLit(_, xs) => {
                for x in xs {
                    ch(x)?;
                }
            }
            Term::StructLit(_, fs) => {
                for (_, x) in fs {
                    ch(x)?;
                }
            }
            // A conditional rewrite is scoped only over outer binders.
            _ => {}
        }
        if let Term::App(f, xs) = t {
            if let (
                Term::Const(name @ ("Makoto.band" | "Makoto.bor" | "Makoto.bxor")),
                [Term::Nat(w), signed, a, b],
            ) = (f.as_ref(), xs.as_slice())
            {
                if let Ok(width @ 1..=64) = u32::try_from(w) {
                    let sign = match signed {
                        Term::BTrue => true,
                        Term::BFalse => false,
                        _ => return Ok(()),
                    };
                    let modulus = 1i128 << width;
                    let literal = |t: &Term| match t {
                        Term::Int(n) => i128::try_from(n).ok().map(|n| n.rem_euclid(modulus)),
                        _ => None,
                    };
                    let masked = literal(b)
                        .map(|n| (a, n))
                        .or_else(|| literal(a).map(|n| (b, n)));
                    if let Some((x, n)) = masked {
                        let reduced = match (*name, n) {
                            ("Makoto.band", m)
                                if (m + 1).count_ones() == 1 && (!sign || m < modulus / 2) =>
                            {
                                Some(if m == 0 {
                                    int(0)
                                } else {
                                    infix(Op::Mod, x.clone(), int(m + 1))
                                })
                            }
                            ("Makoto.bor" | "Makoto.bxor", 0) if !sign => {
                                Some(infix(Op::Mod, x.clone(), int(modulus)))
                            }
                            _ => None,
                        };
                        if let Some(v) = reduced {
                            *t = v;
                            self.changed = true;
                        }
                    }
                }
            }
        }
        if self.pending.len() < 10 && self.apply.is_none() && !self.seen.contains(t) {
            if let Term::Infix(Op::Mod, n, m) = t {
                if let Term::Int(k) = m.as_ref() {
                    if i128::try_from(&*k).is_ok_and(|k| k > 1)
                        && cases::closed_outer(n, &self.outer, None, &mut 48)
                    {
                        let guard =
                            and(le(int(0), (**n).clone()), lt((**n).clone(), (**m).clone()));
                        let term = t.clone();
                        self.seen.insert(term.clone());
                        self.pending.push((term, guard));
                    }
                }
            }
        }
        Ok(())
    }
    fn goal(&mut self, g: &mut Goal) -> R<()> {
        self.walk(&mut g.claim, 0)?;
        for h in &mut g.hyps {
            self.walk(&mut h.term, 0)?;
        }
        Ok(())
    }
}

pub(super) fn goals(source: &Goal, defs: &DefinitionBodies) -> R<Vec<Goal>> {
    let mut first = source.clone();
    cases::simplify(&mut first, &[])?;
    if let Ok(expanded) = defs.unfold(&first) {
        first = expanded;
    }
    let outer = first
        .binders
        .iter()
        .map(|b| b.bv.id)
        .collect::<BTreeSet<_>>();
    let mut scan = Pass {
        outer: outer.clone(),
        pending: vec![],
        seen: HashSet::new(),
        apply: None,
        fuel: 60_000,
        changed: false,
    };
    scan.goal(&mut first)?;
    if scan.pending.is_empty() && !scan.changed {
        return Err("no observed word identities".into());
    }
    let mut goals = vec![first];
    let mut splits = 0;
    for (term, guard) in scan.pending {
        let mut next = vec![];
        for mut g in goals {
            let mut guard_goal = g.clone();
            guard_goal.claim = guard.clone();
            if !ranges::establish(&guard_goal) {
                if splits >= 3 {
                    next.push(g);
                    continue;
                }
                let mut other = g.clone();
                other.hyps.push(Hyp {
                    origin: "remainder outside identity range".into(),
                    term: not(guard.clone()),
                });
                next.push(other);
                g.hyps.push(Hyp {
                    origin: "remainder identity range".into(),
                    term: guard.clone(),
                });
            }
            let mut pass = Pass {
                outer: outer.clone(),
                pending: vec![],
                seen: HashSet::new(),
                apply: Some(&term),
                fuel: 60_000,
                changed: false,
            };
            pass.goal(&mut g)?;
            next.push(g);
        }
        if next.len() > 8 {
            return Err(LIMIT.into());
        }
        if next.len() > 1 {
            splits += 1;
        }
        goals = next;
    }
    Ok(goals)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ukehi::term::{app, eq, int, nat, Bv, Carrier};
    use ukehi::GoalBinder;
    fn goal(sign: bool, mask: i128, input: &Bv, expect: Term) -> Goal {
        let bit = app(
            Term::Const("Makoto.band"),
            vec![
                nat(8),
                if sign { Term::BTrue } else { Term::BFalse },
                input.var(),
                int(mask),
            ],
        );
        Goal {
            binders: vec![GoalBinder {
                bv: input.clone(),
                carrier: Carrier::Int,
                source: String::new(),
            }],
            hyps: vec![],
            claim: eq(bit, expect),
        }
    }
    #[test]
    fn signed_masks_keep_the_sign_bit_and_remainders_keep_the_boundary() {
        let x = Bv::new("x");
        let defs = DefinitionBodies::default();
        // With all eight mask bits set the signed answer at 255 is -1.
        assert!(goals(&goal(true, 255, &x, int(255)), &defs).is_err());
        for signed in [true, false] {
            let g = goal(signed, 15, &x, x.var());
            let parts = goals(&g, &defs).unwrap();
            assert_eq!(parts.len(), 2);
            assert!(parts.iter().any(|p|matches!(&p.claim,Term::Infix(Op::Eq, l, _) if matches!(l.as_ref(),Term::Infix(Op::Mod,..)))));
            let mut outside = g;
            outside.hyps.push(Hyp {
                term: eq(x.var(), int(16)),
                origin: String::new(),
            });
            let mut parts = goals(&outside, &defs).unwrap();
            for p in &mut parts {
                defs.compute(p);
            }
            assert!(parts
                .iter()
                .any(|p| p.claim == Term::False && !p.hyps.iter().any(|h| h.term == Term::False)));
        }
    }
}
