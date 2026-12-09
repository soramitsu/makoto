//! Split an integer argument using a regenerated predicate consisting exactly
//! of a disjunction of literal equalities. Retain the complementary branch.
use super::{cases, derivation, frames};
use std::collections::BTreeSet;
use ukehi::term::{eq, int, not, Bid, Carrier, Op, Term};
use ukehi::{DefinitionBodies, Goal};

fn literals(t: &Term, x: Bid, values: &mut BTreeSet<i128>, budget: &mut usize) -> Option<()> {
    *budget = budget.checked_sub(1)?;
    match t {
        Term::False => Some(()),
        Term::Infix(Op::Or, a, b) => {
            literals(a, x, values, budget)?;
            literals(b, x, values, budget)
        }
        Term::Ite(c, a, b) | Term::CIte(Carrier::Prop, c, a, b) if a.as_ref() == &Term::True => {
            literals(c, x, values, budget)?;
            literals(b, x, values, budget)
        }
        Term::Infix(Op::Eq, a, b) => {
            let (Term::Var(id), Term::Int(n)) = (a.as_ref(), b.as_ref()) else {
                return None;
            };
            if *id != x {
                return None;
            }
            values.insert(i128::try_from(n).ok()?);
            (values.len() <= 8).then_some(())
        }
        _ => None,
    }
}
fn observed(g: &Goal, defs: &DefinitionBodies) -> Option<(Term, Bid, BTreeSet<i128>)> {
    let outer = g.binders.iter().map(|b| b.bv.id).collect();
    let mut todo: Vec<_> = g.hyps.iter().map(|h| &h.term).collect();
    todo.push(&g.claim);
    let mut room = 8192usize;
    while let Some(t) = todo.pop() {
        room = room.checked_sub(1)?;
        if let Term::App(_, args) = t {
            if let [Term::Var(id)] = args.as_slice() {
                if g.binders
                    .iter()
                    .any(|b| b.bv.id == *id && b.carrier == Carrier::Int)
                {
                    if let Some(body) = defs.observed_body(t, &outer) {
                        let mut vals = BTreeSet::new();
                        if literals(&body, *id, &mut vals, &mut 48).is_some() && vals.len() >= 2 {
                            return Some((t.clone(), *id, vals));
                        }
                    }
                }
            }
        }
        match t {
            Term::Match(s, arms) => {
                todo.push(s);
                todo.extend(arms.iter().map(|(_, a)| a));
            }
            _ => todo.extend(cases::children(t)),
        }
    }
    None
}

fn arithmetic_laws(g: &mut Goal, defs: &DefinitionBodies) {
    use std::collections::HashSet;
    use ukehi::term::{and, imp, infix, le, lt};
    let outer = g.binders.iter().map(|b| b.bv.id).collect();
    let mut seen = HashSet::new();
    let mut todo = vec![&g.claim];
    todo.extend(g.hyps.iter().rev().map(|h| &h.term));
    let mut facts = Vec::new();
    let mut fuel = 8192usize;
    while let Some(t) = todo.pop() {
        if fuel == 0 || facts.len() >= 40 {
            break;
        }
        fuel -= 1;
        if seen.insert(t) && cases::closed_outer(t, &outer, None, &mut 96) {
            match t {
                Term::Infix(Op::Eq, a, b) => {
                    for (call, flag) in [(a, b), (b, a)] {
                        if let Term::App(f, args) = call.as_ref() {
                            if let (Term::Const("Makoto.toBool" | "decide"), [p]) =
                                (f.as_ref(), args.as_slice())
                            {
                                let truth = match flag.as_ref() {
                                    Term::BTrue => true,
                                    Term::BFalse => false,
                                    _ => continue,
                                };
                                // This equality may itself be under a guard.
                                facts.push(imp(
                                    t.clone(),
                                    if truth { p.clone() } else { not(p.clone()) },
                                ));
                            }
                        }
                    }
                }
                Term::Infix(Op::Mod, n, d) => {
                    if let Term::Int(k) = d.as_ref() {
                        if let Ok(k) = i128::try_from(k) {
                            if k > 0 && k <= i128::MAX / 2 {
                                let divisible = eq(t.clone(), int(0));
                                facts.push(imp(
                                    and(divisible, lt(int(0), (**n).clone())),
                                    le(int(k), (**n).clone()),
                                ));
                                for i in [-1i128, 0, 1] {
                                    let lo = i * k;
                                    let guard = and(
                                        le(int(lo), (**n).clone()),
                                        lt((**n).clone(), int(lo + k)),
                                    );
                                    facts.push(imp(
                                        guard,
                                        eq(t.clone(), infix(Op::Sub, (**n).clone(), int(lo))),
                                    ));
                                }
                            }
                        }
                    }
                }
                Term::App(head, args) if args.iter().any(|t| matches!(t, Term::Int(_))) => {
                    if let Term::SpecFn { module, name } = head.as_ref() {
                        if defs
                            .datatypes()
                            .signature(module, name)
                            .is_some_and(|(_, k)| k == &Carrier::Int)
                            && defs.unfold_head(t).ok().flatten().is_some()
                        {
                            if let Some(body) = defs.observed_body(t, &outer) {
                                facts.push(eq(t.clone(), body));
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        todo.extend(cases::children(t));
    }
    g.hyps.extend(facts.into_iter().map(|term| ukehi::Hyp {
        term,
        origin: "integer division interval or declaration equation".into(),
    }));
}

pub(super) fn goals(g: &Goal, defs: &DefinitionBodies) -> Result<Vec<Goal>, String> {
    let mut original = g.clone();
    // Boolean assignments still refer to their original SSA variables here.
    // Project a forced path before integer and constructor substitution.
    frames::simplify_guards(&mut original);
    let g = &original;
    let mut inputs = Vec::new();
    if let Some((call, x, vals)) = observed(g, defs) {
        let mut rest = vec![not(call.clone())];
        for n in vals {
            let test = eq(Term::Var(x), int(n));
            rest.push(not(test.clone()));
            let mut part = g.clone();
            cases::simplify(&mut part, &[test, call.clone()])?;
            inputs.push(part);
        }
        let mut part = g.clone();
        cases::simplify(&mut part, &rest)?;
        inputs.push(part);
    } else {
        inputs = derivation::numeric_match_cases(g, defs)?;
    }
    let mut out = Vec::new();
    for mut p in inputs {
        for _ in 0..2 {
            defs.compute(&mut p);
            frames::simplify_guards(&mut p);
            cases::simplify(&mut p, &[])?;
            cases::propagate_constructors(&mut p)?;
        }
        let parts = if matches!(&p.claim, Term::Match(..)) {
            derivation::contract_goals(&p, defs).unwrap_or_else(|_| vec![p])
        } else {
            vec![p]
        };
        for mut part in parts {
            arithmetic_laws(&mut part, defs);
            defs.compute(&mut part);
            cases::simplify(&mut part, &[])?;
            out.push(part);
        }
        if out.len() > 128 {
            return Err("native proof limit: integer predicate cases".into());
        }
    }
    Ok(out)
}
#[cfg(test)]
mod tests {
    use super::*;
    use ukehi::term::{infix, Bv};
    #[test]
    fn only_an_exact_disjunction_can_define_a_finite_domain() {
        let x = Bv::new("a");
        let y = Bv::new("b");
        for (op, var, ok) in [
            (Op::Or, x.var(), true),
            (Op::And, x.var(), false),
            (Op::Or, y.var(), false),
        ] {
            let term = infix(op, eq(x.var(), int(0)), eq(var, int(2)));
            let mut values = BTreeSet::new();
            assert_eq!(literals(&term, x.id, &mut values, &mut 64).is_some(), ok);
            if ok {
                assert_eq!(values, BTreeSet::from([0, 2]));
            }
        }
    }
}

#[test]
fn derived_laws_hold_even_when_the_observed_comparison_is_false() {
    use ukehi::term::{and, app, app1, imp, infix, lt};
    let (_, defs) =
        super::replay_tests::generate("spec fn double(n: int) -> int { n * 2 } fn main() {}");
    for n in -9..=9 {
        let p = lt(int(n), int(0));
        let call = app(
            Term::SpecFn {
                module: "main".into(),
                name: "double".into(),
            },
            vec![int(n)],
        );
        let rem = infix(Op::Mod, int(n), int(4));
        for flag in [Term::BTrue, Term::BFalse] {
            let test = eq(flag.clone(), app1("decide", p.clone()));
            let claim = and(
                test.clone(),
                and(eq(rem.clone(), int(0)), eq(call.clone(), int(2 * n))),
            );
            let mut g = Goal {
                binders: vec![],
                hyps: vec![],
                claim,
            };
            arithmetic_laws(&mut g, &defs);
            let expected = imp(
                test,
                if flag == Term::BTrue {
                    p.clone()
                } else {
                    not(p.clone())
                },
            );
            assert!(g.hyps.iter().any(|h| h.term == expected));
            assert!(g
                .hyps
                .iter()
                .any(|h| matches!(&h.term,Term::Infix(Op::Eq,a,_) if **a==call)));
            assert_eq!(g.hyps.len(), 6); // Decision, definition, divisibility, and three adjacent intervals.
            for h in g.hyps {
                let mut closed = Goal {
                    binders: vec![],
                    hyps: vec![],
                    claim: h.term.clone(),
                };
                defs.compute(&mut closed);
                assert_eq!(closed.claim, Term::True, "{:?}", h.term);
            }
        }
    }
}
