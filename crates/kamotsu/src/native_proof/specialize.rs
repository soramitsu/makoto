//! Select integer instances of positive quantified facts by matching terms
//! in their consequent against observations in the goal. Keep every guard
//! preceding the consequent, even when it precedes the quantifier itself.
use super::instantiate::instance;
use std::collections::{BTreeMap, BTreeSet};
use ukehi::term::{imp, Bid, Carrier, Op, Term};
use ukehi::{Goal, Hyp};

fn children(t: &Term) -> Vec<&Term> {
    match t {
        Term::Infix(_, a, b) | Term::StructUpdate(a, _, b) => vec![a, b],
        Term::Proj(a, _) | Term::Neg(a) | Term::Not(a) | Term::BNot(a) => vec![a],
        Term::CIte(_, c, a, b) | Term::Ite(c, a, b) => vec![c, a, b],
        Term::App(_, xs) | Term::ListLit(_, xs) => xs.iter().collect(),
        Term::StructLit(_, fs) => fs.iter().map(|(_, v)| v).collect(),
        _ => vec![],
    }
}
fn observations<'a>(root: &'a Term, max: usize) -> Vec<&'a Term> {
    let mut candidates = vec![];
    let mut todo = vec![root];
    let mut fuel = 1024;
    while let Some(t) = todo.pop() {
        if fuel == 0 || candidates.len() == max {
            break;
        }
        fuel -= 1;
        if matches!(t, Term::App(..) | Term::Infix(_, _, _) | Term::Proj(..))
            && !candidates.contains(&t)
        {
            candidates.push(t);
        }
        todo.extend(children(t));
    }
    candidates
}
fn integer(t: &Term, ints: &BTreeSet<Bid>, fuel: &mut usize) -> bool {
    if *fuel == 0 {
        return false;
    }
    *fuel -= 1;
    match t {
        Term::Var(id) => ints.contains(id),
        Term::Int(_) => true,
        Term::Neg(x) => integer(x, ints, fuel),
        Term::Infix(Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Mod, a, b) => {
            integer(a, ints, fuel) && integer(b, ints, fuel)
        }
        _ => false,
    }
}

fn matches<'a>(
    p: &Term,
    t: &'a Term,
    vars: &[Bid],
    ints: &BTreeSet<Bid>,
    bound: &mut BTreeMap<Bid, &'a Term>,
    fuel: &mut usize,
) -> bool {
    if *fuel == 0 {
        return false;
    }
    *fuel -= 1;
    if let Term::Var(id) = p {
        if vars.contains(id) {
            if !integer(t, ints, &mut 32) {
                return false;
            }
            return match bound.get(id) {
                Some(v) => *v == t,
                None => {
                    bound.insert(*id, t);
                    true
                }
            };
        }
    }
    if p == t {
        return true;
    }
    let mut match_child = |a: &Term, b: &'a Term| matches(a, b, vars, ints, bound, fuel);
    match (p, t) {
        (Term::Infix(o, a, b), Term::Infix(k, x, y)) => {
            o == k && match_child(a, x) && match_child(b, y)
        }
        (Term::App(f, p), Term::App(h, t)) => {
            f == h && p.len() == t.len() && p.iter().zip(t).all(|(a, b)| match_child(a, b))
        }
        (Term::Proj(a, f), Term::Proj(b, k)) => f == k && match_child(a, b),
        (Term::Neg(a), Term::Neg(b))
        | (Term::Not(a), Term::Not(b))
        | (Term::BNot(a), Term::BNot(b)) => match_child(a, b),
        _ => false,
    }
}

struct Pass<'a> {
    outer: BTreeSet<Bid>,
    ints: BTreeSet<Bid>,
    targets: Vec<&'a Term>,
    derived: Vec<Term>,
    fuel: usize,
}
impl Pass<'_> {
    fn project<'a>(
        &mut self,
        t: &'a Term,
        vars: &mut Vec<Bid>,
        guards: &mut Vec<&'a Term>,
        d: usize,
    ) -> Result<(), String> {
        if self.fuel < 128 || self.derived.len() >= 48 || d > 48 {
            return Ok(());
        }
        self.fuel -= 1;
        match t {
            Term::Forall(b, Carrier::Int, body)
                if !self.outer.contains(&b.id) && !vars.contains(&b.id) && vars.len() < 3 =>
            {
                vars.push(b.id);
                self.project(body, vars, guards, d + 1)?;
                vars.pop();
            }
            Term::Infix(Op::And, a, b) => {
                self.project(a, vars, guards, d + 1)?;
                self.project(b, vars, guards, d + 1)?;
            }
            Term::Infix(Op::Imp, g, p) => {
                guards.push(g);
                self.project(p, vars, guards, d + 1)?;
                guards.pop();
            }
            _ if !vars.is_empty() => {
                for p in observations(t, 12) {
                    for target in &self.targets {
                        if self.fuel < 128 || self.derived.len() >= 48 {
                            return Ok(());
                        }
                        let mut env = BTreeMap::new();
                        if !matches(p, target, vars, &self.ints, &mut env, &mut self.fuel)
                            || env.len() != vars.len()
                        {
                            continue;
                        }
                        let env = env.into_iter().collect::<Vec<_>>();
                        // The whole projected conclusion and all its assumptions
                        // are instantiated at the very same outer values.
                        let Some(mut fact) = instance(t, &env, &self.outer, 0, &mut self.fuel)?
                        else {
                            continue;
                        };
                        let mut complete = true;
                        for guard in guards.iter().rev() {
                            let Some(g) = instance(guard, &env, &self.outer, 0, &mut self.fuel)?
                            else {
                                complete = false;
                                break;
                            };
                            fact = imp(g, fact);
                        }
                        if complete && !self.derived.contains(&fact) {
                            self.derived.push(fact);
                        }
                    }
                }
            }
            _ => {}
        }
        Ok(())
    }
}
pub(super) fn extend(g: &mut Goal) -> Result<(), String> {
    let mut p = Pass {
        outer: g.binders.iter().map(|b| b.bv.id).collect(),
        ints: g
            .binders
            .iter()
            .filter(|b| b.carrier == Carrier::Int)
            .map(|b| b.bv.id)
            .collect(),
        targets: observations(&g.claim, 48),
        derived: vec![],
        fuel: 65_536,
    };
    for h in &g.hyps {
        p.project(&h.term, &mut vec![], &mut vec![], 0)?;
    }
    g.hyps.extend(p.derived.into_iter().map(|term| Hyp {
        term,
        origin: "universal premise instance".into(),
    }));
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use ukehi::term::{app1, eq, imp, int, le, Bv};
    use ukehi::{GoalBinder, Hyp};
    #[test]
    fn a_guard_outside_the_quantifier_remains_part_of_the_instance() {
        let n = Bv::new("n");
        let j = Bv::new("i");
        let gate = le(int(2), n.var());
        let premise = imp(
            gate.clone(),
            Term::Forall(
                j.clone(),
                Carrier::Int,
                Box::new(eq(app1("f", j.var()), j.var())),
            ),
        );
        let claim = eq(app1("f", n.var()), n.var());
        let mut g = Goal {
            binders: vec![GoalBinder {
                bv: n,
                carrier: Carrier::Int,
                source: String::new(),
            }],
            hyps: vec![Hyp {
                term: premise,
                origin: String::new(),
            }],
            claim: claim.clone(),
        };
        extend(&mut g).unwrap();
        assert!(g
            .hyps
            .iter()
            .any(|h| h.term == imp(gate.clone(), claim.clone())));
        assert!(!g.hyps.iter().any(|h| h.term == claim));
    }
}
