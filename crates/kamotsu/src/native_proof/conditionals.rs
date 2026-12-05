//! An integer conditional has the value of exactly the branch picked by its
//! proposition. Lift only ordinary, nondependent conditionals in outer scope.
use std::collections::{BTreeSet, HashMap};
use ukehi::term::{and, disj, eq, not, Bid, Bv, Carrier, Op, Term};
use ukehi::{Goal, GoalBinder, Hyp};

const LIMIT: &str = "native proof limit: integer conditional";
const MAX_VISITS: usize = 8192;
const MAX_RESULTS: usize = 32;

struct Conditionals {
    integers: BTreeSet<Bid>,
    results: HashMap<Term, Bv>,
    binders: Vec<GoalBinder>,
    facts: Vec<Hyp>,
    visits: usize,
}

impl Conditionals {
    fn rewrite(&mut self, t: &mut Term, depth: usize) -> Result<bool, String> {
        self.visits += 1;
        if self.visits > MAX_VISITS || depth > 128 {
            return Err(LIMIT.into());
        }
        let child = depth + 1;
        match t {
            Term::Var(id) => Ok(self.integers.contains(id)),
            Term::Int(_) => Ok(true),
            Term::Neg(a) => self.rewrite(a, child),
            Term::Not(a) | Term::BNot(a) => {
                self.rewrite(a, child)?;
                Ok(false)
            }
            Term::Infix(op, a, b) => {
                let a = self.rewrite(a, child)?;
                let b = self.rewrite(b, child)?;
                Ok(a && b && matches!(op, Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Mod))
            }
            Term::App(f, args) => {
                for a in args {
                    self.rewrite(a, child)?;
                }
                Ok(matches!(
                    f.as_ref(),
                    Term::Const("Makoto.Seq.len" | "Int.tdiv" | "Int.tmod")
                ))
            }
            Term::Ite(c, a, b) | Term::CIte(Carrier::Int, c, a, b) => {
                self.rewrite(c, child)?;
                let left = self.rewrite(a, child)?;
                let right = self.rewrite(b, child)?;
                if !left || !right {
                    return Ok(false);
                }
                let condition = (**c).clone();
                let yes = (**a).clone();
                let no = (**b).clone();
                if let Some(value) = self.results.get(t) {
                    *t = value.var();
                    return Ok(true);
                }
                if self.results.len() == MAX_RESULTS {
                    return Err(LIMIT.into());
                }
                let value = Bv::new("choice");
                self.integers.insert(value.id);
                self.binders.push(GoalBinder {
                    bv: value.clone(),
                    carrier: Carrier::Int,
                    source: "integer conditional".into(),
                });
                self.facts.push(Hyp {
                    term: disj(vec![
                        and(condition.clone(), eq(value.var(), yes)),
                        and(not(condition), eq(value.var(), no)),
                    ]),
                    origin: "integer conditional".into(),
                });
                self.results.insert(t.clone(), value.clone());
                *t = value.var();
                Ok(true)
            }
            _ => Ok(false),
        }
    }
}

pub(super) fn normalize(goal: &mut Goal) -> Result<(), String> {
    let mut pass = Conditionals {
        integers: goal
            .binders
            .iter()
            .filter(|b| b.carrier == Carrier::Int)
            .map(|b| b.bv.id)
            .collect(),
        results: HashMap::new(),
        facts: Vec::new(),
        binders: Vec::new(),
        visits: 0,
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
    use crate::native_proof::{lower, search};
    use ukehi::term::{int, lt};

    #[test]
    fn absolute_value_keeps_the_negative_branch_and_reuses_choices() {
        let x = Bv::new("x");
        let abs = Term::Ite(
            Box::new(lt(x.var(), int(0))),
            Box::new(Term::Neg(Box::new(x.var()))),
            Box::new(x.var()),
        );
        for (claim, valid) in [
            (eq(abs.clone(), x.var()), false),
            (eq(abs.clone(), abs), true),
        ] {
            let mut g = Goal {
                binders: vec![GoalBinder {
                    bv: x.clone(),
                    carrier: Carrier::Int,
                    source: "x".into(),
                }],
                hyps: vec![],
                claim,
            };
            normalize(&mut g).unwrap();
            assert_eq!(g.binders.len(), 2);
            let branches = lower::lower(&g).unwrap();
            assert_eq!(
                branches.iter().all(|rows| search::refute(rows).is_some()),
                valid
            );
        }
    }
}
