//! Disjunction elimination on a positive hypothesis. Every disjunct must
//! bind enough outer variables to compute the original proposition. No
//! executable code, caller path or evidence fields are available here.
use super::*;
use crate::term::{Op, Term};
use crate::DefinitionBodies;
impl DefinitionBodies {
    pub fn contract_cases(&self, goal: &Goal) -> bool {
        self.projected_contract(goal, crate::contract_cases::ORIGIN)
    }

    pub fn contract_models(&self, goal: &Goal) -> bool {
        self.projected_contract(goal, crate::contract_cases::MODEL_ORIGIN)
    }

    fn projected_contract(&self, goal: &Goal, origin: &str) -> bool {
        let Some(last) = goal.hyps.last() else {
            return false;
        };
        if last.origin != origin {
            return false;
        }
        let types: BTreeMap<_, _> = goal.binders.iter().map(|b| (b.bv.id, &b.carrier)).collect();
        let mut ev = Eval {
            defs: &self.ground,
            types: self.datatypes(),
            fuel: 10_000_000,
            cache: HashMap::new(),
            cache_room: 500_000,
            deferred: false,
            request: None,
            missing: None,
        };
        let mut rows = vec![&last.term];
        while let Some(row) = rows.pop() {
            match row {
                Term::False => continue,
                Term::Infix(Op::Or, a, b) => {
                    rows.push(a);
                    rows.push(b);
                    continue;
                }
                _ => {}
            }
            let mut env = Env::new();
            let mut conjuncts = vec![row];
            while let Some(fact) = conjuncts.pop() {
                match fact {
                    Term::Infix(Op::And, a, b) => {
                        conjuncts.push(b);
                        conjuncts.push(a);
                    }
                    Term::Infix(Op::Eq, x, rhs) => {
                        let Term::Var(id) = x.as_ref() else {
                            return false;
                        };
                        let Some(ty) = types.get(id) else {
                            return false;
                        };
                        let Some(v) = ev.run(rhs, &mut Env::new()) else {
                            return false;
                        };
                        if v.carrier().as_ref() != Some(*ty) || env.insert(*id, v).is_some() {
                            return false;
                        }
                    }
                    Term::True => {}
                    _ => return false,
                }
            }
            if ev.run(&goal.claim, &mut env) != Some(V::Prop(true)) {
                return false;
            }
        }
        true
    }
}
