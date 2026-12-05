//! Open integer terms may be replaced uniformly by an arbitrary integer.
//! Keep equality of copied byte-extraction expressions across a point write.
use std::collections::{BTreeMap, HashMap};
use ukehi::term::{Bid, Bv, Carrier, Op, Term};
use ukehi::{Goal, GoalBinder};

fn small_int(t: &Term, active: &BTreeMap<Bid, Carrier>, budget: &mut usize) -> bool {
    let Some(n) = budget.checked_sub(1) else {
        return false;
    };
    *budget = n;
    let mut child = |x: &Term| small_int(x, active, budget);
    match t {
        Term::Var(id) => active.get(id) == Some(&Carrier::Int),
        Term::Int(_) => true,
        Term::Neg(v) => child(v),
        Term::Infix(Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Mod, a, b) => child(a) && child(b),
        Term::App(f, xs) => match (f.as_ref(), xs.as_slice()) {
            (Term::Const("Makoto.pow2"), [x]) => child(x),
            (
                Term::Const("Makoto.band" | "Makoto.bor" | "Makoto.bxor"),
                [Term::Nat(_), Term::BTrue | Term::BFalse, x, y],
            ) => child(x) && child(y),
            (Term::Const("Makoto.Seq.len"), [Term::Var(i)]) => {
                matches!(active.get(i), Some(Carrier::List(_)))
            }
            (Term::Const("Makoto.Seq.get"), [Term::Var(i), n]) => {
                matches!(active.get(i),Some(Carrier::List(c)) if **c==Carrier::Int) && child(n)
            }
            _ => false,
        },
        _ => false,
    }
}
struct Atoms {
    outer: BTreeMap<Bid, Carrier>,
    values: HashMap<Term, Bv>,
    binders: Vec<GoalBinder>,
    nodes: usize,
}
impl Atoms {
    fn visit(&mut self, t: &mut Term, depth: usize) -> Result<(), String> {
        self.nodes += 1;
        if self.nodes > 16384 || depth > 128 {
            return Err("native proof limit: frame integer terms".into());
        }
        let opaque = matches!(t, Term::Infix(Op::Div | Op::Mod, _, _))
            || matches!(t,Term::App(f,_) if matches!(f.as_ref(),Term::Const("Makoto.pow2"|"Makoto.bxor"|"Makoto.bor"|"Makoto.band")));
        if opaque && small_int(t, &self.outer, &mut 64) {
            if let Some(v) = self.values.get(t) {
                *t = v.var();
                return Ok(());
            }
            if self.values.len() >= 32 {
                return Ok(());
            }
            let v = Bv::new("integer_value");
            self.binders.push(GoalBinder {
                bv: v.clone(),
                carrier: Carrier::Int,
                source: "copied integer expression".into(),
            });
            self.values.insert(std::mem::replace(t, v.var()), v);
            return Ok(());
        }
        let mut child = |x: &mut Term| self.visit(x, depth + 1);
        match t {
            Term::Infix(_, a, b) | Term::StructUpdate(a, _, b) => {
                child(a)?;
                child(b)?
            }
            Term::Not(x) | Term::BNot(x) | Term::Neg(x) | Term::Proj(x, _) => child(x)?,
            Term::App(_, xs) | Term::ListLit(_, xs) => {
                for x in xs {
                    child(x)?;
                }
            }
            Term::Ite(c, a, b) | Term::CIte(_, c, a, b) => {
                child(c)?;
                child(a)?;
                child(b)?;
            }
            _ => {} // Never share a result carrying a locally bound variable.
        }
        Ok(())
    }
}
pub(super) fn normalize(g: &mut Goal) -> Result<(), String> {
    let mut atoms = Atoms {
        outer: g
            .binders
            .iter()
            .map(|b| (b.bv.id, b.carrier.clone()))
            .collect(),
        values: HashMap::new(),
        binders: vec![],
        nodes: 0,
    };
    atoms.visit(&mut g.claim, 0)?;
    for h in &mut g.hyps {
        atoms.visit(&mut h.term, 0)?;
    }
    g.binders.extend(atoms.binders);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use ukehi::term::{app1, eq, infix, int};
    #[test]
    fn different_shift_amounts_stay_distinct_and_bound_terms_stay_local() {
        let x = Bv::new("n");
        let local = Bv::new("n");
        let part = |v, k| infix(Op::Div, v, app1("Makoto.pow2", k));
        let first = part(x.var(), int(3));
        let other = part(x.var(), int(4));
        let scoped = Term::Forall(
            local.clone(),
            Carrier::Int,
            Box::new(eq(part(local.var(), int(3)), int(0))),
        );
        let mut g = Goal {
            binders: vec![GoalBinder {
                bv: x,
                carrier: Carrier::Int,
                source: "input".into(),
            }],
            hyps: vec![
                ukehi::Hyp {
                    term: eq(first.clone(), int(0)),
                    origin: String::new(),
                },
                ukehi::Hyp {
                    term: scoped.clone(),
                    origin: String::new(),
                },
            ],
            claim: eq(first, other),
        };
        normalize(&mut g).unwrap();
        let Term::Infix(Op::Eq, a, b) = &g.claim else {
            panic!()
        };
        assert_ne!(a, b);
        assert_eq!(g.hyps[0].term, eq((**a).clone(), int(0)));
        assert_eq!(g.hyps[1].term, scoped);
    }
}
