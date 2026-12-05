//! Propagate Boolean SSA assignments and their control-flow guards. Each
//! emitted clause is a logical consequence of one positive premise. Trying a
//! Boolean value and obtaining a clause contradiction entails the opposite.
use std::collections::BTreeMap;
use ukehi::term::{Bid, Carrier, Op, Term};
use ukehi::Goal;

#[derive(Clone, Copy, PartialEq, Eq)]
enum L {
    Const(bool),
    Var(usize, bool),
}
impl L {
    fn neg(self) -> Self {
        match self {
            Self::Const(b) => Self::Const(!b),
            Self::Var(i, b) => Self::Var(i, !b),
        }
    }
    fn eval(self, values: &[Option<bool>]) -> Option<bool> {
        match self {
            Self::Const(b) => Some(b),
            Self::Var(i, b) => values[i].map(|v| v == b),
        }
    }
}
struct Facts {
    ids: BTreeMap<Bid, usize>,
    clauses: Vec<Vec<L>>,
}
impl Facts {
    fn lit(&self, t: &Term, depth: usize) -> Option<L> {
        if depth > 12 {
            return None;
        }
        match t {
            Term::True | Term::BTrue => Some(L::Const(true)),
            Term::False | Term::BFalse => Some(L::Const(false)),
            Term::Var(i) => Some(L::Var(*self.ids.get(i)?, true)),
            Term::Not(x) | Term::BNot(x) => Some(self.lit(x, depth + 1)?.neg()),
            Term::Infix(op @ (Op::Eq | Op::Iff | Op::Ne), a, b) => {
                for (x, y) in [(a, b), (b, a)] {
                    if let Some(L::Const(c)) = self.lit(y, depth + 1) {
                        return self.lit(x, depth + 1).map(|l| {
                            if c == (*op != Op::Ne) {
                                l
                            } else {
                                l.neg()
                            }
                        });
                    }
                }
                None
            }
            _ => None,
        }
    }
    fn push(&mut self, guards: &[L], tail: &[L]) {
        if self.clauses.len() >= 1024 {
            return;
        }
        let mut out = Vec::new();
        for l in guards.iter().map(|l| l.neg()).chain(tail.iter().copied()) {
            if l == L::Const(true) || out.contains(&l.neg()) {
                return;
            }
            if l != L::Const(false) && !out.contains(&l) {
                out.push(l)
            }
        }
        self.clauses.push(out);
    }
    fn collect(&mut self, t: &Term, guards: &mut Vec<L>, d: usize) {
        if d > 24 || self.clauses.len() >= 1024 {
            return;
        }
        if let Some(l) = self.lit(t, 0) {
            self.push(guards, &[l]);
            return;
        }
        match t {
            Term::Infix(Op::And, a, b) => {
                self.collect(a, guards, d + 1);
                self.collect(b, guards, d + 1);
            }
            Term::Infix(Op::Imp, a, b) => {
                if let Some(l) = self.lit(a, 0) {
                    guards.push(l);
                    self.collect(b, guards, d + 1);
                    guards.pop();
                }
            }
            Term::Infix(op @ (Op::Eq | Op::Iff | Op::Ne), a, b) => {
                if let (Some(a), Some(mut b)) = (self.lit(a, 0), self.lit(b, 0)) {
                    if *op == Op::Ne {
                        b = b.neg();
                    }
                    self.push(guards, &[a.neg(), b]);
                    self.push(guards, &[a, b.neg()]);
                }
            }
            _ => {}
        }
    }
    fn settle(&self, state: &mut [Option<bool>], budget: &mut usize) -> bool {
        loop {
            let mut change = false;
            for clause in &self.clauses {
                if *budget == 0 {
                    return true;
                }
                *budget -= 1;
                let mut unassigned = None;
                let mut done = false;
                for &l in clause {
                    match l.eval(state) {
                        Some(true) => {
                            done = true;
                            break;
                        }
                        Some(false) => {}
                        None if unassigned.is_some() => {
                            done = true;
                            break;
                        }
                        None => unassigned = Some(l),
                    }
                }
                if done {
                    continue;
                }
                match unassigned {
                    Some(L::Var(i, b)) => {
                        state[i] = Some(b);
                        change = true;
                    }
                    _ => return false,
                }
            }
            if !change {
                return true;
            }
        }
    }
}

pub(super) fn simplify(g: &mut Goal) {
    let ids: BTreeMap<_, _> = g
        .binders
        .iter()
        .filter(|b| matches!(b.carrier, Carrier::Bool | Carrier::Prop))
        .take(192)
        .enumerate()
        .map(|(i, b)| (b.bv.id, i))
        .collect();
    let mut fs = Facts {
        ids,
        clauses: Vec::new(),
    };
    for h in &g.hyps {
        fs.collect(&h.term, &mut Vec::new(), 0)
    }
    let mut state = vec![None; fs.ids.len()];
    let mut budget = 262144;
    if !fs.settle(&mut state, &mut budget) {
        g.hyps.push(ukehi::Hyp {
            term: Term::False,
            origin: "contradictory Boolean context".into(),
        });
        return;
    }
    for i in (0..state.len()).rev() {
        if budget == 0 {
            break;
        }
        if state[i].is_some() {
            continue;
        }
        for b in [true, false] {
            let mut tested = state.clone();
            tested[i] = Some(b);
            if !fs.settle(&mut tested, &mut budget) {
                state[i] = Some(!b);
                if !fs.settle(&mut state, &mut budget) {
                    g.hyps.push(ukehi::Hyp {
                        term: Term::False,
                        origin: "contradictory Boolean context".into(),
                    });
                    return;
                }
                break;
            }
        }
    }
    for h in &mut g.hyps {
        while let Term::Infix(Op::Imp, a, b) = &mut h.term {
            match fs.lit(a, 0).and_then(|l| l.eval(&state)) {
                Some(true) => h.term = std::mem::replace(b.as_mut(), Term::True),
                Some(false) => {
                    h.term = Term::True;
                    break;
                }
                None => break,
            }
        }
        if let Term::Infix(Op::Iff, a, b) = &mut h.term {
            if let Some(v) = fs.lit(a, 0).and_then(|l| l.eval(&state)) {
                let p = std::mem::replace(b.as_mut(), Term::True);
                h.term = if v { p } else { ukehi::term::not(p) };
            } else if let Some(v) = fs.lit(b, 0).and_then(|l| l.eval(&state)) {
                let p = std::mem::replace(a.as_mut(), Term::True);
                h.term = if v { p } else { ukehi::term::not(p) };
            }
        }
        // Preserve the assigned value while exposing comparison guards in
        // the original term order for the ordinary SSA substitution pass.
        if let Term::Infix(Op::Eq, a, b) = &mut h.term {
            if matches!(b.as_ref(),Term::App(f,_) if matches!(f.as_ref(),Term::Const("decide"|"Makoto.toBool")))
            {
                if let Some(value) = fs.lit(a, 0).and_then(|l| l.eval(&state)) {
                    **a = if value { Term::BTrue } else { Term::BFalse }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ukehi::term::{eq, imp, int, Bv};
    use ukehi::{GoalBinder, Hyp};
    #[test]
    fn an_impossible_branch_forces_its_complement_without_promoting_unrelated_arms() {
        let switch = Bv::new("flag");
        let other = Bv::new("flag");
        let result = Bv::new("r");
        let vars = [&switch, &other, &result]
            .map(|v| GoalBinder {
                bv: v.clone(),
                carrier: Carrier::Bool,
                source: String::new(),
            })
            .to_vec();
        let flag = |v: &Bv, b| eq(v.var(), if b { Term::BTrue } else { Term::BFalse });
        let useful = eq(int(1), int(1));
        let bad = eq(int(1), int(2));
        let nested = |guard: &Bv, p| imp(flag(guard, false), p);
        let facts = vec![
            imp(flag(&switch, true), flag(&result, true)),
            flag(&result, false),
            nested(&switch, useful.clone()),
            nested(&other, bad.clone()),
        ];
        let mut g = Goal {
            binders: vars,
            hyps: facts
                .into_iter()
                .map(|term| Hyp {
                    term,
                    origin: String::new(),
                })
                .collect(),
            claim: bad.clone(),
        };
        simplify(&mut g);
        assert!(g.hyps.iter().any(|h| h.term == useful));
        assert!(!g
            .hyps
            .iter()
            .any(|h| h.term == bad || h.term == Term::False));
    }
}
