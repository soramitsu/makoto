//! Lift bounded integer polynomials to linear rows. A variable for x*y can
//! always take the value x*y. Two nonnegative premise polynomials have a
//! nonnegative product; add that row only if all its monomials are observed.
use super::Branches;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use ukehi::term::{Bid, Carrier, Op, Term};
use ukehi::{DefinitionBodies, Goal};

pub(super) type Monomial = Vec<usize>;
#[derive(Clone, Default, Eq, PartialEq)]
pub(super) struct Poly(pub(super) BTreeMap<Monomial, i128>);

impl Poly {
    pub(super) fn coordinate(m: Monomial, c: i128) -> Self {
        let mut p = Self::default();
        if c != 0 {
            p.0.insert(m, c);
        }
        p
    }
    pub(super) fn add(&mut self, m: Monomial, coef: i128) -> Option<()> {
        let value = self.0.get(&m).copied().unwrap_or(0).checked_add(coef)?;
        if value == 0 {
            self.0.remove(&m);
        } else {
            self.0.insert(m, value);
        }
        (self.0.len() <= 32).then_some(())
    }
    pub(super) fn sum(mut self, b: &Self, sgn: i128) -> Option<Self> {
        for (m, n) in &b.0 {
            self.add(m.clone(), n.checked_mul(sgn)?)?;
        }
        Some(self)
    }
    pub(super) fn product(&self, b: &Self) -> Option<Self> {
        let mut p = Self::default();
        for (i, a) in &self.0 {
            for (j, b) in &b.0 {
                if i.len() + j.len() > 3 {
                    return None;
                }
                let mut m = i.clone();
                m.extend(j);
                m.sort_unstable();
                p.add(m, a.checked_mul(*b)?)?;
            }
        }
        Some(p)
    }
    pub(super) fn negative(&self) -> Option<Self> {
        Self::default().sum(self, -1)
    }
}
struct Context<'a> {
    vars: BTreeMap<Bid, &'a Carrier>,
    defs: &'a DefinitionBodies,
    atoms: HashMap<Term, usize>,
    fuel: usize,
}
impl Context<'_> {
    fn term(&mut self, t: &Term, d: usize) -> Option<Poly> {
        if d > 64 {
            return None;
        }
        self.fuel = self.fuel.checked_sub(1)?;
        match t {
            Term::Int(n) => Some(Poly::coordinate(vec![], i128::try_from(n).ok()?)),
            Term::Neg(x) => self.term(x, d + 1)?.negative(),
            Term::Infix(op @ (Op::Add | Op::Sub | Op::Mul), a, b) => {
                let a = self.term(a, d + 1)?;
                let b = self.term(b, d + 1)?;
                match op {
                    Op::Add => a.sum(&b, 1),
                    Op::Sub => a.sum(&b, -1),
                    _ => a.product(&b),
                }
            }
            _ => {
                let is_int = match t {
                    Term::Var(id) => self.vars.get(id).is_some_and(|c| **c == Carrier::Int),
                    Term::Infix(Op::Div | Op::Mod, ..) | Term::CIte(Carrier::Int, ..) => true,
                    Term::App(f, xs) => match f.as_ref() {
                        Term::SpecFn { module, name } => self
                            .defs
                            .datatypes()
                            .signature(module, name)
                            .is_some_and(|(p, r)| p.len() == xs.len() && *r == Carrier::Int),
                        Term::Const(
                            "Makoto.Seq.len" | "Makoto.pow2" | "Makoto.band" | "Makoto.bor"
                            | "Makoto.bxor" | "Int.tdiv" | "Int.tmod",
                        ) => true,
                        Term::Const("Makoto.Seq.get") => {
                            matches!(xs.as_slice(),[Term::Var(id),_] if self.vars.get(id).is_some_and(|c|matches!(*c,Carrier::List(e) if e.as_ref()==&Carrier::Int)))
                        }
                        _ => false,
                    },
                    _ => false,
                };
                if !is_int {
                    return None;
                }
                let next = self.atoms.len();
                if next > 128 {
                    return None;
                }
                let id = *self.atoms.entry(t.clone()).or_insert(next);
                Some(Poly::coordinate(vec![id], 1))
            }
        }
    }
    // One conjunction per possible truth value of this comparison. Strict
    // integer inequalities become nonnegative inequalities by subtracting one.
    fn comparison(&mut self, t: &Term, positive: bool) -> Option<Vec<Vec<Poly>>> {
        if let Term::Not(x) = t {
            return self.comparison(x, !positive);
        }
        let Term::Infix(op, a, b) = t else {
            return None;
        };
        let op = if positive {
            *op
        } else {
            match op {
                Op::Le => Op::Gt,
                Op::Lt => Op::Ge,
                Op::Ge => Op::Lt,
                Op::Gt => Op::Le,
                Op::Eq => Op::Ne,
                Op::Ne => Op::Eq,
                _ => return None,
            }
        };
        let mut row = self.term(b, 0)?.sum(&self.term(a, 0)?, -1)?;
        if matches!(op, Op::Ge | Op::Gt) {
            row = row.negative()?;
        }
        let strict = |p: Poly| p.sum(&Poly::coordinate(vec![], 1), -1);
        Some(match op {
            Op::Le | Op::Ge => vec![vec![row]],
            Op::Lt | Op::Gt => vec![vec![strict(row)?]],
            Op::Eq => vec![vec![row.negative()?, row]],
            Op::Ne => vec![vec![strict(row.negative()?)?], vec![strict(row)?]],
            _ => return None,
        })
    }
}

fn matrix(mut rows: Vec<Poly>) -> Option<Vec<Vec<i128>>> {
    let mut columns = BTreeSet::new();
    for p in &rows {
        columns.extend(p.0.keys().filter(|k| !k.is_empty()).cloned());
    }
    if columns.len() > 64 || rows.len() > 96 {
        return None;
    }
    let columns: Vec<_> = std::iter::once(vec![]).chain(columns).collect();
    let allowed: BTreeSet<_> = columns.iter().collect();
    // Restrict the lift to products needed by the input; omitting other
    // consequences weakens the system and cannot remove a counterexample.
    let count = rows.len();
    for i in 0..count {
        for j in i..count {
            if rows.len() >= 128 {
                break;
            }
            if let Some(p) = rows[i].product(&rows[j]) {
                if p.0.keys().any(|k| k.len() >= 2)
                    && p.0.keys().all(|m| allowed.contains(m))
                    && !rows.contains(&p)
                {
                    rows.push(p);
                }
            }
        }
    }
    for m in &columns {
        if m.len() == 2 && m[0] == m[1] && rows.len() < 128 {
            rows.push(Poly::coordinate(m.clone(), 1));
        }
    }
    Some(
        rows.iter()
            .map(|r| {
                columns
                    .iter()
                    .map(|m| r.0.get(m).copied().unwrap_or(0))
                    .collect()
            })
            .collect(),
    )
}

pub(super) fn lower(g: &Goal, defs: &DefinitionBodies) -> Result<Branches, String> {
    let mut ctx = Context {
        vars: g.binders.iter().map(|b| (b.bv.id, &b.carrier)).collect(),
        defs,
        atoms: HashMap::new(),
        fuel: 30_000,
    };
    let mut cases = ctx
        .comparison(&g.claim, false)
        .ok_or("unsupported polynomial conclusion")?;
    let mut todo: Vec<_> = g.hyps.iter().rev().map(|h| &h.term).collect();
    while let Some(t) = todo.pop() {
        if let Term::Infix(Op::And, a, b) = t {
            todo.extend([b.as_ref(), a.as_ref()]);
            continue;
        }
        if let Some(alts) = ctx.comparison(t, true) {
            if cases.len() * alts.len() > 8 || cases.iter().any(|c| c.len() > 84) {
                continue;
            }
            let mut expanded = Vec::new();
            for case in &cases {
                for alt in &alts {
                    let mut next = case.clone();
                    next.extend_from_slice(alt);
                    expanded.push(next);
                }
            }
            cases = expanded;
        }
    }
    cases
        .into_iter()
        .map(|c| matrix(c).ok_or_else(|| "native proof limit: polynomial matrix".to_owned()))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use ukehi::term::{and, infix, int, le, lt, Bv};
    use ukehi::{GoalBinder, Hyp};
    fn proves(g: &Goal) -> bool {
        lower(g, &DefinitionBodies::default()).is_ok_and(|cases| {
            cases.iter().all(|rows| {
                super::super::search::refute(rows)
                    .is_some_and(|w| super::super::kernel::check(rows, &w).unwrap())
            })
        })
    }
    #[test]
    fn multiply_an_order_only_with_a_known_nonnegative_factor() {
        let i = Bv::new("i");
        let n = Bv::new("n");
        let stride = Bv::new("stride");
        let mul = |a, b| infix(Op::Mul, a, b);
        let add = |a, b| infix(Op::Add, a, b);
        let mut g = Goal {
            binders: [&i, &n, &stride]
                .into_iter()
                .map(|b| GoalBinder {
                    bv: b.clone(),
                    carrier: Carrier::Int,
                    source: String::new(),
                })
                .collect(),
            hyps: vec![Hyp {
                term: and(lt(i.var(), n.var()), le(int(0), stride.var())),
                origin: String::new(),
            }],
            claim: le(
                add(mul(i.var(), stride.var()), stride.var()),
                mul(n.var(), stride.var()),
            ),
        };
        assert!(proves(&g));
        g.hyps[0].term = lt(i.var(), n.var());
        assert!(!proves(&g));
        g.hyps[0].term = and(lt(i.var(), n.var()), le(int(0), stride.var()));
        g.claim = lt(
            add(mul(i.var(), stride.var()), stride.var()),
            mul(n.var(), stride.var()),
        );
        assert!(!proves(&g));
    }
}
