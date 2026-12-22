//! Products of the inequalities on one counterexample branch (A3 §5). The propositional
//! abstraction names every observed integer expression, and here also every monomial of
//! degree two or three over those names. A monomial's column stands for the product of the
//! values of its factors. On one branch, two opposite rows are an equation. The equations with
//! a unit coefficient are solved for one name each, and then
//! - each monomial equals its expansion under the solution,
//! - the product of two nonnegative rows is a nonnegative row, and
//! - the square of a linear form is a nonnegative row.
//!
//! Only products whose monomials all have a column are added. Every other product is omitted,
//! which weakens the system. The kernel checks the combination of the extended rows.
use super::polynomial::{Monomial, Poly};
use super::{abstraction, lower, premises, Branches};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use ukehi::term::{infix, int, Bid, Bv, Op, Term};
use ukehi::{DefinitionBodies, Goal};

const MAX_ROWS: usize = 224;
const MAX_PAIRS: usize = 8192;
const MAX_FACTORS: usize = 24;
/// Columns of one extended branch, without the constant.
const MAX_COLUMNS: usize = 64;
/// Factors whose pairwise products all take a column.
const MAX_CLOSURE: usize = 8;
/// Numbers of premises to keep when the whole goal exceeds a limit.
const SELECTIONS: [usize; 3] = [32, 20, 12];

/// Monomials over the binders of an abstracted goal.
#[derive(Default)]
pub(super) struct Products {
    /// Each factor's coordinate in a [`Monomial`].
    atoms: Vec<Bid>,
    names: BTreeMap<Monomial, Bv>,
    /// The factors of each product, as linear forms.
    factors: Vec<(Poly, Poly)>,
    /// The named expressions, for the semantic tests.
    #[cfg(test)]
    pub observed: HashMap<Term, Term>,
}

pub(super) struct Expanded {
    pub term: Term,
    /// Monomials named by this expansion.
    pub fresh: Vec<(Monomial, Bv)>,
}

impl Products {
    fn coordinate(&mut self, id: Bid) -> Monomial {
        if let Some((m, _)) = self.names.iter().find(|(_, bv)| bv.id == id) {
            return m.clone();
        }
        let i = self.atoms.iter().position(|a| *a == id).unwrap_or_else(|| {
            self.atoms.push(id);
            self.atoms.len() - 1
        });
        vec![i]
    }

    /// A linear combination of binders as a polynomial over their factors.
    pub fn linear(&mut self, t: &Term) -> Option<Poly> {
        match t {
            Term::Var(id) => Some(Poly::coordinate(self.coordinate(*id), 1)),
            Term::Int(n) => Some(Poly::coordinate(vec![], i128::try_from(n).ok()?)),
            Term::Neg(a) => self.linear(a)?.negative(),
            Term::Infix(op @ (Op::Add | Op::Sub), a, b) => {
                let a = self.linear(a)?;
                a.sum(&self.linear(b)?, if *op == Op::Add { 1 } else { -1 })
            }
            Term::Infix(Op::Mul, a, b)
                if matches!(a.as_ref(), Term::Int(_)) || matches!(b.as_ref(), Term::Int(_)) =>
            {
                let a = self.linear(a)?;
                a.product(&self.linear(b)?)
            }
            _ => None,
        }
    }

    pub fn multiply(&mut self, a: &Term, b: &Term) -> Option<Expanded> {
        let (a, b) = (self.linear(a)?, self.linear(b)?);
        let product = a.product(&b)?;
        let mut fresh = Vec::new();
        let mut term: Option<Term> = None;
        for (m, c) in &product.0 {
            let part = match m.as_slice() {
                [] => int(*c),
                [i] => infix(Op::Mul, int(*c), Term::Var(self.atoms[*i])),
                _ => {
                    let name = self.names.entry(m.clone()).or_insert_with(|| {
                        let bv = Bv::new("monomial");
                        fresh.push((m.clone(), bv.clone()));
                        bv
                    });
                    infix(Op::Mul, int(*c), name.var())
                }
            };
            term = Some(match term {
                Some(sum) => infix(Op::Add, sum, part),
                None => part,
            });
        }
        if self.factors.len() < MAX_FACTORS && !self.factors.iter().any(|(x, y)| *x == a && *y == b)
        {
            self.factors.push((a, b));
        }
        Some(Expanded {
            term: term.unwrap_or_else(|| int(0)),
            fresh,
        })
    }
}

/// The binders of an abstracted goal in column order. The lowering gives a column to each
/// binder it visits, in declaration order. It may skip an occurrence, never add one.
fn columns(goal: &Goal) -> Vec<Bid> {
    let mut seen = BTreeSet::new();
    goal.hyps
        .iter()
        .map(|h| &h.term)
        .chain([&goal.claim])
        .for_each(|t| super::linear4::variables(t, &mut seen));
    goal.binders
        .iter()
        .map(|b| b.bv.id)
        .filter(|id| seen.contains(id))
        .collect()
}

/// The original rows of each branch, followed by the products. Producer and verifier compute
/// the same matrix, and an unused row has weight zero.
pub(super) fn matrices(
    source: &Goal,
    definitions: &DefinitionBodies,
) -> Result<(Branches, Option<String>), String> {
    Ok((System::new(source, definitions)?.branches, None))
}

struct System {
    branches: Branches,
    /// The monomial of each column, per branch. The constant column has the empty one.
    #[cfg(test)]
    columns: Vec<Vec<Monomial>>,
    #[cfg(test)]
    products: Products,
}

impl System {
    /// Lift the whole goal or, when it exceeds a limit, the goal with the closest premises.
    /// A counterexample satisfies every selection of the premises.
    fn new(source: &Goal, definitions: &DefinitionBodies) -> Result<Self, String> {
        let mut result = Self::lift(source, definitions);
        for keep in SELECTIONS {
            if result.is_ok() || source.hyps.len() <= keep {
                continue;
            }
            let mut goal = source.clone();
            premises::select(&mut goal, keep, keep)?;
            result = Self::lift(&goal, definitions);
        }
        result
    }

    fn lift(source: &Goal, definitions: &DefinitionBodies) -> Result<Self, String> {
        let (goal, mut products) = abstraction::prepare_products(source, definitions)?;
        if products.names.is_empty() {
            return Err("no nonlinear product".into());
        }
        // A row is read by column below. `lower::translate` gives a column to each mentioned
        // binder, in binder order, and to nothing else. An omitted hypothesis could leave a
        // mentioned binder without its column, so the whole lift is refused. A monomial also
        // needs one value per counterexample, so `abstraction` keeps quantifiers opaque.
        let binders = columns(&goal);
        let (branches, omitted) = lower::lower_with_notes(&goal)?;
        if let Some(reason) = omitted {
            return Err(reason);
        }
        let monomials: Vec<Monomial> = std::iter::once(vec![])
            .chain(binders.iter().map(|id| products.coordinate(*id)))
            .collect();
        // The lowering visits only variables that occur, so equal counts are equal sets.
        if branches
            .iter()
            .flatten()
            .any(|row| row.len() != monomials.len())
        {
            return Err("unexpected columns in the lifted goal".into());
        }
        if monomials.iter().collect::<BTreeSet<_>>().len() != monomials.len() {
            return Err("repeated monomial in the lifted goal".into());
        }
        let lifted: Vec<Branch> = branches
            .iter()
            .map(|rows| Branch::new(rows, &monomials, &products.factors))
            .collect();
        #[cfg(test)]
        let columns = lifted.iter().map(|b| b.columns.clone()).collect();
        Ok(Self {
            branches: lifted.into_iter().map(|b| b.rows).collect(),
            #[cfg(test)]
            columns,
            #[cfg(test)]
            products,
        })
    }
}

/// One factor's value on a branch, over the factors that remain.
#[derive(Default)]
struct Solution(BTreeMap<usize, Poly>);

impl Solution {
    /// The value of a polynomial, or `None` past the limits of [`Poly`].
    fn apply(&self, p: &Poly) -> Option<Poly> {
        let mut sum = Poly::default();
        for (m, c) in &p.0 {
            let mut term = Poly::coordinate(vec![], *c);
            for i in m {
                term = match self.0.get(i) {
                    Some(value) => term.product(value)?,
                    None => term.product(&Poly::coordinate(vec![*i], 1))?,
                };
            }
            sum = sum.sum(&term, 1)?;
        }
        Some(sum)
    }

    /// Solve `p = 0` for a factor with a unit coefficient that occurs nowhere else in it.
    /// Factors in `keep` have monomials of their own and are solved for only as a last resort.
    fn solve(&mut self, p: &Poly, keep: &BTreeSet<usize>) -> Option<()> {
        let p = self.apply(p)?;
        let candidates = p.0.iter().filter_map(|(m, c)| match m.as_slice() {
            [i] if c.unsigned_abs() == 1
                && p.0.keys().all(|other| other == m || !other.contains(i)) =>
            {
                Some((*i, *c))
            }
            _ => None,
        });
        let (i, c) = candidates.max_by_key(|(i, _)| (!keep.contains(i), *i))?;
        // p = c·x + rest, so x = −c·rest.
        let mut rest = p.clone();
        rest.add(vec![i], -c)?;
        let value = Poly::default().sum(&rest, -c)?;
        let one = Self(BTreeMap::from([(i, value.clone())]));
        let mut solved = BTreeMap::from([(i, value)]);
        for (j, old) in &self.0 {
            solved.insert(*j, one.apply(old)?);
        }
        self.0 = solved;
        Some(())
    }
}

struct Branch {
    /// The original rows with zeros in the new columns, then the consequences.
    rows: Vec<Vec<i128>>,
    columns: Vec<Monomial>,
    index: HashMap<Monomial, usize>,
    seen: BTreeSet<Vec<i128>>,
}

impl Branch {
    fn new(original: &[Vec<i128>], monomials: &[Monomial], factors: &[(Poly, Poly)]) -> Self {
        let polynomials: Vec<Poly> = original
            .iter()
            .filter_map(|row| {
                let mut p = Poly::default();
                for (c, m) in row.iter().zip(monomials) {
                    p.add(m.clone(), *c)?;
                }
                Some(p)
            })
            .collect();
        let keep: BTreeSet<usize> = monomials
            .iter()
            .filter(|m| m.len() > 1)
            .flatten()
            .copied()
            .collect();
        let mut solution = Solution::default();
        for (i, p) in polynomials.iter().enumerate() {
            if p.negative().is_some_and(|n| polynomials[..i].contains(&n)) {
                // An equation past the limits is left out.
                let _ = solution.solve(p, &keep);
            }
        }

        let mut out = Self {
            rows: original.to_vec(),
            columns: monomials.to_vec(),
            index: monomials
                .iter()
                .enumerate()
                .map(|(i, m)| (m.clone(), i))
                .collect(),
            seen: BTreeSet::new(),
        };
        let mut equations = Vec::new();
        for m in monomials.iter().filter(|m| m.len() > 1) {
            let name = Poly::coordinate(m.clone(), 1);
            let Some(p) = solution.apply(&name).and_then(|value| name.sum(&value, -1)) else {
                continue;
            };
            if !p.0.is_empty() && out.declare(&p) {
                equations.push(p);
            }
        }
        let mut reduced: Vec<Poly> = Vec::new();
        for p in polynomials.iter().filter_map(|p| solution.apply(p)) {
            if p.0.keys().any(|m| !m.is_empty()) && !reduced.contains(&p) {
                reduced.push(p);
            }
        }
        // The products of two rows over the factors in use, such as `(y − x)·x ≥ 0`, can
        // need a monomial that the goal does not mention.
        let mut used: BTreeSet<usize> = out
            .columns
            .iter()
            .filter(|m| m.len() > 1 && !m.iter().any(|i| solution.0.contains_key(i)))
            .flatten()
            .copied()
            .collect();
        // A bound on a factor brings in the names it is stated with.
        let mut bounded = used.clone();
        for p in &reduced {
            let names: BTreeSet<usize> = p.0.keys().flatten().copied().collect();
            if p.0.keys().all(|m| m.len() < 2) && !names.is_disjoint(&used) {
                bounded.extend(names);
            }
        }
        if bounded.len() <= MAX_CLOSURE {
            used = bounded;
        }
        if used.len() <= MAX_CLOSURE {
            for i in &used {
                for j in used.range(i..) {
                    out.declare(&Poly::coordinate(vec![*i, *j], 1));
                }
            }
        }
        for row in &mut out.rows {
            row.resize(out.columns.len(), 0);
        }
        out.seen = out.rows.iter().cloned().collect();
        for p in equations {
            out.add(&p);
            if let Some(n) = p.negative() {
                out.add(&n);
            }
        }
        let squares: Vec<Poly> = out
            .forms(&solution, factors)
            .iter()
            .filter_map(|form| form.product(form))
            .collect();
        squares.iter().for_each(|square| out.add(square));
        let pairs = (0..reduced.len()).flat_map(|j| (0..=j).map(move |i| (i, j)));
        let linear = pairs.map(|(i, j)| (&reduced[i], &reduced[j]));
        let cubic = squares
            .iter()
            .flat_map(|square| reduced.iter().map(move |row| (square, row)));
        for (a, b) in linear.chain(cubic).take(MAX_PAIRS) {
            if let Some(p) = a.product(b) {
                out.add(&p);
            }
        }
        out
    }

    /// Give each monomial of `p` a column, unless that takes too many.
    fn declare(&mut self, p: &Poly) -> bool {
        let new: Vec<_> =
            p.0.keys()
                .filter(|m| !self.index.contains_key(*m))
                .cloned()
                .collect();
        if self.columns.len() + new.len() > MAX_COLUMNS + 1 {
            return false;
        }
        for m in new {
            self.index.insert(m.clone(), self.columns.len());
            self.columns.push(m);
        }
        true
    }

    /// Add `p ≥ 0` if every monomial has a column.
    fn add(&mut self, p: &Poly) {
        let mut row = vec![0; self.columns.len()];
        for (m, c) in &p.0 {
            let Some(i) = self.index.get(m) else { return };
            row[*i] = *c;
        }
        // A constant carries no information.
        if self.rows.len() >= MAX_ROWS || row[1..].iter().all(|c| *c == 0) {
            return;
        }
        lower::reduce_integer_row(&mut row);
        if self.seen.insert(row.clone()) {
            self.rows.push(row);
        }
    }

    /// Linear forms to square: a factor proportional to the other factor of its product, and
    /// `x`, `x + y` and `x − y` for the monomials with a column.
    fn forms(&self, solution: &Solution, factors: &[(Poly, Poly)]) -> Vec<Poly> {
        let mut forms: Vec<Poly> = Vec::new();
        let mut push = |p: Poly| {
            if !p.0.is_empty() && forms.len() < 3 * MAX_FACTORS && !forms.contains(&p) {
                forms.push(p);
            }
        };
        for (a, b) in factors {
            let primitive = |p: &Poly| solution.apply(p).and_then(|p| primitive(&p));
            if let (Some(a), Some(b)) = (primitive(a), primitive(b)) {
                if a == b {
                    push(a);
                }
            }
        }
        for m in &self.columns {
            let x = |i: usize| Poly::coordinate(vec![i], 1);
            match m.as_slice() {
                [i, j] if i == j => push(x(*i)),
                [i, j] => [1, -1]
                    .into_iter()
                    .filter_map(|s| x(*i).sum(&x(*j), s))
                    .for_each(&mut push),
                _ => {}
            }
        }
        forms
    }
}

/// A polynomial divided by its content, with a positive leading coefficient.
fn primitive(p: &Poly) -> Option<Poly> {
    let content = p.0.values().fold(0u128, |mut a, c| {
        let mut b = c.unsigned_abs();
        while b != 0 {
            (a, b) = (b, a % b);
        }
        a
    });
    let content = i128::try_from(content).ok().filter(|c| *c > 0)?;
    let sign = p.0.values().next_back()?.signum();
    Some(Poly(
        p.0.iter()
            .map(|(m, c)| (m.clone(), c / content * sign))
            .collect(),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native_proof::replay_tests::semantics::{eval, holds, Random, Value};
    use num_bigint::BigInt;
    use ukehi::term::{eq, le, lt, Carrier};
    use ukehi::{GoalBinder, Hyp};

    fn goal(binders: &[&Bv], hyps: Vec<Term>, claim: Term) -> Goal {
        let binder = |bv: &&Bv| GoalBinder {
            bv: (*bv).clone(),
            carrier: Carrier::Int,
            source: String::new(),
        };
        let hyps = hyps
            .into_iter()
            .map(|term| Hyp {
                term,
                origin: String::new(),
            })
            .collect();
        Goal {
            binders: binders.iter().map(binder).collect(),
            hyps,
            claim,
        }
    }

    /// `lift` pairs the columns of `lower::translate` with the mentioned binders in order.
    #[test]
    fn lowered_columns_are_the_mentioned_binders_in_order() {
        let [a, unused, b, c] = ["a", "unused", "b", "c"].map(Bv::new);
        // The terms mention c first, then a, then b.
        let facts = vec![le(int(7), c.var()), le(int(5), a.var())];
        let goal = goal(&[&a, &unused, &b, &c], facts, lt(b.var(), int(3)));
        assert_eq!(columns(&goal), [a.id, b.id, c.id]);
        let (branches, omitted) = lower::lower_with_notes(&goal).unwrap();
        assert_eq!((branches.len(), omitted), (1, None));
        for row in [vec![-7, 0, 0, 1], vec![-5, 1, 0, 0], vec![-3, 0, 1, 0]] {
            assert!(branches[0].contains(&row), "{row:?} in {branches:?}");
        }
        assert!(branches[0].iter().all(|row| row.len() == 4));
    }

    /// Products under a quantifier have no monomial, and no bound variable has a column.
    #[test]
    fn quantified_products_stay_opaque() {
        let [x, y, i] = ["x", "y", "i"].map(Bv::new);
        let mul = |a: &Bv, b: &Bv| infix(Op::Mul, a.var(), b.var());
        let quantified = Term::Exists(
            i.clone(),
            Carrier::Int,
            Box::new(eq(mul(&i, &i), mul(&x, &i))),
        );
        let source = goal(
            &[&x, &y],
            vec![infix(Op::Or, quantified, le(int(1), x.var()))],
            le(int(0), mul(&x, &y)),
        );
        let (prepared, products) =
            abstraction::prepare_products(&source, &DefinitionBodies::default()).unwrap();
        assert_eq!(products.names.len(), 1, "only x*y");
        let mut seen = BTreeSet::new();
        for t in prepared
            .hyps
            .iter()
            .map(|h| &h.term)
            .chain([&prepared.claim])
        {
            super::super::linear4::variables(t, &mut seen);
        }
        assert!(!seen.contains(&i.id));
        assert!(seen
            .iter()
            .all(|id| prepared.binders.iter().any(|b| b.bv.id == *id)));
    }

    /// A counterexample of the goal satisfies every row of some branch when each column
    /// takes the product of the values that its factors name.
    #[test]
    fn a_counterexample_satisfies_the_lifted_rows_of_its_branch() {
        let defs = DefinitionBodies::default();
        let mut random = Random::small(5);
        let (mut lifted, mut checked, mut products) = (0, 0, 0);
        for _ in 0..4000 {
            let goal = random.goal();
            let Ok(system) = System::new(&goal, &defs) else {
                continue;
            };
            lifted += 1;
            let names: HashMap<Bid, &Term> = system
                .products
                .observed
                .iter()
                .map(|(term, name)| match name {
                    Term::Var(id) => (*id, term),
                    _ => panic!(),
                })
                .collect();
            products += usize::from(system.branches.iter().any(|rows| rows.len() > 12));
            for _ in 0..12 {
                let env = random.valuation();
                if holds(&goal, &env) {
                    continue;
                }
                let atoms: Option<Vec<BigInt>> = system
                    .products
                    .atoms
                    .iter()
                    .map(|id| match eval(names.get(id)?, &env) {
                        Value::Int(n) => Some(n),
                        Value::Prop(_) => None,
                    })
                    .collect();
                // A name introduced after the abstraction has no recorded meaning here.
                let Some(atoms) = atoms else { continue };
                let satisfied =
                    system
                        .branches
                        .iter()
                        .zip(&system.columns)
                        .any(|(rows, columns)| {
                            let columns: Vec<BigInt> = columns
                                .iter()
                                .map(|m| m.iter().map(|i| &atoms[*i]).product())
                                .collect();
                            rows.iter().all(|row| {
                                let sum: BigInt =
                                    row.iter().zip(&columns).map(|(c, x)| x * *c).sum();
                                sum >= BigInt::from(0)
                            })
                        });
                assert!(satisfied, "{goal:?}\n{env:?}");
                checked += 1;
            }
        }
        assert!(
            lifted > 300 && checked > 300 && products > 50,
            "{lifted} {checked} {products}"
        );
    }
}
