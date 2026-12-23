//! [0.2] Integers of any size (A3 §5, `makoto-linear/4-big-integers/1`). The kernel's
//! cells and the certificate's weights are bounded, so a literal beyond `2^62` cannot enter
//! a matrix as a coefficient that later steps multiply. Each such literal `n` becomes a
//! combination `q₁·c₁ + … + qₖ·cₖ + r` of a few fresh binders `c₁ < … < cₘ`, one per literal
//! that has no such combination of the smaller ones, with `|qᵢ| ≤ 2^32` and `|r| < 2^62`.
//!
//! The *canonical assignment* gives `cᵢ` the value of its literal. The rewrite preserves the
//! value of every term under it. Every premise about the constants is a closed linear or
//! quadratic comparison, evaluated exactly under that assignment before it is added
//! ([`Constants::assert`]). Quotients are named by fresh binders whose premises are the
//! defining inequalities of Euclidean or truncated division. So a counterexample of the
//! original goal extends to one of the prepared goal, and refuting the prepared goal
//! establishes the original one.
use super::exact::{Exact, MAX_BITS};
use super::{conjuncts, subterms, Prep, LIMIT, R};
use num_bigint::{BigInt, Sign};
use std::collections::{BTreeMap, BTreeSet, HashSet};
use ukehi::term::{and, app, conj, eq, imp, infix, int, le, lt, Bid, Carrier, Op, Term};
use ukehi::{DefinitionBodies, Goal, Hyp};

/// Literals below this magnitude stay numeric.
const SMALL_BITS: u64 = 62;
/// Bounds of the constants stated as numerals, within the matrix cells.
const NUMERAL_BITS: u64 = 120;
const QUOTIENT_BITS: u64 = 32;
const MAX_CONSTANTS: usize = 12;
const MAX_LITERALS: usize = 64;
const MAX_TERMS: usize = 4;
const MAX_SEARCH: usize = 4096;
const MAX_PRODUCT_SEARCH: usize = 512;
const MAX_PRODUCTS: usize = 8;
const MAX_QUOTIENTS: usize = 8;
/// Products written out for the alternatives of conditional factors.
const MAX_ALTERNATIVES: usize = 48;

fn big(n: &BigInt) -> bool {
    n.bits() > SMALL_BITS
}

fn power(bits: u64) -> BigInt {
    BigInt::from(1) << bits as usize
}

/// A literal beyond [`SMALL_BITS`], or an operation outside linear arithmetic.
fn applicable(goal: &Goal) -> bool {
    let mut seen = Vec::new();
    goal.hyps
        .iter()
        .map(|h| &h.term)
        .chain([&goal.claim])
        .for_each(|t| subterms(t, &mut seen));
    let number = |t: &Term| matches!(t, Term::Int(_));
    seen.iter().any(|t| match t {
        Term::Int(n) => big(n),
        Term::Infix(Op::Mul, a, b) => !number(a) && !number(b),
        Term::Infix(Op::Div | Op::Mod, ..) => true,
        Term::Const(name) => matches!(
            *name,
            "Int.tdiv" | "Int.tmod" | "Makoto.pow2" | "Makoto.band" | "Makoto.bor" | "Makoto.bxor"
        ),
        _ => false,
    })
}

/// Unfold the small specification definitions, introduce the claim's universals and
/// implications, and evaluate closed subterms.
pub(super) fn evaluate(goal: &Goal, definitions: &DefinitionBodies) -> R<Goal> {
    let expanded = definitions.unfold(goal).unwrap_or_else(|_| goal.clone());
    if !applicable(&expanded) {
        return Err("no wide literal or nonlinear integer operation".into());
    }
    let opened = super::super::quantifiers::open(&expanded)?;
    let mut exact = Exact::new(definitions);
    let trivial = || Goal {
        binders: vec![],
        hyps: vec![],
        claim: Term::True,
    };
    let mut hyps = Vec::new();
    for h in opened.hyps {
        match exact.fold(h.term)? {
            Term::True => {}
            Term::False => return Ok(trivial()),
            term => hyps.push(Hyp {
                term,
                origin: h.origin,
            }),
        }
    }
    let claim = exact.fold(opened.claim)?;
    if claim == Term::True {
        return Ok(trivial());
    }
    Ok(Goal {
        binders: opened.binders,
        hyps,
        claim,
    })
}

/// Returns the canonical assignment: each fresh binder with its value.
pub(super) fn normalize(p: &mut Prep) -> R<Vec<(Term, Term)>> {
    distribute(p)?;
    powers(p)?;
    corners(p)?;
    let mut values = quotients(p)?;
    let mut literals = BTreeSet::new();
    {
        let mut seen = Vec::new();
        p.goal
            .hyps
            .iter()
            .map(|h| &h.term)
            .chain([&p.goal.claim])
            .for_each(|t| subterms(t, &mut seen));
        for t in seen {
            if let Term::Int(n) = t {
                if big(n) {
                    if n.bits() > MAX_BITS {
                        return Err("integer literal beyond the exact evaluation limit".into());
                    }
                    literals.insert(BigInt::from(n.magnitude().clone()));
                }
            }
        }
    }
    if literals.is_empty() {
        return Ok(values);
    }
    if literals.len() > MAX_LITERALS {
        return Err(LIMIT.into());
    }
    let mut constants = Constants::default();
    let mut combinations = BTreeMap::new();
    // Ascending magnitudes: a literal can only refer to smaller constants.
    for n in literals {
        let c = match constants.combine(&n) {
            Some(c) => c,
            None => constants.declare(p, &n)?,
        };
        combinations.insert(n, c);
    }
    constants.relate(p)?;
    let table: BTreeMap<_, _> = combinations
        .into_iter()
        .map(|(n, c)| (n, (constants.term(&c), constants.term(&c.negate()))))
        .collect();
    p.rewrite(&mut |_, t| {
        let Term::Int(n) = t else { return Ok(None) };
        Ok(table
            .get(&BigInt::from(n.magnitude().clone()))
            .map(|(positive, negative)| {
                if n.sign() == Sign::Minus {
                    negative.clone()
                } else {
                    positive.clone()
                }
            }))
    })?;
    values.extend(constants.values.into_iter().map(|(n, c)| (c, Term::Int(n))));
    Ok(values)
}

/// Write `n` over the ascending `base` below `end`, rounding each quotient down, then up. A
/// literal such as `1000·a + b` also needs a single `b`, whatever the quotient by it.
fn reduce(
    base: &[BigInt],
    n: &BigInt,
    end: usize,
    terms: &mut Vec<(usize, BigInt)>,
    work: &mut usize,
) -> Option<BigInt> {
    *work = work.checked_sub(1)?;
    if !big(n) {
        return Some(n.clone());
    }
    if terms.len() >= MAX_TERMS {
        return None;
    }
    for i in (0..end).rev() {
        let c = &base[i];
        // A constant above twice the remainder can only increase it.
        if c.bits() > n.bits() + 1 {
            continue;
        }
        let (down, _) = super::exact::euclid(n, c);
        for q in [down.clone(), down + 1, 1.into(), (-1).into()] {
            if q.sign() == Sign::NoSign || q.bits() > QUOTIENT_BITS {
                continue;
            }
            terms.push((i, q.clone()));
            if let Some(rest) = reduce(base, &(n - &q * c), i, terms, work) {
                return Some(rest);
            }
            terms.pop();
        }
    }
    None
}

/// `Σ quotient · constant + rest`, with constants by index.
#[derive(Clone, Default, Debug, PartialEq)]
struct Combination {
    terms: Vec<(usize, BigInt)>,
    rest: BigInt,
}

impl Combination {
    fn negate(mut self) -> Self {
        for (_, q) in &mut self.terms {
            *q = -&*q;
        }
        self.rest = -self.rest;
        self
    }
}

#[derive(Default)]
struct Constants {
    /// Ascending values and their binders.
    values: Vec<(BigInt, Term)>,
}

impl Constants {
    fn combine(&self, n: &BigInt) -> Option<Combination> {
        let base: Vec<_> = self.values.iter().map(|(value, _)| value.clone()).collect();
        let mut terms = Vec::new();
        let rest = reduce(&base, n, base.len(), &mut terms, &mut { MAX_SEARCH })?;
        let c = Combination { terms, rest };
        (self.value(&c) == *n).then_some(c)
    }

    fn declare(&mut self, p: &mut Prep, n: &BigInt) -> R<Combination> {
        if self.values.len() >= MAX_CONSTANTS {
            return Err(LIMIT.into());
        }
        let c = p.fresh("l4_c", Carrier::Int, "integer literal")?;
        self.values.push((n.clone(), c));
        Ok(Combination {
            terms: vec![(self.values.len() - 1, 1.into())],
            rest: 0.into(),
        })
    }

    fn value(&self, c: &Combination) -> BigInt {
        c.terms
            .iter()
            .fold(c.rest.clone(), |sum, (i, q)| sum + q * &self.values[*i].0)
    }

    fn term(&self, c: &Combination) -> Term {
        let mut parts = c.terms.iter().map(|(i, q)| {
            let c = self.values[*i].1.clone();
            if *q == 1.into() {
                c
            } else {
                infix(Op::Mul, Term::Int(q.clone()), c)
            }
        });
        let Some(first) = parts.next() else {
            return Term::Int(c.rest.clone());
        };
        let sum = parts.fold(first, |sum, part| infix(Op::Add, sum, part));
        if c.rest.sign() == Sign::NoSign {
            sum
        } else {
            infix(Op::Add, sum, Term::Int(c.rest.clone()))
        }
    }

    /// The exact value of a term over the constants under the canonical assignment.
    fn evaluate(&self, t: &Term) -> Option<BigInt> {
        Some(match t {
            Term::Int(n) => n.clone(),
            Term::Var(_) => self.values.iter().find(|(_, c)| c == t)?.0.clone(),
            Term::Infix(Op::Add, a, b) => self.evaluate(a)? + self.evaluate(b)?,
            Term::Infix(Op::Mul, a, b) => self.evaluate(a)? * self.evaluate(b)?,
            _ => return None,
        })
    }

    /// Add a premise only after computing both of its sides.
    fn assert(&self, p: &mut Prep, op: Op, a: Term, b: Term) -> R<()> {
        let (x, y) = self
            .evaluate(&a)
            .zip(self.evaluate(&b))
            .ok_or("open premise about a constant")?;
        let holds = match op {
            Op::Le => x <= y,
            Op::Eq => x == y,
            _ => false,
        };
        if !holds {
            return Err("false premise about a constant".into());
        }
        p.fact(infix(op, a, b), "integer literal relation")
    }

    /// `n` as a small combination of the first `k` constants and their pairwise products.
    fn polynomial(&self, n: &BigInt, k: usize) -> Option<Term> {
        let mut base: Vec<(BigInt, Term)> = self.values[..k].to_vec();
        for i in 0..k {
            for j in i..k {
                let ((a, x), (b, y)) = (&self.values[i], &self.values[j]);
                if a.bits() + b.bits() <= n.bits() + 2 {
                    base.push((a * b, infix(Op::Mul, x.clone(), y.clone())));
                }
            }
        }
        base.sort_by(|a, b| a.0.cmp(&b.0));
        let values: Vec<_> = base.iter().map(|(value, _)| value.clone()).collect();
        let mut terms = Vec::new();
        let rest = reduce(&values, n, values.len(), &mut terms, &mut {
            MAX_PRODUCT_SEARCH
        })?;
        let mut sum = Term::Int(rest);
        for (i, q) in terms {
            sum = infix(
                Op::Add,
                infix(Op::Mul, Term::Int(q), base[i].1.clone()),
                sum,
            );
        }
        Some(sum)
    }

    fn relate(&self, p: &mut Prep) -> R<()> {
        let mut products = 0;
        for (k, (n, c)) in self.values.iter().enumerate() {
            self.assert(p, Op::Le, int(1), c.clone())?;
            // The greedy expansion over the smaller constants, largest first.
            let mut lower = Combination::default();
            let mut rest = n.clone();
            let mut capped = false;
            for i in (0..k).rev() {
                let (mut q, _) = super::exact::euclid(&rest, &self.values[i].0);
                if q.bits() > QUOTIENT_BITS {
                    q = power(QUOTIENT_BITS);
                    capped = true;
                }
                if q.sign() != Sign::NoSign {
                    rest -= &q * &self.values[i].0;
                    lower.terms.push((i, q));
                }
            }
            if rest.bits() <= NUMERAL_BITS {
                // Two inequalities, not an equation. Context simplification would
                // substitute the numeral back for the constant.
                lower.rest = rest;
                self.assert(p, Op::Le, self.term(&lower), c.clone())?;
                self.assert(p, Op::Le, c.clone(), self.term(&lower))?;
            } else {
                lower.rest = power(NUMERAL_BITS);
                self.assert(p, Op::Le, self.term(&lower), c.clone())?;
                if k > 0 && !capped {
                    lower.rest = (-1).into();
                    match lower.terms.iter_mut().find(|(i, _)| *i == 0) {
                        Some((_, q)) => *q += 1,
                        None => lower.terms.push((0, 1.into())),
                    }
                    self.assert(p, Op::Le, c.clone(), self.term(&lower))?;
                }
            }
            if k > 0 {
                // The ratio to the previous constant alone.
                let (previous, b) = &self.values[k - 1];
                let (q, _) = super::exact::euclid(n, previous);
                if q.bits() <= QUOTIENT_BITS {
                    let above = infix(Op::Mul, Term::Int(q + 1), b.clone());
                    self.assert(p, Op::Le, c.clone(), above)?;
                }
            }
            if products < MAX_PRODUCTS {
                if let Some(sum) = self.polynomial(n, k) {
                    // Inequalities again, for the same reason.
                    self.assert(p, Op::Le, c.clone(), sum.clone())?;
                    self.assert(p, Op::Le, sum, c.clone())?;
                    products += 1;
                }
            }
        }
        Ok(())
    }
}

/// The conditional of a factor, moved out of its sums and negations: `(c, a, b)` when the
/// factor equals `if c then a else b`.
fn split(t: &Term) -> Option<(Term, Term, Term)> {
    match t {
        Term::Ite(c, a, b) | Term::CIte(Carrier::Int, c, a, b) => {
            Some(((**c).clone(), (**a).clone(), (**b).clone()))
        }
        Term::Neg(t) => {
            let (c, a, b) = split(t)?;
            Some((c, Term::Neg(Box::new(a)), Term::Neg(Box::new(b))))
        }
        Term::Infix(op @ (Op::Add | Op::Sub), x, y) => match split(x) {
            Some((c, a, b)) => Some((
                c,
                infix(*op, a, (**y).clone()),
                infix(*op, b, (**y).clone()),
            )),
            None => {
                let (c, a, b) = split(y)?;
                Some((
                    c,
                    infix(*op, (**x).clone(), a),
                    infix(*op, (**x).clone(), b),
                ))
            }
        },
        _ => None,
    }
}

/// `x · (if c then a else b)` is `if c then x · a else x · b`, for either factor. Each
/// alternative then multiplies the same expressions as the branch conditions compare.
fn distribute(p: &mut Prep) -> R<()> {
    fn product(x: Term, y: Term, budget: &mut usize) -> Option<Term> {
        *budget = budget.checked_sub(1)?;
        let (c, a, b) = match (split(&x), split(&y)) {
            (Some((c, a, b)), _) => (c, product(a, y.clone(), budget)?, product(b, y, budget)?),
            (None, Some((c, a, b))) => (c, product(x.clone(), a, budget)?, product(x, b, budget)?),
            (None, None) => return Some(infix(Op::Mul, x, y)),
        };
        Some(Term::Ite(Box::new(c), Box::new(a), Box::new(b)))
    }
    let mut budget = MAX_ALTERNATIVES;
    p.rewrite(&mut |_, t| {
        let Term::Infix(Op::Mul, x, y) = t else {
            return Ok(None);
        };
        let small = |t: &Term| matches!(t, Term::Int(n) if !big(n));
        if small(x) || small(y) || (split(x).is_none() && split(y).is_none()) {
            return Ok(None);
        }
        let mut left = budget;
        let out = product((**x).clone(), (**y).clone(), &mut left);
        if out.is_some() {
            budget = left;
        }
        Ok(out)
    })
}

/// `Makoto.pow2 k` is at least one, and at least two for a positive `k`.
fn powers(p: &mut Prep) -> R<()> {
    let mut found: Vec<Term> = Vec::new();
    {
        let mut seen = Vec::new();
        p.goal
            .hyps
            .iter()
            .map(|h| &h.term)
            .chain([&p.goal.claim])
            .for_each(|t| subterms(t, &mut seen));
        for t in seen {
            if power_of_two(t).is_some()
                && p.closed(t)
                && !found.contains(t)
                && found.len() < MAX_QUOTIENTS
            {
                found.push(t.clone());
            }
        }
    }
    for t in found {
        let k = power_of_two(&t).expect("collected above").clone();
        p.fact(le(int(1), t.clone()), "power of two")?;
        p.fact(imp(lt(int(0), k), le(int(2), t)), "power of two")?;
    }
    Ok(())
}

fn power_of_two(t: &Term) -> Option<&Term> {
    match super::applied(t, "Makoto.pow2") {
        Some([k]) => Some(k),
        _ => None,
    }
}

/// How the facts about a quotient treat its divisor.
#[derive(Clone, Copy, PartialEq)]
enum Divisor {
    /// A positive literal or a power of two.
    Positive,
    /// Any other closed term.
    Guarded,
}

/// Name the quotient of a closed division. With the fresh `q` for the quotient by a positive
/// divisor `s`,
/// - `n / s` and `n % s` (Euclidean) satisfy `0 ≤ n − s·q < s`,
/// - `Int.tdiv n s` and `Int.tmod n s` satisfy either `0 ≤ n`, `0 ≤ q` and `0 ≤ n − s·q < s`,
///   or `n ≤ 0`, `q ≤ 0` and `−s < n − s·q ≤ 0`.
///
/// Division by `−s` negates the quotient and keeps the remainder. A remainder equals
/// `n − d·q` for every divisor, zero included. A divisor whose sign the goal does not state
/// gives one case for each sign, and the quotient by zero is zero.
fn quotients(p: &mut Prep) -> R<Vec<(Term, Term)>> {
    let mut named: Vec<(bool, Divisor, Term, Term, Term)> = Vec::new();
    p.rewrite(&mut |p, t| {
        let (truncated, remainder, n, d) = match t {
            Term::Infix(op @ (Op::Div | Op::Mod), n, d) => {
                (false, *op == Op::Mod, n.as_ref(), d.as_ref())
            }
            Term::App(f, args) => match (f.as_ref(), args.as_slice()) {
                (Term::Const("Int.tdiv"), [n, d]) => (true, false, n, d),
                (Term::Const("Int.tmod"), [n, d]) => (true, true, n, d),
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        let (kind, size, negative) = match d {
            Term::Int(d) if d.sign() == Sign::NoSign => return Ok(None),
            Term::Int(d) => (
                Divisor::Positive,
                Term::Int(d.magnitude().clone().into()),
                d.sign() == Sign::Minus,
            ),
            d if !p.closed(d) => return Ok(None),
            d if power_of_two(d).is_some() => (Divisor::Positive, d.clone(), false),
            d => (Divisor::Guarded, d.clone(), false),
        };
        if !p.closed(n) {
            return Ok(None);
        }
        let found = named
            .iter()
            .find(|(k, _, m, s, _)| (*k, m, s) == (truncated, n, &size));
        let q = match found {
            Some((.., q)) => q.clone(),
            None => {
                if named.len() >= MAX_QUOTIENTS {
                    return Err(LIMIT.into());
                }
                let q = p.fresh("l4_quot", Carrier::Int, "quotient")?;
                named.push((truncated, kind, n.clone(), size.clone(), q.clone()));
                q
            }
        };
        Ok(Some(if remainder {
            infix(Op::Sub, n.clone(), infix(Op::Mul, size, q))
        } else if negative {
            Term::Neg(Box::new(q))
        } else {
            q
        }))
    })?;
    let mut signs = Signs::collect(p);
    let mut values = Vec::new();
    for (truncated, kind, n, d, q) in named {
        let value = if truncated {
            app(Term::Const("Int.tdiv"), vec![n.clone(), d.clone()])
        } else {
            infix(Op::Div, n.clone(), d.clone())
        };
        values.push((q.clone(), value));
        let r = infix(Op::Sub, n.clone(), infix(Op::Mul, d.clone(), q.clone()));
        let negated = |t: &Term| infix(Op::Sub, int(0), t.clone());
        let positive = kind == Divisor::Positive || signs.positive(&d);
        let up = signs.nonnegative(&n);
        if up && (positive || signs.nonnegative(&d)) {
            signs.nonnegative.insert(q.clone());
        }
        let above = quotient_bounds(truncated, up, &n, &d, &q, &r);
        if positive {
            for fact in above {
                p.fact(fact, "quotient and remainder")?;
            }
            continue;
        }
        // One case for each sign that the goal leaves open.
        let mut cases = and(lt(int(0), d.clone()), conj(above));
        if !signs.nonzero.contains(&d) {
            cases = infix(
                Op::Or,
                cases,
                and(eq(d.clone(), int(0)), eq(q.clone(), int(0))),
            );
        }
        if !signs.nonnegative(&d) {
            let below = quotient_bounds(truncated, up, &n, &negated(&d), &negated(&q), &r);
            cases = infix(Op::Or, cases, and(lt(d, int(0)), conj(below)));
        }
        p.fact(cases, "quotient and remainder")?;
    }
    Ok(values)
}

/// The signs that top-level premises of the goal state for whole terms. A fact that uses one
/// holds wherever every premise does, in particular at a counterexample.
struct Signs {
    nonnegative: HashSet<Term>,
    nonzero: HashSet<Term>,
}

impl Signs {
    fn collect(p: &Prep) -> Self {
        let mut out = Self {
            nonnegative: HashSet::new(),
            nonzero: HashSet::new(),
        };
        for c in conjuncts(&p.goal) {
            let (n, t, strict) = match c {
                Term::Infix(Op::Le, n, t) | Term::Infix(Op::Ge, t, n) => (n, t, false),
                Term::Infix(Op::Lt, n, t) | Term::Infix(Op::Gt, t, n) => (n, t, true),
                Term::Infix(Op::Ne, t, n) => {
                    if **n == int(0) {
                        out.nonzero.insert((**t).clone());
                    }
                    continue;
                }
                Term::Not(e) => {
                    if let Term::Infix(Op::Eq, t, n) = e.as_ref() {
                        if **n == int(0) {
                            out.nonzero.insert((**t).clone());
                        }
                    }
                    continue;
                }
                _ => continue,
            };
            let Term::Int(n) = n.as_ref() else { continue };
            let least = n + i32::from(strict);
            if least.sign() != Sign::Minus {
                out.nonnegative.insert((**t).clone());
            }
            if least.sign() == Sign::Plus {
                out.nonzero.insert((**t).clone());
            }
        }
        out
    }

    fn nonnegative(&self, t: &Term) -> bool {
        matches!(t, Term::Int(n) if n.sign() != Sign::Minus) || self.nonnegative.contains(t)
    }

    fn positive(&self, t: &Term) -> bool {
        self.nonnegative(t) && self.nonzero.contains(t)
    }
}

/// The facts about the quotient `q` and remainder `r` of `n` by a positive `s`, where `up`
/// says that `n` is known to be nonnegative.
fn quotient_bounds(truncated: bool, up: bool, n: &Term, s: &Term, q: &Term, r: &Term) -> Vec<Term> {
    let zero = || int(0);
    let (n, s, q, r) = (|| n.clone(), || s.clone(), || q.clone(), || r.clone());
    // The quotient of a nonnegative `n` lies between 0 and `n`.
    let quotient = and(le(zero(), q()), le(q(), n()));
    let remainder = and(le(zero(), r()), lt(r(), s()));
    if up {
        vec![quotient, remainder]
    } else if truncated {
        let down = conj(vec![
            le(n(), zero()),
            le(q(), zero()),
            lt(infix(Op::Sub, zero(), s()), r()),
            le(r(), zero()),
        ]);
        vec![infix(
            Op::Or,
            conj(vec![le(zero(), n()), quotient, remainder]),
            down,
        )]
    } else {
        vec![imp(le(zero(), n()), quotient), remainder]
    }
}

/// Bounds of a product whose factors have literal bounds: the extremes of the four corner
/// products, or zero for two nonnegative factors.
fn corners(p: &mut Prep) -> R<()> {
    let ranges = Ranges::collect(p);
    let mut facts = Vec::new();
    {
        let mut seen = Vec::new();
        let mut done = BTreeSet::new();
        p.goal
            .hyps
            .iter()
            .map(|h| &h.term)
            .chain([&p.goal.claim])
            .for_each(|t| subterms(t, &mut seen));
        for t in seen {
            let Term::Infix(Op::Mul, a, b) = t else {
                continue;
            };
            let (Term::Var(x), Term::Var(y)) = (a.as_ref(), b.as_ref()) else {
                continue;
            };
            if !done.insert((x.min(y), x.max(y))) || done.len() > MAX_PRODUCTS {
                continue;
            }
            let (Some((xl, xu)), Some((yl, yu))) = (ranges.of(x), ranges.of(y)) else {
                continue;
            };
            let corners = [xl * yl, xl * yu, xu * yl, xu * yu];
            if corners.iter().any(|n| n.bits() > MAX_BITS) {
                continue;
            }
            let (low, high) = (corners.iter().min().unwrap(), corners.iter().max().unwrap());
            facts.push(and(
                le(Term::Int(low.clone()), t.clone()),
                le(t.clone(), Term::Int(high.clone())),
            ));
        }
    }
    for fact in facts {
        p.fact(fact, "product corner bounds")?;
    }
    Ok(())
}

/// Literal bounds of the outer integer binders from top-level comparisons.
struct Ranges {
    low: BTreeMap<Bid, BigInt>,
    high: BTreeMap<Bid, BigInt>,
}

impl Ranges {
    fn collect(p: &Prep) -> Self {
        let mut out = Self {
            low: BTreeMap::new(),
            high: BTreeMap::new(),
        };
        for c in conjuncts(&p.goal) {
            let Term::Infix(op, a, b) = c else { continue };
            // `below ≤ above`, or `<` when strict.
            let (below, above, strict) = match op {
                Op::Le => (a, b, false),
                Op::Lt => (a, b, true),
                Op::Ge => (b, a, false),
                Op::Gt => (b, a, true),
                _ => continue,
            };
            match (below.as_ref(), above.as_ref()) {
                (Term::Int(n), Term::Var(x)) if p.carriers.get(x) == Some(&Carrier::Int) => {
                    let n = n + i32::from(strict);
                    let e = out.low.entry(*x).or_insert_with(|| n.clone());
                    *e = n.max(e.clone());
                }
                (Term::Var(x), Term::Int(n)) if p.carriers.get(x) == Some(&Carrier::Int) => {
                    let n = n - i32::from(strict);
                    let e = out.high.entry(*x).or_insert_with(|| n.clone());
                    *e = n.min(e.clone());
                }
                _ => {}
            }
        }
        out
    }

    fn of(&self, x: &Bid) -> Option<(&BigInt, &BigInt)> {
        Some((self.low.get(x)?, self.high.get(x)?))
    }
}
