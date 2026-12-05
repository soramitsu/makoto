//! Unsigned low-bit masks and the union of two adjacent bit fields. The
//! arithmetic sum represents OR only if both fields fit their own widths.
use std::collections::{BTreeSet, HashMap, HashSet};
use ukehi::term::{and, conj, eq, imp, infix, int, le, lt, Bid, Bv, Carrier, Op, Term};
use ukehi::{Goal, GoalBinder, Hyp};

const MAX_VISITS: usize = 16_384;
const MAX_WORDS: usize = 64;

fn literal(t: &Term) -> Option<i128> {
    if let Term::Int(n) = t {
        i128::try_from(n).ok()
    } else {
        None
    }
}

fn pow2_in(value: i128, width: u32) -> bool {
    value > 0 && value <= 1i128 << width && (value as u128).is_power_of_two()
}

struct Packing {
    integers: BTreeSet<Bid>,
    // Earlier or later unconditional range premises apply to the whole goal.
    bounds: HashSet<Term>,
    packed: HashMap<(u32, i128, Term, Term), Term>,
    binders: Vec<GoalBinder>,
    facts: Vec<Hyp>,
    visits: usize,
}

impl Packing {
    fn visit(&mut self, depth: usize) -> Result<(), String> {
        self.visits += 1;
        if self.visits > MAX_VISITS || depth > 128 {
            Err("native proof limit: packed word traversal".into())
        } else {
            Ok(())
        }
    }

    fn learn(&mut self, t: &Term, depth: usize) -> Result<(), String> {
        self.visit(depth)?;
        match t {
            Term::Infix(Op::And, a, b) => {
                self.learn(a, depth + 1)?;
                self.learn(b, depth + 1)?;
            }
            Term::Infix(Op::Le | Op::Lt, _, _) => {
                self.bounds.insert(t.clone());
            }
            _ => {}
        }
        Ok(())
    }

    fn fits(&self, x: &Term, limit: i128) -> Term {
        if let Term::Infix(Op::Mod, _, divisor) = x {
            if literal(divisor).is_some_and(|d| d > 0 && d <= limit) {
                return Term::True;
            }
        }
        if let Some(n) = literal(x) {
            return if (0..limit).contains(&n) {
                Term::True
            } else {
                Term::False
            };
        }
        let mut guards = Vec::new();
        let nonnegative = le(int(0), x.clone());
        if !self.bounds.contains(&nonnegative) && !self.bounds.contains(&lt(int(-1), x.clone())) {
            guards.push(nonnegative);
        }
        let upper = le(x.clone(), int(limit - 1));
        if !self.bounds.contains(&upper) && !self.bounds.contains(&lt(x.clone(), int(limit))) {
            guards.push(upper);
        }
        conj(guards)
    }

    fn pack(&mut self, width: u32, factor: i128, lo: &Term, hi: &Term) -> Result<Term, String> {
        let modulus = 1i128 << width;
        let guard = conj(vec![self.fits(lo, factor), self.fits(hi, modulus / factor)]);
        let sum = infix(Op::Add, lo.clone(), infix(Op::Mul, hi.clone(), int(factor)));
        if guard == Term::True {
            return Ok(sum);
        }
        let key = (width, factor, lo.clone(), hi.clone());
        if let Some(word) = self.packed.get(&key) {
            return Ok(word.clone());
        }
        if self.binders.len() >= MAX_WORDS {
            return Err("native proof limit: packed word values".into());
        }
        let bv = Bv::new("packed");
        let word = bv.var();
        self.integers.insert(bv.id);
        self.binders.push(GoalBinder {
            bv,
            carrier: Carrier::Int,
            source: "unsigned packed word".into(),
        });
        self.facts.push(Hyp {
            term: and(le(int(0), word.clone()), le(word.clone(), int(modulus - 1))),
            origin: "unsigned OR result range".into(),
        });
        self.facts.push(Hyp {
            term: imp(guard, eq(word.clone(), sum)),
            origin: "disjoint unsigned bit fields".into(),
        });
        self.packed.insert(key, word.clone());
        Ok(word)
    }

    fn integer(&mut self, t: &Term, depth: usize) -> Result<bool, String> {
        self.visit(depth)?;
        Ok(match t {
            Term::Int(n) => i128::try_from(n).is_ok(),
            Term::Var(id) => self.integers.contains(id),
            Term::Neg(x) => self.integer(x, depth + 1)?,
            Term::Infix(Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Mod, a, b) => {
                self.integer(a, depth + 1)? && self.integer(b, depth + 1)?
            }
            _ => false,
        })
    }

    fn reduce(&mut self, t: &Term, depth: usize) -> Result<Option<Term>, String> {
        let Term::App(f, args) = t else {
            return Ok(None);
        };
        let Term::Const(op @ ("Makoto.band" | "Makoto.bor")) = f.as_ref() else {
            return Ok(None);
        };
        let [Term::Nat(w), Term::BFalse, x, y] = args.as_slice() else {
            return Ok(None);
        };
        let Some(width) = u32::try_from(w).ok().filter(|v| (1..=64).contains(v)) else {
            return Ok(None);
        };
        if !self.integer(x, depth + 1)? || !self.integer(y, depth + 1)? {
            return Ok(None);
        }
        let unsigned = (1i128 << width) - 1;
        if let (Some(a), Some(b)) = (literal(x), literal(y)) {
            let word = if *op == "Makoto.band" { a & b } else { a | b };
            return Ok(Some(int(word & unsigned)));
        }
        for (lo, field) in [(x, y), (y, x)] {
            if *op == "Makoto.band" {
                if let Some(mask) = literal(field).filter(|&mask| (0..=unsigned).contains(&mask)) {
                    let modulus = mask + 1;
                    if pow2_in(modulus, width) {
                        return Ok(Some(infix(Op::Mod, lo.clone(), int(modulus))));
                    }
                }
            } else if let Some(factor) =
                literal(field).filter(|&v| v <= unsigned && pow2_in(v, width))
            {
                // This constant occupies exactly the bit above the low field.
                return self.pack(width, factor, lo, &int(1)).map(Some);
            } else if let Term::Infix(Op::Mul, a, b) = field {
                for (hi, c) in [(a, b), (b, a)] {
                    if let Some(factor) = literal(c).filter(|&n| pow2_in(n, width)) {
                        return self.pack(width, factor, lo, hi).map(Some);
                    }
                }
            }
        }
        Ok(None)
    }

    fn rewrite(&mut self, t: &mut Term, depth: usize) -> Result<(), String> {
        self.visit(depth)?;
        match t {
            Term::Infix(_, a, b) => {
                self.rewrite(a, depth + 1)?;
                self.rewrite(b, depth + 1)?;
            }
            Term::Neg(x) | Term::BNot(x) | Term::Not(x) => self.rewrite(x, depth + 1)?,
            Term::App(_, args) => {
                for a in args {
                    self.rewrite(a, depth + 1)?;
                }
                if let Some(result) = self.reduce(t, depth)? {
                    *t = result;
                }
            }
            // Scoped values and dependent branches have no place in a top-level guard.
            _ => {}
        }
        Ok(())
    }
}

pub(super) fn normalize(goal: &mut Goal) -> Result<(), String> {
    let mut pass = Packing {
        integers: goal
            .binders
            .iter()
            .filter(|b| b.carrier == Carrier::Int)
            .map(|b| b.bv.id)
            .collect(),
        bounds: HashSet::new(),
        packed: HashMap::new(),
        binders: vec![],
        facts: vec![],
        visits: 0,
    };
    for h in &goal.hyps {
        pass.learn(&h.term, 0)?;
    }
    for h in &mut goal.hyps {
        pass.rewrite(&mut h.term, 0)?;
    }
    pass.rewrite(&mut goal.claim, 0)?;
    goal.binders.extend(pass.binders);
    goal.hyps.extend(pass.facts);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native_proof::{kernel, lower, search};
    use ukehi::term::{app, nat};

    fn op(name: &'static str, w: u32, a: Term, b: Term) -> Term {
        app(Term::Const(name), vec![nat(w), Term::BFalse, a, b])
    }
    fn goal(vars: &[&Bv], claim: Term) -> Goal {
        Goal {
            binders: vars
                .iter()
                .map(|b| GoalBinder {
                    bv: (**b).clone(),
                    carrier: Carrier::Int,
                    source: String::new(),
                })
                .collect(),
            hyps: vec![],
            claim,
        }
    }
    fn assume(term: Term) -> Hyp {
        Hyp {
            term,
            origin: String::new(),
        }
    }

    #[test]
    fn low_bit_mask_is_euclidean_remainder_at_every_supported_endpoint() {
        let x = Bv::new("x");
        for (width, bits) in [(1, 0), (1, 1), (16, 8), (64, 64)] {
            let modulus = 1i128 << bits;
            for (lhs, rhs) in [(x.var(), int(modulus - 1)), (int(modulus - 1), x.var())] {
                let rem = infix(Op::Mod, x.var(), int(modulus));
                let mut g = goal(&[&x], eq(op("Makoto.band", width, lhs, rhs), rem.clone()));
                normalize(&mut g).unwrap();
                assert_eq!(g.claim, eq(rem.clone(), rem));
            }
        }
        for (w, n, mask, result) in [
            (8, -3, 15, 13),
            (16, -257, 255, 255),
            (64, i128::MIN, i128::from(u64::MAX), 0),
        ] {
            let mut g = goal(
                &[],
                eq(op("Makoto.band", w, int(n), int(mask)), int(result)),
            );
            normalize(&mut g).unwrap();
            assert_eq!(g.claim, eq(int(result), int(result)));
        }
    }

    #[test]
    fn literal_marker_sits_above_the_masked_low_bits_only() {
        let x = Bv::new("x");
        let low = op("Makoto.band", 64, x.var(), int(127));
        let mut g = goal(&[&x], eq(op("Makoto.bor", 8, low, int(128)), int(0)));
        normalize(&mut g).unwrap();
        assert_eq!(
            g.claim,
            eq(
                infix(
                    Op::Add,
                    infix(Op::Mod, x.var(), int(128)),
                    infix(Op::Mul, int(1), int(128))
                ),
                int(0)
            )
        );
        let mut crossed = goal(&[&x], eq(op("Makoto.bor", 8, x.var(), int(128)), int(0)));
        normalize(&mut crossed).unwrap();
        assert!(crossed
            .hyps
            .iter()
            .any(|h| matches!(h.term, Term::Infix(Op::Imp, ..))));
        // x=128 makes raw addition 256 and the OR result 128.
        assert_ne!(128 + 128, 128 | 128);
    }

    #[test]
    fn adjacent_unsigned_fields_require_both_component_bounds() {
        let lo = Bv::new("lo");
        let hi = Bv::new("hi");
        let vars = [&lo, &hi];
        let shifted = infix(Op::Mul, int(16), hi.var());
        let sum = infix(Op::Add, lo.var(), infix(Op::Mul, hi.var(), int(16)));
        let claim = eq(op("Makoto.bor", 8, shifted, lo.var()), sum.clone());
        let mut in_range = goal(&vars, claim.clone());
        for x in [lo.var(), hi.var()] {
            in_range
                .hyps
                .push(assume(and(le(int(0), x.clone()), lt(x, int(16)))));
        }
        normalize(&mut in_range).unwrap();
        assert_eq!(in_range.binders.len(), 2);
        assert_eq!(in_range.claim, eq(sum.clone(), sum));
        let mut unconstrained = goal(&vars, claim);
        normalize(&mut unconstrained).unwrap();
        assert_eq!(unconstrained.binders.len(), 3);
        let branches = lower::lower(&unconstrained).unwrap();
        for (a, b) in [(16i128, 1i128), (1, 16), (-1, 0), (0, -1)] {
            let actual = (a | (16 * b)) & 255;
            assert_ne!(actual, a + 16 * b);
            assert!(branches.iter().any(|rows| rows.iter().all(|r| r[0]
                + r[1] * a
                + r[2] * b
                + r[3] * actual
                >= 0)));
        }
        assert!(!branches
            .iter()
            .all(|rows| search::refute(rows).is_some_and(|w| kernel::check(rows, &w).unwrap())));
    }

    #[test]
    fn unsupported_width_mask_signedness_and_local_binders_are_untouched() {
        let x = Bv::new("x");
        let signed = app(
            Term::Const("Makoto.band"),
            vec![nat(8), Term::BTrue, x.var(), int(15)],
        );
        let unsigned = op("Makoto.band", 8, x.var(), int(15));
        for term in [
            signed,
            op("Makoto.band", 8, x.var(), int(6)),
            op("Makoto.band", 0, x.var(), int(0)),
            op("Makoto.band", 65, x.var(), int(15)),
            op("Makoto.band", 4, x.var(), int(255)),
            op("Makoto.bor", 8, x.var(), infix(Op::Mul, x.var(), int(3))),
            Term::Let(
                x.clone(),
                Carrier::Int,
                Box::new(int(1)),
                Box::new(unsigned),
            ),
        ] {
            let input = goal(&[&x], eq(term, int(1)));
            let mut g = input.clone();
            normalize(&mut g).unwrap();
            assert_eq!(g, input);
        }
    }
}
