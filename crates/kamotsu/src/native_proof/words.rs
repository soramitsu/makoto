//! Interpret fixed-width XOR in the Ukehi vocabulary. Equal bits cancel in pairs.
//! Every symbolic result is abstracted by an integer with the signed or unsigned
//! output range. Recovering an untruncated operand requires its range premise.
use std::collections::{BTreeSet, HashMap};
use ukehi::term::{and, eq, imp, int, le, Bid, Bv, Carrier, Op, Term};
use ukehi::{Goal, GoalBinder, Hyp};

const MAX_VISITS: usize = 16_384;
const MAX_WORDS: usize = 64;

#[derive(Clone, PartialEq, Eq, Hash)]
struct Bits {
    width: u32,
    literal: u64,
    variables: BTreeSet<Bid>,
}

impl Bits {
    fn atom(width: u32, id: Bid) -> Self {
        Self {
            width,
            literal: 0,
            variables: BTreeSet::from([id]),
        }
    }

    fn literal(width: u32, n: i128) -> Self {
        Self {
            width,
            literal: (n as u64) & (u64::MAX >> (64 - width)),
            variables: BTreeSet::new(),
        }
    }

    fn xor(mut self, rhs: Self) -> Self {
        self.literal ^= rhs.literal;
        for id in rhs.variables {
            if !self.variables.remove(&id) {
                self.variables.insert(id);
            }
        }
        self
    }
}

fn bounds(width: u32, signed: bool) -> (i128, i128) {
    let max = 1i128 << (width - u32::from(signed));
    (if signed { -max } else { 0 }, max - 1)
}

fn decode(value: u64, width: u32, signed: bool) -> i128 {
    let n = i128::from(value);
    if signed && value & (1u64 << (width - 1)) != 0 {
        n - (1i128 << width)
    } else {
        n
    }
}

fn within(value: &Term, lo: i128, hi: i128) -> Term {
    and(le(int(lo), value.clone()), le(value.clone(), int(hi)))
}

struct Words {
    integers: BTreeSet<Bid>,
    // Only unconditional equalities in the original context can bind constants.
    known: HashMap<Bid, i128>,
    by_value: HashMap<(Bits, bool), Bid>,
    by_id: HashMap<Bid, Bits>,
    binders: Vec<GoalBinder>,
    facts: Vec<Hyp>,
    visits: usize,
}

impl Words {
    fn value(&self, term: &Term) -> Option<i128> {
        match term {
            Term::Int(n) => i128::try_from(n).ok(),
            Term::Var(id) => self.known.get(id).copied(),
            _ => None,
        }
    }

    fn bits(&self, width: u32, term: &Term) -> Option<Bits> {
        if let Some(n) = self.value(term) {
            return Some(Bits::literal(width, n));
        }
        let Term::Var(id) = term else { return None };
        if let Some(bits) = self.by_id.get(id).filter(|b| b.width == width) {
            return Some(bits.clone());
        }
        self.integers.contains(id).then(|| Bits::atom(width, *id))
    }

    fn fact(&mut self, term: Term) {
        self.facts.push(Hyp {
            term,
            origin: "fixed-width XOR".into(),
        });
    }

    fn reduce(&mut self, t: &Term) -> Result<Option<Term>, String> {
        let Term::App(fun, args) = t else {
            return Ok(None);
        };
        if !matches!(fun.as_ref(), Term::Const("Makoto.bxor")) {
            return Ok(None);
        }
        let [Term::Nat(n), sign, x, y] = args.as_slice() else {
            return Ok(None);
        };
        let signed = match sign {
            Term::BTrue => true,
            Term::BFalse => false,
            _ => return Ok(None),
        };
        let Some(width) = u32::try_from(n).ok().filter(|w| (1..=64).contains(w)) else {
            return Ok(None);
        };
        let (Some(lhs), Some(rhs)) = (self.bits(width, x), self.bits(width, y)) else {
            return Ok(None);
        };
        let bits = lhs.xor(rhs);
        if bits.variables.is_empty() {
            return Ok(Some(int(decode(bits.literal, width, signed))));
        }
        if let Some(id) = self.by_value.get(&(bits.clone(), signed)) {
            return Ok(Some(Term::Var(*id)));
        }
        if self.binders.len() >= MAX_WORDS {
            return Err("native proof limit: abstract word values".into());
        }
        let binder = Bv::new("word");
        let result = binder.var();
        self.binders.push(GoalBinder {
            bv: binder.clone(),
            carrier: Carrier::Int,
            source: "word result".into(),
        });
        self.integers.insert(binder.id);
        let (lo, hi) = bounds(width, signed);
        self.fact(within(&result, lo, hi));
        if bits.literal == 0 && bits.variables.len() == 1 {
            let x = Term::Var(*bits.variables.first().expect("singleton"));
            self.fact(imp(within(&x, lo, hi), eq(result.clone(), x)));
        }
        self.by_value.insert((bits.clone(), signed), binder.id);
        self.by_id.insert(binder.id, bits);
        Ok(Some(result))
    }

    fn rewrite(&mut self, t: &mut Term, depth: usize) -> Result<(), String> {
        self.visits += 1;
        if depth > 128 || self.visits > MAX_VISITS {
            return Err("native proof limit: word traversal".into());
        }
        match t {
            Term::Infix(_, a, b) => {
                self.rewrite(a, depth + 1)?;
                self.rewrite(b, depth + 1)?;
            }
            Term::Not(a) | Term::Neg(a) | Term::BNot(a) => self.rewrite(a, depth + 1)?,
            Term::App(_, args) => {
                for a in args {
                    self.rewrite(a, depth + 1)?;
                }
                if let Some(result) = self.reduce(t)? {
                    *t = result;
                }
            }
            // Do not lift a local variable through a binder or a match arm.
            _ => {}
        }
        Ok(())
    }

    fn learn(&mut self, term: &Term) {
        if let Term::Infix(Op::Eq, a, b) = term {
            for (variable, value) in [(a, b), (b, a)] {
                if let Term::Var(id) = variable.as_ref() {
                    if self.integers.contains(id) {
                        if let Some(n) = self.value(value) {
                            self.known.entry(*id).or_insert(n);
                        }
                    }
                }
            }
        }
    }
}

pub(super) fn normalize(goal: &mut Goal) -> Result<(), String> {
    let mut words = Words {
        integers: goal
            .binders
            .iter()
            .filter(|b| b.carrier == Carrier::Int)
            .map(|b| b.bv.id)
            .collect(),
        known: HashMap::new(),
        by_value: HashMap::new(),
        by_id: HashMap::new(),
        binders: Vec::new(),
        facts: Vec::new(),
        visits: 0,
    };
    // An earlier premise may supply a constant used to evaluate a later XOR.
    // The premise establishing that constant remains in the goal.
    for hyp in &mut goal.hyps {
        words.rewrite(&mut hyp.term, 0)?;
        words.learn(&hyp.term);
    }
    words.rewrite(&mut goal.claim, 0)?;
    goal.binders.extend(words.binders);
    goal.hyps.extend(words.facts);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native_proof::{kernel, lower, search};
    use ukehi::term::{app, nat};

    fn xor(width: u32, signed: bool, x: Term, m: Term) -> Term {
        app(
            Term::Const("Makoto.bxor"),
            vec![
                nat(width),
                if signed { Term::BTrue } else { Term::BFalse },
                x,
                m,
            ],
        )
    }

    #[test]
    fn cancellation_requires_a_range_matching_the_outer_interpretation() {
        let x = Bv::new("x");
        let m = Bv::new("m");
        let test = |range| {
            let mut goal = Goal {
                binders: [&x, &m]
                    .into_iter()
                    .map(|v| GoalBinder {
                        bv: v.clone(),
                        carrier: Carrier::Int,
                        source: String::new(),
                    })
                    .collect(),
                hyps: vec![Hyp {
                    origin: String::new(),
                    term: range,
                }],
                claim: eq(
                    xor(8, false, xor(8, true, x.var(), m.var()), m.var()),
                    x.var(),
                ),
            };
            normalize(&mut goal).unwrap();
            lower::lower(&goal).unwrap().iter().all(|rows| {
                search::refute(rows).is_some_and(|weights| kernel::check(rows, &weights).unwrap())
            })
        };
        assert!(test(within(&x.var(), 0, 255)));
        assert!(!test(within(&x.var(), -128, 127)));
        assert!(!test(Term::True));
    }

    #[test]
    fn xor_literals_truncate_and_sign_extend() {
        for (width, signed, x, y, expected) in [
            (8, true, -1, 3, -4),
            (8, false, -1, 3, 252),
            (64, true, i128::MIN, -1, -1),
        ] {
            let mut goal = Goal {
                binders: vec![],
                hyps: vec![],
                claim: eq(xor(width, signed, int(x), int(y)), int(expected)),
            };
            normalize(&mut goal).unwrap();
            assert_eq!(goal.claim, eq(int(expected), int(expected)));
        }
    }
}
