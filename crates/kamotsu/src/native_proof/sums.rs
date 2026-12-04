//! Interpret only the recursive declarations Ukehi identified as a guarded
//! sum of u64 elements. On its domain the recursion is ordinary finite list
//! addition. Outside that domain the declared result is zero.
use std::collections::{HashMap, HashSet};
use ukehi::term::{
    and, conj, eq, imp, infix, int, le, lt, seq_get, seq_len, Bv, Carrier, Op, Term,
};
use ukehi::{Goal, GoalBinder, GuardedSums, Hyp};

const LIMIT: &str = "native proof limit: guarded integer sums";
const MAX_VISITS: usize = 8192;
const MAX_SUMS: usize = 32;

fn word(x: Term) -> Term {
    and(le(int(0), x.clone()), le(x, int(u64::MAX)))
}

fn update(seq: &Term) -> Option<(&Term, &Term, &Term)> {
    let Term::App(f, args) = seq else { return None };
    match (f.as_ref(), args.as_slice()) {
        (Term::Const("Makoto.Seq.update"), [s, i, v]) => Some((s, i, v)),
        _ => None,
    }
}

// Recover the list only from Ukehi's complete, universally quantified
// u64-element well-formedness premise. A fact about a single element or a
// weaker bound cannot establish this domain.
fn domain_premise(t: &Term) -> Option<&Term> {
    let Term::Forall(w, Carrier::Int, body) = t else {
        return None;
    };
    let Term::Infix(Op::Imp, lower, rest) = body.as_ref() else {
        return None;
    };
    let Term::Infix(Op::Imp, upper, bounds) = rest.as_ref() else {
        return None;
    };
    let Term::Infix(Op::Lt, i, len) = upper.as_ref() else {
        return None;
    };
    let Term::App(f, args) = len.as_ref() else {
        return None;
    };
    let (Term::Const("Makoto.Seq.len"), [s]) = (f.as_ref(), args.as_slice()) else {
        return None;
    };
    let index = w.var();
    (i.as_ref() == &index
        && lower.as_ref() == &le(int(0), index.clone())
        && bounds.as_ref() == &word(seq_get(s.clone(), index)))
        .then_some(s)
}

struct Sums<'a> {
    supported: &'a GuardedSums,
    domains: HashSet<Term>,
    values: HashMap<Term, Bv>,
    binders: Vec<GoalBinder>,
    facts: Vec<Hyp>,
    visits: usize,
}

impl Sums<'_> {
    fn visit(&mut self, depth: usize) -> Result<(), String> {
        self.visits += 1;
        if self.visits > MAX_VISITS || depth > 128 {
            Err(LIMIT.into())
        } else {
            Ok(())
        }
    }

    // A sufficient condition for every element to belong to u64.
    fn domain(&mut self, seq: &Term, depth: usize) -> Result<Option<Term>, String> {
        self.visit(depth)?;
        if self.domains.contains(seq) {
            return Ok(Some(Term::True));
        }
        if let Term::ListLit(Carrier::Int, xs) = seq {
            if xs.len() <= 32 {
                return Ok(Some(conj(xs.iter().cloned().map(word).collect())));
            }
        }
        if let Some((base, _, v)) = update(seq) {
            return Ok(self
                .domain(base, depth + 1)?
                .map(|d| and(d, word(v.clone()))));
        }
        Ok(None)
    }

    fn total(&mut self, s: &Term, depth: usize) -> Result<Term, String> {
        self.visit(depth)?;
        if let Some(b) = self.values.get(s) {
            return Ok(b.var());
        }
        if let Term::ListLit(Carrier::Int, elements) = s {
            if elements.len() <= 32 {
                let mut sum = 0i128;
                let mut literal = true;
                for x in elements {
                    if let Term::Int(n) = x {
                        let Ok(elem) = u64::try_from(n) else {
                            return Ok(int(0));
                        };
                        sum += i128::from(elem);
                    } else {
                        literal = false;
                    }
                }
                if literal {
                    return Ok(int(sum));
                }
            }
        }
        if self.values.len() == MAX_SUMS {
            return Err(LIMIT.into());
        }
        let b = Bv::new("total");
        let result = b.var();
        self.values.insert(s.clone(), b.clone());
        self.binders.push(GoalBinder {
            bv: b,
            carrier: Carrier::Int,
            source: "guarded list sum".into(),
        });
        if let Some((base, i, v)) = update(s) {
            if let Some(domain) = self.domain(base, depth + 1)? {
                let old = self.total(base, depth + 1)?;
                let cell = seq_get(base.clone(), i.clone());
                let in_range = and(le(int(0), i.clone()), lt(i.clone(), seq_len(base.clone())));
                let value = infix(Op::Add, infix(Op::Sub, old, cell), v.clone());
                self.facts.push(Hyp {
                    term: imp(
                        conj(vec![domain, word(v.clone()), in_range]),
                        eq(result.clone(), value),
                    ),
                    origin: "sum of an in-range u64 list update".into(),
                });
            }
        }
        Ok(result)
    }

    fn rewrite(&mut self, t: &mut Term, depth: usize) -> Result<(), String> {
        self.visit(depth)?;
        match t {
            Term::App(f, args) => {
                for a in args.iter_mut() {
                    self.rewrite(a, depth + 1)?;
                }
                if let (Term::SpecFn { module, name }, [s]) = (f.as_ref(), args.as_slice()) {
                    if self.supported.contains(module, name) {
                        *t = self.total(s, depth + 1)?;
                    }
                }
            }
            Term::Infix(_, a, b) => {
                self.rewrite(a, depth + 1)?;
                self.rewrite(b, depth + 1)?;
            }
            Term::Not(a) | Term::BNot(a) | Term::Neg(a) => self.rewrite(a, depth + 1)?,
            _ => {}
        }
        Ok(())
    }
}

pub(super) fn normalize(goal: &mut Goal, supported: &GuardedSums) -> Result<(), String> {
    if supported.is_empty() {
        return Ok(());
    }
    let mut pass = Sums {
        supported,
        domains: goal
            .hyps
            .iter()
            .filter_map(|h| domain_premise(&h.term).cloned())
            .collect(),
        values: HashMap::new(),
        binders: Vec::new(),
        facts: Vec::new(),
        visits: 0,
    };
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
    #[test]
    fn list_domain_requires_both_bounds_on_every_in_range_element() {
        let s = Bv::new("s").var();
        let i = Bv::new("i");
        let make = |bounds| {
            Term::Forall(
                i.clone(),
                Carrier::Int,
                Box::new(imp(
                    le(int(0), i.var()),
                    imp(lt(i.var(), seq_len(s.clone())), bounds),
                )),
            )
        };
        assert_eq!(
            domain_premise(&make(word(seq_get(s.clone(), i.var())))),
            Some(&s)
        );
        assert_eq!(
            domain_premise(&make(word(seq_get(s.clone(), int(0))))),
            None
        );
    }
}
