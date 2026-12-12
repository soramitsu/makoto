//! Guarded congruence at a result equality. The verifier supplies both
//! interpretation equations. No property follows from a host call's name,
//! and a failed call provides no equation for its output.
use super::{applied, conjuncts, Prep, LIMIT, MAX_FACTS, R};
use std::collections::BTreeMap;
use ukehi::term::{conj_keep, eq, int, seq_len, Bid, Op, Term};

const X25519: &str = "Makoto.V2.Host.os_x25519_public";
const LOOKUP: &str = "Makoto.V2.Env.lookup";
const NO_MATCH: &str = "no established deterministic host equality";

// Only unguarded equalities of outer variables of the same carrier can
// introduce an alias. Use binder identity, never the printed spelling.
// Compound terms (such as projections) must be structurally identical.
#[derive(Default)]
struct Aliases(BTreeMap<Bid, Bid>);

impl Aliases {
    fn label(&self, id: Bid) -> Bid {
        self.0.get(&id).copied().unwrap_or(id)
    }

    fn join(&mut self, lhs: Bid, rhs: Bid) {
        let x = self.label(lhs);
        let y = self.label(rhs);
        if x != y {
            for v in self.0.values_mut() {
                if *v == y {
                    *v = x;
                }
            }
            self.0.insert(y, x);
        }
    }

    fn same(&self, l: &Term, r: &Term) -> bool {
        l == r || matches!((l, r), (Term::Var(x), Term::Var(y)) if self.label(*x) == self.label(*y))
    }
}

struct Equation<'a> {
    result: &'a Term,
    value: &'a Term,
    guard: Option<&'a Term>,
}

struct Observation<'a> {
    symbol: &'static str,
    args: &'a [Term],
    guards: Vec<Term>,
}

// A whole-buffer observation may use the fresh written range only
// if list_splice old 0 (len old) written = written. Keep the original
// window guard and generate a new obligation for the upper endpoint.
// In particular equal prefixes say nothing about two different tails.
fn observations<'a>(
    facts: &[Equation<'a>],
    names: &Aliases,
    target: &Term,
) -> R<Vec<Observation<'a>>> {
    let mut out = Vec::new();
    for call in facts {
        let (symbol, args) = match call.value {
            Term::App(head, args) => match (head.as_ref(), args.as_slice()) {
                (Term::Const(X25519), [_]) => (X25519, args.as_slice()),
                (Term::Const(LOOKUP), [_, _]) => (LOOKUP, args.as_slice()),
                _ => continue,
            },
            _ => continue,
        };
        let mut add = |mut guards: Vec<Term>| -> R<()> {
            if out.len() >= MAX_FACTS {
                return Err(LIMIT.into());
            }
            guards.extend(call.guard.cloned());
            out.push(Observation {
                symbol,
                args,
                guards,
            });
            Ok(())
        };
        if names.same(target, call.result) {
            add(Vec::new())?;
        }
        if symbol != X25519 {
            continue;
        }
        for write in facts {
            let Some([old, lo, hi, written]) = applied(write.value, "Makoto.V2.list_splice") else {
                continue;
            };
            if names.same(target, write.result) && names.same(written, call.result) && lo == &int(0)
            {
                let mut guards = vec![eq(hi.clone(), seq_len(old.clone()))];
                guards.extend(write.guard.cloned());
                add(guards)?;
            }
        }
    }
    Ok(out)
}

pub(super) fn prepare(p: &mut Prep) -> R<()> {
    let Term::Infix(Op::Eq, left, right) = &p.goal.claim else {
        return Err(NO_MATCH.into());
    };
    let (Term::Var(a), Term::Var(b)) = (left.as_ref(), right.as_ref()) else {
        return Err(NO_MATCH.into());
    };
    if a == b || !p.carriers.contains_key(a) || p.carriers.get(a) != p.carriers.get(b) {
        return Err(NO_MATCH.into());
    }
    let premises = conjuncts(&p.goal);
    if premises.len() > MAX_FACTS * 4 {
        return Err(LIMIT.into());
    }
    let mut names = Aliases::default();
    let mut facts = Vec::new();
    for premise in premises {
        let (guard, body) = match premise {
            Term::Infix(Op::Imp, g, body) => (Some(g.as_ref()), body.as_ref()),
            _ => (None, premise),
        };
        let Term::Infix(Op::Eq, lhs, rhs) = body else {
            continue;
        };
        if !p.closed(premise) {
            continue;
        }
        if let (None, Term::Var(x), Term::Var(y)) = (guard, lhs.as_ref(), rhs.as_ref()) {
            if p.carriers.get(x) == p.carriers.get(y) {
                names.join(*x, *y);
            }
        }
        if matches!(lhs.as_ref(), Term::Var(_)) && matches!(rhs.as_ref(), Term::App(..)) {
            facts.push(Equation {
                result: lhs,
                value: rhs,
                guard,
            });
        }
    }
    let xs = observations(&facts, &names, left)?;
    let ys = observations(&facts, &names, right)?;
    for x in &xs {
        for y in &ys {
            if x.symbol == y.symbol
                && x.args.len() == y.args.len()
                && x.args.iter().zip(y.args).all(|(a, b)| names.same(a, b))
            {
                // Strengthen just this top-level claim. Equal arguments of
                // the same pure function give equal results if *both* sets
                // of guards hold. No guard is inserted as a hypothesis.
                p.goal.claim = conj_keep(x.guards.iter().chain(&y.guards).cloned().collect());
                p.changed = true;
                return Ok(());
            }
        }
    }
    Err(NO_MATCH.into())
}
