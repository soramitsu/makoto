//! One guarded recurrence step can coincide with the executable update after
//! expanding its helpers and reinstating positive equations from the caller.
use super::{case, context, guards, lengths, packed, walk, R};
use crate::native_proof::{cases::closed_outer, Branches};
use std::collections::{BTreeMap, BTreeSet};
use ukehi::term::{conj, eq, not, Bid, Op, Term};
use ukehi::{DefinitionBodies, Goal};

const NO: &str = "no matching guarded calculation";
fn has(t: &Term, f: &Term) -> bool {
    let mut found = false;
    walk(
        t,
        |x| found |= matches!(x,Term::App(h,_) if h.as_ref()==f),
        400,
    );
    found
}
struct Reduce<'a> {
    defs: &'a DefinitionBodies,
    head: &'a Term,
    outer: &'a BTreeSet<Bid>,
    aliases: &'a BTreeMap<Bid, Term>,
    previous: &'a [(Term, Term)],
    remaining: usize,
}
impl Reduce<'_> {
    fn term(&mut self, t: &Term, stack: &mut BTreeSet<Bid>, depth: usize) -> R<Term> {
        self.remaining = self.remaining.checked_sub(1).ok_or(NO)?;
        if depth > 64 {
            return Err(NO.into());
        }
        if let Term::Var(id) = t {
            if let Some(v) = self.aliases.get(id) {
                if stack.insert(*id) {
                    let r = self.term(v, stack, depth + 1);
                    stack.remove(id);
                    return r;
                }
            }
            return Ok(t.clone());
        }
        let mut child = |x: &Term| self.term(x, stack, depth + 1);
        let mut v = match t {
            Term::App(f, xs) => Term::App(f.clone(), xs.iter().map(&mut child).collect::<R<_>>()?),
            Term::Infix(op, a, b) => Term::Infix(*op, Box::new(child(a)?), Box::new(child(b)?)),
            Term::Ite(c, a, b) => Term::Ite(
                Box::new(child(c)?),
                Box::new(child(a)?),
                Box::new(child(b)?),
            ),
            Term::CIte(k, c, a, b) => Term::CIte(
                k.clone(),
                Box::new(child(c)?),
                Box::new(child(a)?),
                Box::new(child(b)?),
            ),
            Term::Neg(x) => Term::Neg(Box::new(child(x)?)),
            Term::Not(x) => Term::Not(Box::new(child(x)?)),
            _ => t.clone(),
        };
        if let Term::Infix(Op::Sub, a, b) = &v {
            if let Term::Infix(Op::Sub, c, d) = b.as_ref() {
                if matches!(a.as_ref(), Term::Int(_)) && a == c {
                    return Ok((**d).clone());
                }
            }
        }
        if let Term::App(f, _) = &v {
            if f.as_ref() == self.head {
                lengths(&mut v, &mut self.remaining, 0)?;
                if let Some((_, value)) = self.previous.iter().find(|(old, _)| old == &v) {
                    // The source value must be free of this recurrence.
                    return self.term(value, stack, depth + 1);
                }
            } else if matches!(f.as_ref(), Term::SpecFn { .. }) {
                if let Some(body) = self.defs.unfold_head(&v)? {
                    if !closed_outer(&v, self.outer, None, &mut 256) {
                        return Err(NO.into());
                    }
                    return self.term(&body, stack, depth + 1);
                }
            }
        }
        Ok(v)
    }
}
fn attempt(g: &Goal, call: &Term, value: &Term, defs: &DefinitionBodies) -> R<Branches> {
    let Term::App(f, args) = call else {
        return Err(NO.into());
    };
    let Term::SpecFn { module, name } = f.as_ref() else {
        return Err(NO.into());
    };
    if !matches!(
        defs.datatypes().signature(module, name),
        Some((_, &ukehi::term::Carrier::Int))
    ) || args.len() > 8
    {
        return Err(NO.into());
    }
    let outer = g.binders.iter().map(|v| v.bv.id).collect();
    let mut body = defs.observed_body(call, &outer).ok_or(NO)?;
    if !has(&body, f) {
        return Err(NO.into());
    }
    let mut checks = Vec::new();
    for _ in 0..4 {
        let (c, a, b) = match body {
            Term::Ite(c, a, b) | Term::CIte(_, c, a, b) => (c, a, b),
            _ => break,
        };
        match (has(&a, f), has(&b, f)) {
            (true, false) => {
                packed::require(*c, g, &mut checks)?;
                body = *a;
            }
            (false, true) => {
                packed::require(not(*c), g, &mut checks)?;
                body = *b;
            }
            _ => return Err(NO.into()),
        }
    }
    if checks.is_empty() || !has(&body, f) {
        return Err(NO.into());
    }
    let mut aliases = BTreeMap::new();
    let mut previous = Vec::new();
    for h in &g.hyps {
        let Term::Infix(Op::Eq, a, b) = &h.term else {
            continue;
        };
        for (left, right) in [(a, b), (b, a)] {
            if matches!(left.as_ref(),Term::App(h,_) if h==f)
                && !has(right, f)
                && closed_outer(right, &outer, None, &mut 256)
            {
                let mut lhs = (**left).clone();
                lengths(&mut lhs, &mut 4096, 0)?;
                previous.push((lhs, (**right).clone()));
            }
            if let Term::Var(i) = left.as_ref() {
                if outer.contains(i)
                    && closed_outer(right, &outer, None, &mut 128)
                    && !has(right, f)
                {
                    aliases.entry(*i).or_insert_with(|| (**right).clone());
                }
            }
        }
    }
    if previous.is_empty() {
        return Err(NO.into());
    }
    let mut reduced = Reduce {
        defs,
        head: f,
        outer: &outer,
        aliases: &aliases,
        previous: &previous,
        remaining: 65536,
    };
    let mut solve = g.clone();
    solve.claim = conj(checks);
    let mut out = case(&solve, defs)?.0;
    let mut lhs = reduced.term(value, &mut BTreeSet::new(), 0)?;
    let mut rhs = reduced.term(&body, &mut BTreeSet::new(), 0)?;
    lengths(&mut lhs, &mut reduced.remaining, 0)?;
    lengths(&mut rhs, &mut reduced.remaining, 0)?;
    if lhs == rhs {
        out.push(vec![vec![-1]]);
        return Ok(out);
    }
    solve.claim = eq(lhs, rhs);
    if crate::native_proof::congruence::establish(&solve) {
        out.push(vec![vec![-1]]);
        return Ok(out);
    }
    Err(NO.into())
}
pub(in crate::native_proof) fn matrices(
    goal: &Goal,
    defs: &DefinitionBodies,
) -> R<(Branches, Option<String>)> {
    if goal.hyps.len() > 256
        || goal.binders.len() > 256
        || !matches!(goal.claim, Term::Infix(Op::Eq, _, _))
    {
        return Err(NO.into());
    }
    let Term::Infix(Op::Eq, left, right) = &goal.claim else {
        return Err(NO.into());
    };
    if ![left, right]
        .iter()
        .any(|x| matches!(x.as_ref(), Term::App(f,_) if matches!(f.as_ref(),Term::SpecFn{..})))
    {
        return Err(NO.into());
    }
    let mut g = goal.clone();
    guards::simplify(&mut g);
    context::simplify(&mut g)?;
    let Term::Infix(Op::Eq, a, b) = &g.claim else {
        return Err(NO.into());
    };
    for (call, v) in [(a, b), (b, a)] {
        if let Ok(rows) = attempt(&g, call, v, defs) {
            return Ok((rows, None));
        }
    }
    Err(NO.into())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native_proof::{kernel, search};
    use ukehi::term::{and, app, imp, infix, int, le, lt, seq_get, seq_len, Bv, Carrier};
    use ukehi::{GoalBinder, Hyp};
    const SOURCE: &str = r#"
spec fn step(v:int,b:int)->int { (v+1)+b }
spec fn fold(s:Seq<u8>,a:int,n:int)->int
    requires 0 <= a <= n <= s.len()
    decreases n-a
{
    if n==a {0} else {step(fold(s,a,n-1),s[n-1] as int)}
}
"#;
    fn table(src: &str) -> DefinitionBodies {
        let p = makoto_front::check_package(
            &[
                ("src/main.mkt", b"fn main() {}"),
                ("src/main.spec.mkt", src.as_bytes()),
            ],
            &makoto_front::Options {
                package: "folds".into(),
                granted: None,
            },
        )
        .unwrap();
        DefinitionBodies::from_program(&p.program).unwrap()
    }
    #[test]
    fn an_unguarded_recurrence_or_changed_helper_cannot_prove_the_update() {
        let s = Bv::new("s");
        let a = Bv::new("at");
        let i = Bv::new("i");
        let v = Bv::new("old");
        let call = |n| {
            app(
                Term::SpecFn {
                    module: "main".into(),
                    name: "fold".into(),
                },
                vec![s.var(), a.var(), n],
            )
        };
        let j = Bv::new("j");
        let wf = Term::Forall(
            j.clone(),
            Carrier::Int,
            Box::new(imp(
                le(int(0), j.var()),
                imp(
                    lt(j.var(), seq_len(s.var())),
                    and(
                        le(int(0), seq_get(s.var(), j.var())),
                        le(seq_get(s.var(), j.var()), int(255)),
                    ),
                ),
            )),
        );
        for (src, range, prior, good) in [
            (SOURCE.to_string(), true, true, true),
            (SOURCE.replace("v+1", "v+2"), true, true, false),
            (SOURCE.to_string(), false, true, false),
            (SOURCE.to_string(), true, false, false),
        ] {
            let actual = eq(call(i.var()), v.var());
            let mut facts = vec![
                wf.clone(),
                le(int(0), a.var()),
                le(a.var(), i.var()),
                if prior { actual } else { not(actual) },
            ];
            if range {
                facts.push(lt(i.var(), seq_len(s.var())));
            }
            let g = Goal {
                binders: [
                    (&s, Carrier::List(Box::new(Carrier::Int))),
                    (&a, Carrier::Int),
                    (&i, Carrier::Int),
                    (&v, Carrier::Int),
                ]
                .into_iter()
                .map(|(b, c)| GoalBinder {
                    bv: b.clone(),
                    carrier: c,
                    source: String::new(),
                })
                .collect(),
                hyps: facts
                    .into_iter()
                    .map(|term| Hyp {
                        term,
                        origin: String::new(),
                    })
                    .collect(),
                claim: eq(
                    call(infix(Op::Add, i.var(), int(1))),
                    infix(
                        Op::Add,
                        infix(Op::Add, v.var(), int(1)),
                        seq_get(s.var(), i.var()),
                    ),
                ),
            };
            let result = matrices(&g, &table(&src));
            let valid = result.as_ref().is_ok_and(|(rs, _)| {
                rs.iter()
                    .all(|r| search::refute(r).is_some_and(|w| kernel::check(r, &w).unwrap()))
            });
            assert_eq!(valid, good, "{range}/{prior}: {result:?}");
        }
    }
}
