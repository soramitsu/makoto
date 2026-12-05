//! Reuse a known result of a pure call when every byte it observes agrees.
use super::{same, Branches, DefinitionBodies, Goal, Op, Term, NO, R};
use crate::native_proof::{cases::closed_outer, congruence};
use ukehi::term::{eq, Carrier};
use ukehi::Hyp;

pub(in crate::native_proof) fn matrices(
    goal: &Goal,
    defs: &DefinitionBodies,
) -> R<(Branches, Option<String>)> {
    let Term::Infix(Op::Eq, a, b) = &goal.claim else {
        return Err(NO.into());
    };
    let (target, result) = [(a, b), (b, a)]
        .into_iter()
        .find(|(s, _)| matches!(s.as_ref(), Term::App(f, _) if matches!(f.as_ref(), Term::SpecFn { .. })))
        .ok_or(NO)?;
    let Term::App(head, args) = target.as_ref() else {
        return Err(NO.into());
    };
    let Term::SpecFn { module, name } = head.as_ref() else {
        return Err(NO.into());
    };
    let (types, _) = defs.datatypes().signature(module, name).ok_or(NO)?;
    if goal.hyps.len() > 256 || args.len() != types.len() || args.len() > 8 {
        return Err(NO.into());
    }
    let outer = goal.binders.iter().map(|b| b.bv.id).collect();
    if !closed_outer(target, &outer, None, &mut 256) {
        return Err(NO.into());
    }
    // Extract only unconditional conjuncts. A numeric result that occurs in
    // a guarded contract is available only after its guard has been proved.
    let mut g = goal.clone();
    g.hyps.clear();
    let mut todo: Vec<_> = goal.hyps.iter().rev().map(|h| &h.term).collect();
    while let Some(term) = todo.pop() {
        if todo.len() + g.hyps.len() > 1024 {
            return Err(NO.into());
        }
        if let Term::Infix(Op::And, a, b) = term {
            todo.push(b);
            todo.push(a);
        } else {
            g.hyps.push(Hyp {
                term: term.clone(),
                origin: "positive call premise".into(),
            });
        }
    }
    for h in g.hyps.iter().rev() {
        let Term::Infix(Op::Eq, u, v) = &h.term else {
            continue;
        };
        for (known, value) in [(u, v), (v, u)] {
            let Term::App(other, ys) = known.as_ref() else {
                continue;
            };
            if other != head || args.len() != ys.len() || value != result || target == known {
                continue;
            }
            // A different offset generally observes different bytes. Only
            // candidates with equal scalar arguments are eligible here.
            if !types.iter().zip(args.iter().zip(ys)).all(|(ty, (x, y))| {
                matches!(ty, Carrier::List(_))
                    || x == y
                    || congruence::establish(&Goal {
                        claim: eq(x.clone(), y.clone()),
                        ..g.clone()
                    })
            }) {
                continue;
            }
            if let Ok(rows) = same(&g, defs, target, known) {
                return Ok((rows, None));
            }
        }
    }
    Err(NO.into())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native_proof::{kernel, search};
    use ukehi::term::{and, app, imp, int, le, lt, seq_get, seq_len, Bv};
    use ukehi::GoalBinder;

    #[test]
    fn a_stored_byte_preserves_only_disjoint_reads_of_an_established_call() {
        let src = b"spec fn word(s:Seq<u8>,at:int,n:int)->int
            requires 0<=at && 0<=n && at+n<=s.len() decreases n
            {if n==0 {0} else {s[at] as int+256*word(s,at+1,n-1)}}";
        let prog = makoto_front::check_package(
            &[
                ("src/main.mkt", b"fn main() {}"),
                ("src/main.spec.mkt", src),
            ],
            &makoto_front::Options {
                package: "word".into(),
                granted: None,
            },
        )
        .unwrap();
        let defs = DefinitionBodies::from_program(&prog.program).unwrap();
        let s = Bv::new("s");
        let head = Term::SpecFn {
            module: "main".into(),
            name: "word".into(),
        };
        let call = |s: Term| app(head.clone(), vec![s, int(0), int(1)]);
        let range = |s: Term| {
            let j = Bv::new("j");
            let cell = seq_get(s.clone(), j.var());
            Term::Forall(
                j.clone(),
                Carrier::Int,
                Box::new(imp(
                    le(int(0), j.var()),
                    imp(
                        lt(j.var(), seq_len(s)),
                        and(le(int(0), cell.clone()), le(cell, int(255))),
                    ),
                )),
            )
        };
        for (index, unconditional, expected) in
            [(1, true, true), (0, true, false), (1, false, false)]
        {
            let updated = app(
                Term::Const("Makoto.Seq.update"),
                vec![s.var(), int(index), int(42)],
            );
            let mut known = eq(call(s.var()), int(7));
            if !unconditional {
                known = imp(Term::False, known);
            }
            let g = Goal {
                binders: vec![GoalBinder {
                    bv: s.clone(),
                    carrier: Carrier::List(Box::new(Carrier::Int)),
                    source: String::new(),
                }],
                hyps: vec![
                    Hyp {
                        term: and(range(s.var()), and(range(updated.clone()), known)),
                        origin: String::new(),
                    },
                    Hyp {
                        term: eq(seq_len(s.var()), int(2)),
                        origin: String::new(),
                    },
                ],
                claim: eq(call(updated), int(7)),
            };
            let r = matrices(&g, &defs);
            let accepted = r.as_ref().is_ok_and(|(rows, _)| {
                rows.iter().all(|row| {
                    search::refute(row).is_some_and(|w| kernel::check(row, &w) == Ok(true))
                })
            });
            assert_eq!(
                accepted, expected,
                "index {index}, unconditional {unconditional}: {r:?}"
            );
        }
    }
}
