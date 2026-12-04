//! Reassemble a word from its low-to-high bytes. Every declaration equation
//! and every digit premise comes from the regenerated package goal.
use super::{case, context, guards, quantifiers, R};
use crate::native_proof::{cases::closed_outer, instantiate::instance, Branches};
use std::collections::BTreeSet;
use ukehi::term::{
    app as apply, app1, conj, eq, infix, int, le, lt, nat, seq_get, Bid, Bv, Carrier, Op, Term,
};
use ukehi::{DefinitionBodies, Goal};

const NO: &str = "no matching checked word reassembly";
fn power(j: Term) -> Term {
    app1("Makoto.pow2", infix(Op::Mul, j, int(8)))
}
fn digit(v: &Term, j: Term) -> Term {
    infix(Op::Mod, infix(Op::Div, v.clone(), power(j)), int(256))
}
fn at(base: &Term, i: Term) -> Term {
    infix(Op::Add, base.clone(), i)
}

// Split only unconditional positive conjunctions. The byte-list guard can
// be witnessed by a stronger original full-list range on the identical list.
pub(super) fn require(t: Term, g: &Goal, guards: &mut Vec<Term>) -> R<()> {
    if let Term::Infix(Op::And, a, b) = t {
        require(*a, g, guards)?;
        return require(*b, g, guards);
    }
    if t == Term::True || g.hyps.iter().any(|h| h.term == t) || guards.contains(&t) {
        return Ok(());
    }
    if let Some((xs, lo, hi)) = ukehi::element_range(&t) {
        if g.hyps
            .iter()
            .filter_map(|h| ukehi::element_range(&h.term))
            .any(|(ys, a, b)| xs == ys && lo <= a && b <= hi)
        {
            return Ok(());
        }
        return Err(NO.into());
    }
    if guards.len() >= 80 {
        return Err(NO.into());
    }
    guards.push(t);
    Ok(())
}

fn theorem(g: &Goal, head: &Term, xs: &[Term], value: &Term, defs: &DefinitionBodies) -> R<Term> {
    let [s, start, Term::Int(count)] = xs else {
        return Err(NO.into());
    };
    let count = i128::try_from(count).map_err(|_| NO)?;
    if ![1, 2, 4, 8].contains(&count) {
        return Err(NO.into());
    }
    let bits = count * 8;
    let modulo = int(1_i128 << bits);
    let outer: BTreeSet<Bid> = g.binders.iter().map(|b| b.bv.id).collect();
    if ![s, start, value]
        .into_iter()
        .all(|v| closed_outer(v, &outer, None, &mut 96))
    {
        return Err(NO.into());
    }
    let k = Bv::new("byte_count");
    let mut extended = outer.clone();
    extended.insert(k.id);
    let called = |n: Term| apply(head.clone(), vec![s.clone(), start.clone(), n]);
    let last = infix(Op::Sub, k.var(), int(1));
    let bytes = seq_get(s.clone(), at(start, last.clone()));
    let step = apply(
        Term::Const("Makoto.bor"),
        vec![
            nat(bits),
            Term::BFalse,
            called(last.clone()),
            infix(Op::Mod, infix(Op::Mul, bytes, power(last)), modulo.clone()),
        ],
    );
    let Some(Term::Ite(_, body, default)) = defs.observed_body(&called(k.var()), &extended) else {
        return Err(NO.into());
    };
    let expected = Term::Ite(
        Box::new(eq(k.var(), int(0))),
        Box::new(int(0)),
        Box::new(step),
    );
    if *body != expected || *default != int(0) {
        return Err(NO.into());
    }

    let mut conditions = vec![le(int(0), value.clone()), lt(value.clone(), modulo)];
    for n in 0..=count {
        let Some(Term::Ite(domain, _, _)) = defs.observed_body(&called(int(n)), &outer) else {
            return Err(NO.into());
        };
        require(*domain, g, &mut conditions)?;
    }
    for h in &g.hyps {
        let Term::Forall(j, Carrier::Int, mut_body) = &h.term else {
            continue;
        };
        if outer.contains(&j.id) {
            continue;
        }
        let mut body = mut_body.as_ref();
        let mut pre = Vec::new();
        while let Term::Infix(Op::Imp, a, b) = body {
            if pre.len() == 6 {
                break;
            }
            pre.push(a.as_ref());
            body = b;
        }
        let Term::Infix(Op::Eq, a, b) = body else {
            continue;
        };
        let cell = seq_get(s.clone(), at(start, j.var()));
        let expected = digit(value, j.var());
        if !((**a == cell && **b == expected) || (**b == cell && **a == expected)) {
            continue;
        }
        let mut fuel = 2048;
        for n in 0..count {
            for p in &pre {
                let v = instance(p, &[(j.id, &int(n))], &outer, 0, &mut fuel)?.ok_or(NO)?;
                require(v, g, &mut conditions)?;
            }
        }
        return Ok(conj(conditions));
    }
    Err(NO.into())
}

pub(in crate::native_proof) fn matrices(
    goal: &Goal,
    defs: &DefinitionBodies,
) -> R<(Branches, Option<String>)> {
    if goal.binders.len() > 1024
        || goal.hyps.len() > 1024
        || !matches!(&goal.claim, Term::Infix(Op::Eq, _, _))
    {
        return Err(NO.into());
    }
    let Term::Infix(Op::Eq, left, right) = &goal.claim else {
        return Err(NO.into());
    };
    if ![left,right].iter().any(|x|matches!(x.as_ref(),Term::App(f,xs) if matches!(f.as_ref(),Term::SpecFn{..}) && xs.len()==3)) {
        return Err(NO.into());
    }
    let mut g = quantifiers::open_frames(goal)?;
    guards::simplify(&mut g);
    context::simplify(&mut g)?;
    let Term::Infix(Op::Eq, a, b) = &g.claim else {
        return Err(NO.into());
    };
    let conditions = [(a, b), (b, a)]
        .into_iter()
        .find_map(|(call, v)| {
            let Term::App(f, args) = call.as_ref() else {
                return None;
            };
            if !matches!(f.as_ref(), Term::SpecFn { .. }) {
                return None;
            }
            theorem(&g, f, args, v, defs).ok()
        })
        .ok_or(NO)?;
    g.claim = conditions;
    case(&g, defs)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native_proof::{kernel, search};
    use ukehi::term::{and, imp, seq_len};
    use ukehi::{GoalBinder, Hyp};
    const SOURCE: &str = r#"
spec fn gather(s: Seq<u8>, at: int, n: int) -> u64
    requires 0 <= at && 0 <= n <= 8 && at+n <= s.len()
    decreases n
{
    if n == 0 { 0 } else {
        let last = n-1;
        gather(s,at,last) | ((s[at+last] as u64) <<% ((last*8) as u32))
    }
}
"#;
    fn table(src: &str) -> DefinitionBodies {
        let p = makoto_front::check_package(
            &[
                ("src/main.mkt", b"fn main() {}"),
                ("src/main.spec.mkt", src.as_bytes()),
            ],
            &makoto_front::Options {
                package: "words".into(),
                granted: None,
            },
        )
        .unwrap();
        DefinitionBodies::from_program(&p.program).unwrap()
    }
    fn test_goal(step: i128) -> Goal {
        let s = Bv::new("bytes");
        let offset = Bv::new("at");
        let value = Bv::new("value");
        let j = Bv::new("byte");
        let x = Bv::new("byte");
        let wf = Term::Forall(
            x.clone(),
            Carrier::Int,
            Box::new(imp(
                le(int(0), x.var()),
                imp(
                    lt(x.var(), seq_len(s.var())),
                    and(
                        le(int(0), seq_get(s.var(), x.var())),
                        le(seq_get(s.var(), x.var()), int(255)),
                    ),
                ),
            )),
        );
        let byte = infix(
            Op::Mod,
            infix(
                Op::Div,
                value.var(),
                app1("Makoto.pow2", infix(Op::Mul, j.var(), int(step))),
            ),
            int(256),
        );
        let cells = Term::Forall(
            j.clone(),
            Carrier::Int,
            Box::new(imp(
                and(le(int(0), j.var()), lt(j.var(), int(8))),
                eq(seq_get(s.var(), at(&offset.var(), j.var())), byte),
            )),
        );
        let fun = Term::SpecFn {
            module: "main".into(),
            name: "gather".into(),
        };
        Goal {
            binders: [
                (&s, Carrier::List(Box::new(Carrier::Int))),
                (&offset, Carrier::Int),
                (&value, Carrier::Int),
            ]
            .into_iter()
            .map(|(b, carrier)| GoalBinder {
                bv: b.clone(),
                carrier,
                source: String::new(),
            })
            .collect(),
            hyps: [
                wf,
                cells,
                le(int(0), offset.var()),
                le(at(&offset.var(), int(8)), seq_len(s.var())),
                le(int(0), value.var()),
                lt(value.var(), int(1_i128 << 64)),
            ]
            .into_iter()
            .map(|term| Hyp {
                term,
                origin: String::new(),
            })
            .collect(),
            claim: eq(apply(fun, vec![s.var(), offset.var(), int(8)]), value.var()),
        }
    }
    #[test]
    fn reassembly_checks_the_recurrence_all_digit_positions_and_domain() {
        for (src, step, good) in [
            (SOURCE.to_string(), 8, true),
            (SOURCE.to_string(), 7, false),
            (SOURCE.replace("at+last", "at+n"), 8, false),
            (SOURCE.replace("last*8", "last*7"), 8, false),
            (
                SOURCE.replace("at+n <= s.len()", "at+n <= s.len() && n < 8"),
                8,
                false,
            ),
        ] {
            let d = table(&src);
            let g = test_goal(step);
            let r = matrices(&g, &d);
            let good_proof = r.as_ref().is_ok_and(|(rows, _)| {
                rows.iter()
                    .all(|r| search::refute(r).is_some_and(|w| kernel::check(r, &w).unwrap()))
            });
            assert_eq!(good_proof, good, "{r:?}");
        }
    }
}
