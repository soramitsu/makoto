//! Pick the option whose branch selected a joined return value. This only
//! orders search candidates. Replay always regenerates both constructors.
use std::collections::BTreeMap;
use ukehi::term::{Bid, Carrier, Op, Term};
use ukehi::Goal;

pub(in crate::native_proof) fn joined_option(g: &Goal) -> Option<Bid> {
    let Term::Match(scrutinee, _) = &g.claim else {
        return None;
    };
    let Term::Var(result) = scrutinee.as_ref() else {
        return None;
    };
    let mut polarities = BTreeMap::<Bid, u8>::new();
    for h in g.hyps.iter().rev().take(256) {
        let Term::Infix(Op::Imp, guard, lhs) = &h.term else {
            continue;
        };
        let Term::Infix(Op::Eq, a, b) = lhs.as_ref() else {
            continue;
        };
        if !matches!(a.as_ref(), Term::Var(i) if i==result)
            && !matches!(b.as_ref(),Term::Var(i) if i==result)
        {
            continue;
        }
        let Term::Infix(Op::Eq, l, r) = guard.as_ref() else {
            continue;
        };
        for (test, truth) in [(l, r), (r, l)] {
            let Some([Term::Var(id)]) = super::app(test, "Option.isSome") else {
                continue;
            };
            if *id == *result {
                continue;
            }
            let side = match truth.as_ref() {
                Term::BTrue => 1,
                Term::BFalse => 2,
                _ => continue,
            };
            let flags = polarities.entry(*id).or_default();
            *flags |= side;
            if *flags == 3
                && g.binders
                    .iter()
                    .any(|b| b.bv.id == *id && matches!(b.carrier, Carrier::Option(_)))
            {
                return Some(*id);
            }
        }
    }
    None
}
#[cfg(test)]
mod tests {
    use super::*;
    use ukehi::term::{app1, eq, imp, Bv, Pat};
    use ukehi::{GoalBinder, Hyp};
    #[test]
    fn paired_constructor_guards_on_the_exact_result_select_their_source() {
        let left = Bv::new("o");
        let right = Bv::new("o");
        let r = Bv::new("r");
        let premise = |o: &Bv, out: &Bv, v: bool| Hyp {
            term: imp(
                eq(
                    app1("Option.isSome", o.var()),
                    if v { Term::BTrue } else { Term::BFalse },
                ),
                eq(out.var(), Term::NoneLit(Carrier::Int)),
            ),
            origin: String::new(),
        };
        let mut g = Goal {
            binders: [&left, &right, &r]
                .into_iter()
                .map(|x| GoalBinder {
                    bv: x.clone(),
                    carrier: Carrier::Option(Box::new(Carrier::Int)),
                    source: "".into(),
                })
                .collect(),
            hyps: vec![
                premise(&left, &r, true),
                premise(&right, &r, false),
                premise(&left, &right, false),
            ],
            claim: Term::Match(Box::new(r.var()), vec![(Pat::Wild, Term::True)]),
        };
        assert_eq!(joined_option(&g), None);
        g.hyps.push(premise(&left, &r, false));
        assert_eq!(joined_option(&g), Some(left.id));
    }
    #[test]
    fn a_moved_guard_leaves_one_branch_free_to_return_a_wrong_payload() {
        let source = Bv::new("o");
        let result = Bv::new("o");
        let item = Bv::new("o");
        let guard = |tag| eq(app1("Option.isSome", source.var()), tag);
        let defs = ukehi::DefinitionBodies::default();
        for (tag, expected) in [(Term::BTrue, true), (Term::BFalse, false)] {
            let g = Goal {
                binders: [&source, &result]
                    .into_iter()
                    .map(|v| GoalBinder {
                        bv: v.clone(),
                        carrier: Carrier::Option(Box::new(Carrier::Int)),
                        source: String::new(),
                    })
                    .collect(),
                hyps: vec![
                    imp(
                        guard(tag),
                        eq(result.var(), app1("some", ukehi::term::int(1))),
                    ),
                    imp(
                        guard(Term::BFalse),
                        eq(result.var(), Term::NoneLit(Carrier::Int)),
                    ),
                ]
                .into_iter()
                .map(|term| Hyp {
                    term,
                    origin: String::new(),
                })
                .collect(),
                claim: Term::Match(
                    Box::new(result.var()),
                    vec![
                        (
                            Pat::Some(Some(item.clone())),
                            eq(item.var(), ukehi::term::int(1)),
                        ),
                        (Pat::None, Term::True),
                    ],
                ),
            };
            let proof = crate::native_proof::derivation::produce(&g, &defs);
            assert_eq!(proof.is_some(), expected);
            if let Some((steps, witnesses)) = proof {
                let rows =
                    crate::native_proof::derivation::replay(&g, &defs, &steps, witnesses.len())
                        .unwrap();
                assert_eq!(rows.len(), witnesses.len());
                assert!(rows
                    .iter()
                    .zip(&witnesses)
                    .all(|(r, w)| crate::native_proof::kernel::check(r, w).unwrap()));
            }
        }
    }
    #[test]
    fn a_preparation_step_preserves_established_guards_and_checks_their_polarity() {
        use crate::native_proof::{
            derivation::{replay, Step},
            kernel, search, Translation,
        };
        let x = Bv::new("number");
        let above = Bv::new("flag");
        let path = Bv::new("flag");
        let yes = |v: &Bv| eq(v.var(), Term::BTrue);
        let greater = ukehi::term::infix(Op::Gt, x.var(), ukehi::term::int(10));
        for (path_value, expected) in [(Term::BFalse, true), (Term::BTrue, false)] {
            let g = Goal {
                binders: [
                    (&x, Carrier::Int),
                    (&above, Carrier::Bool),
                    (&path, Carrier::Bool),
                ]
                .into_iter()
                .map(|(v, carrier)| GoalBinder {
                    bv: v.clone(),
                    carrier,
                    source: String::new(),
                })
                .collect(),
                hyps: [
                    eq(above.var(), app1("decide", greater.clone())),
                    imp(yes(&above), yes(&path)),
                    eq(path.var(), path_value),
                ]
                .into_iter()
                .map(|term| Hyp {
                    term,
                    origin: String::new(),
                })
                .collect(),
                claim: ukehi::term::le(x.var(), ukehi::term::int(10)),
            };
            let rows = replay(
                &g,
                &ukehi::DefinitionBodies::default(),
                &[Step::Guards, Step::By(Translation::Frames)],
                32,
            )
            .unwrap();
            assert_eq!(
                rows.iter()
                    .all(|r| search::refute(r).is_some_and(|w| kernel::check(r, &w).unwrap())),
                expected
            );
        }
    }
}
