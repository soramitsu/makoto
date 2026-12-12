//! Mutate one side of admission at a time. In particular, an emitted term
//! must not rely on the successful Core check to justify a second call.
use super::*;
use crate::{countdown::MAX_DEPTH, Countdowns};
use makoto_front::{check_linked_package_as, LanguageProfile, Options};

const CHAIN: &str = "
    struct Link { rank: u64, other: u64, next: Option<Box<Link>> }
        invariant |p| match p.next { Some(q) => q.rank < p.rank, None => true, }
    spec fn height(u: Option<Box<Link>>) -> int {
        match u { Some(t) => t.rank + 1, None => 0, }
    }
    spec fn walk(total: int, chain: Option<Box<Link>>) -> int decreases height(chain) {
        match chain { None => total, Some(piece) => walk(total, piece.next), }
    }
    fn main() {}";

fn program(text: &str) -> Program {
    check_linked_package_as(
        LanguageProfile::V0_2,
        &[("src/main.mkt", text.as_bytes())],
        &Options::default(),
        &[],
    )
    .unwrap()
    .program
}

fn walk(p: &Program) -> &SpecFn {
    p.spec_fns.iter().find(|f| f.name.name == "walk").unwrap()
}

#[test]
fn rank_and_both_sides_of_the_invariant_must_project_the_same_field() {
    let admitted = |text: &str| {
        let p = program(text);
        Countdowns::from_program(&p)
            .unwrap()
            .contains("main", "walk")
    };
    assert!(admitted(CHAIN));
    // Both fields are u64. Changing all three projections is consistent,
    // whereas changing only one no longer proves descent for this measure.
    assert!(admitted(&CHAIN.replace(".rank", ".other")));
    for field in ["t.rank", "q.rank", "p.rank"] {
        assert!(
            !admitted(&CHAIN.replace(field, &field.replace("rank", "other"))),
            "{field}"
        );
    }
}

#[test]
fn core_accumulator_cannot_hide_a_second_call() {
    let p = program(CHAIN);
    let mut f = walk(&p).clone();
    assert!(source(&p, &f).is_some());
    let K::Match(_, arms) = &mut f.body.kind else {
        panic!()
    };
    let nested = arms[1].body.clone();
    let K::Call(_, args) = &mut arms[1].body.kind else {
        panic!()
    };
    args[0] = nested;
    assert!(source(&p, &f).is_none());
}

fn rejects(change: impl FnOnce(&mut Definition, &SpecFn)) {
    let p = program(CHAIN);
    let f = walk(&p);
    let mut def = definition(&p, f).unwrap();
    assert!(recognize(&p, f, &def).unwrap().is_some());
    change(&mut def, f);
    assert!(recognize(&p, f, &def).unwrap().is_none());
}

#[test]
fn emitted_call_count_includes_the_domain_default_and_accumulator() {
    for location in ["domain", "default", "accumulator"] {
        rejects(|def, f| {
            let recursive = app(
                named(f),
                def.params.iter().map(|(v, _, _)| v.var()).collect(),
            );
            let Term::CDite(_, _, guard, body, default) = &mut def.body else {
                panic!()
            };
            match location {
                // All three changes preserve the inspected decreasing edge.
                "domain" => **guard = infix(Op::And, eq(recursive, int(0)), *guard.clone()),
                "default" => **default = recursive,
                "accumulator" => {
                    let Term::Let(_, _, _, arms) = body.as_mut() else {
                        panic!()
                    };
                    let Term::Match(_, arms) = arms.as_mut() else {
                        panic!()
                    };
                    let Term::App(_, args) = &mut arms[1].1 else {
                        panic!()
                    };
                    args[0] = recursive;
                }
                _ => unreachable!(),
            }
        });
    }
}

#[test]
fn lower_bound_must_be_a_conjunct_about_the_reached_node() {
    for wrong_node in [false, true] {
        rejects(|def, _| {
            let Term::CDite(_, _, domain, _, _) = &mut def.body else {
                panic!()
            };
            let Term::Forall(w, ty, implication) = domain.as_mut() else {
                panic!()
            };
            let Term::Infix(Op::Imp, _, facts) = implication.as_mut() else {
                panic!()
            };
            let Term::Infix(Op::And, ordinary, _) = facts.as_mut() else {
                panic!()
            };
            **ordinary = if wrong_node {
                // Same spelling, different identity. Only the fresh node is bounded.
                let other = Bv::new(w.spelling());
                let bound = le(int(0), proj(&other, "f_rank"));
                Term::Exists(other, ty.clone(), Box::new(bound))
            } else {
                infix(Op::Imp, Term::False, *ordinary.clone())
            };
        });
    }
}

#[test]
fn shadowed_match_binder_cannot_stand_for_the_history() {
    rejects(|def, _| {
        let Term::CDite(_, _, _, body, _) = &mut def.body else {
            panic!()
        };
        let Term::Let(m, _, _, arms) = body.as_mut() else {
            panic!()
        };
        let Term::Match(v, _) = arms.as_mut() else {
            panic!()
        };
        // Keep both occurrences aligned, but reuse the history binder.
        m.id = def.params[1].0.id;
        **v = m.var();
    });
}

#[test]
fn the_strict_edge_compares_the_child_to_its_parent() {
    rejects(|def, _| {
        let Term::CDite(_, _, domain, _, _) = &mut def.body else {
            panic!()
        };
        let Term::Forall(_, _, implication) = domain.as_mut() else {
            panic!()
        };
        let Term::Infix(Op::Imp, _, facts) = implication.as_mut() else {
            panic!()
        };
        let Term::Infix(Op::And, _, invariant) = facts.as_mut() else {
            panic!()
        };
        let Term::Match(_, arms) = invariant.as_mut() else {
            panic!()
        };
        let Term::Infix(Op::Lt, child, parent) = &mut arms[0].1 else {
            panic!()
        };
        std::mem::swap(child, parent);
    });
}

#[test]
fn a_truncated_walk_never_certifies_a_unique_recursive_call() {
    rejects(|def, _| {
        let Term::CDite(_, _, _, _, default) = &mut def.body else {
            panic!()
        };
        // The one valid call precedes this final subtree in traversal order.
        **default = Term::Let(
            Bv::new("extra"),
            Carrier::List(Box::new(Carrier::Int)),
            Box::new(Term::ListLit(Carrier::Int, vec![int(0); MAX_NODES])),
            default.clone(),
        );
    });
    let name = QName::new("main", "walk");
    let mut budget = Budget { left: 1 };
    assert_eq!(
        calls(&Term::True, Some(&name), &mut budget, MAX_DEPTH),
        Some(0)
    );
    let mut budget = Budget { left: 1 };
    assert_eq!(
        calls(&Term::True, Some(&name), &mut budget, MAX_DEPTH + 1),
        None
    );
}

#[test]
fn the_helper_and_natural_embedding_must_match_the_core_measure() {
    let p = program(CHAIN);
    let f = walk(&p);
    let (helper, tail, depth) = source(&p, f).unwrap();
    let def = definition(&p, f).unwrap();
    let mut rank = definition(&p, helper).unwrap();
    let mut parts = termination_components(&p, f, &def).unwrap();
    let accepts = |r: &Definition, c: &[Term]| {
        emitted(f, &def, helper, r, c, tail.clone(), depth.clone()).is_some()
    };
    assert!(accepts(&rank, &parts));
    let Term::Match(_, arms) = &mut rank.body else {
        panic!()
    };
    arms[1].1 = int(-1);
    assert!(!accepts(&rank, &parts));
    let Term::Proj(sum, _) = &mut parts[0] else {
        panic!()
    };
    let Term::Infix(_, _, shift) = sum.as_mut() else {
        panic!()
    };
    **shift = int(0);
    assert!(!accepts(&definition(&p, helper).unwrap(), &parts));
}

#[test]
fn a_different_spec_call_cannot_be_introduced_in_the_guard_or_default() {
    for in_guard in [true, false] {
        rejects(|def, _| {
            let other = Term::SpecFn {
                module: "main".into(),
                name: "height".into(),
            };
            let call = app(other, vec![def.params[1].0.var()]);
            let Term::CDite(_, _, domain, _, fallback) = &mut def.body else {
                panic!()
            };
            if in_guard {
                **domain = infix(Op::And, eq(call, int(0)), *domain.clone());
            } else {
                **fallback = call;
            }
        });
    }
}
