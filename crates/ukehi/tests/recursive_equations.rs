//! Check the verifier's one-layer equations against an independent executable
//! model of a guarded recursive declaration, including its off-domain default.
mod common;
use makoto_core::Ty;
use makoto_validate::build::*;
use std::collections::BTreeMap;
use ukehi::term::{app, eq, infix, int, Bid, Bv, Carrier, Op, Term};
use ukehi::{DefinitionBodies, Goal, GoalBinder};

fn table(base: i128) -> DefinitionBodies {
    let mut p = ProgramBuilder::new("rec");
    let id = p.reserve_spec_fn();
    let mut f = SpecFnBuilder::new("test", "f", Ty::MathInt);
    let v = f.param("n", Ty::MathInt);
    let n = f.var(v);
    f.requires(s_ge(n.clone(), s_int(0)));
    f.decreases(n.clone());
    let body = s_if(
        s_eq(n.clone(), s_int(0)),
        s_int(base),
        s_add(s_int(1), s_call(id, vec![s_sub(n, s_int(1))], Ty::MathInt)),
    );
    p.define_spec_fn(id, f.finish(Some(id), body));
    DefinitionBodies::from_program(&common::finish(p)).unwrap()
}
fn call(n: Term) -> Term {
    app(
        Term::SpecFn {
            module: "test".into(),
            name: "f".into(),
        },
        vec![n],
    )
}
fn binder(bv: Bv) -> GoalBinder {
    GoalBinder {
        bv,
        carrier: Carrier::Int,
        source: "input".into(),
    }
}
fn model(base: i128, n: i128) -> i128 {
    if n < 0 {
        0
    } else {
        n + base
    }
}
fn eval(t: &Term, env: &BTreeMap<Bid, i128>) -> i128 {
    match t {
        Term::Int(x) | Term::Nat(x) => x.try_into().unwrap(),
        // The only lists in these fixtures are vectors of zeroes. Their
        // lengths form an exact independent model for every observed operation.
        Term::ListLit(_, xs) => xs.len() as i128,
        Term::App(f, xs) => match (&**f, xs.as_slice()) {
            (Term::Const("Makoto.Seq.len"), [s]) => eval(s, env),
            (Term::Const("Makoto.Seq.update"), [s, _, _]) => eval(s, env),
            (Term::Const("List.replicate"), [n, _]) => eval(n, env),
            (Term::SpecFn { module, name }, [n]) if module == "test" && name == "g" => {
                if eval(n, env) < 0 {
                    0
                } else {
                    3
                }
            }
            _ => panic!("unmodeled application {t:?}"),
        },
        Term::Var(id) => env[id],
        Term::True => 1,
        Term::False => 0,
        Term::Not(x) => i128::from(eval(x, env) == 0),
        Term::Infix(op, a, b) => {
            let (a, b) = (eval(a, env), eval(b, env));
            match op {
                Op::Eq | Op::Iff => (a == b).into(),
                Op::Ne => (a != b).into(),
                Op::Le => (a <= b).into(),
                Op::Ge => (a >= b).into(),
                Op::Lt => (a < b).into(),
                Op::Gt => (a > b).into(),
                Op::And => ((a != 0) && (b != 0)).into(),
                Op::Or => ((a != 0) || (b != 0)).into(),
                Op::Imp => ((a == 0) || (b != 0)).into(),
                Op::Add => a + b,
                Op::Sub => a - b,
                _ => panic!("unmodeled operator {op:?}"),
            }
        }
        t => panic!("unmodeled term {t:?}"),
    }
}

#[test]
fn every_one_layer_fact_holds_in_the_original_model_and_false_claims_have_countermodels() {
    for base in [9, 13] {
        let defs = table(base);
        let n = Bv::new("n");
        for rhs in [0, 9, 13, 55] {
            let goal = Goal {
                binders: vec![binder(n.clone())],
                hyps: vec![],
                claim: eq(call(n.var()), int(rhs)),
            };
            let out = defs.recursive_equations(&goal).unwrap();
            // f(n) and f(n-1) only: the generated application f(n-1) is
            // abstract, and does not trigger another layer or a typing axiom.
            assert_eq!(out.binders.len(), 3);
            let mut refuted = false;
            for i in -7..=9 {
                let env = BTreeMap::from([
                    (n.id, i),
                    (out.binders[1].bv.id, model(base, i)),
                    (out.binders[2].bv.id, model(base, i - 1)),
                ]);
                assert!(out.hyps.iter().all(|h| eval(&h.term, &env) != 0));
                if model(base, i) != rhs {
                    assert_eq!(eval(&out.claim, &env), 0);
                    refuted = true;
                }
                if i == 0 && rhs == base || i < 0 && rhs == 0 {
                    assert_ne!(eval(&out.claim, &env), 0);
                }
            }
            assert!(refuted);
        }
    }
}

#[test]
fn identical_residual_calls_share_results_and_locally_bound_calls_stay_scoped() {
    let defs = table(5);
    let n = Bv::new("n");
    let step = infix(Op::Add, int(1), call(infix(Op::Sub, n.var(), int(1))));
    let goal = Goal {
        binders: vec![binder(n.clone())],
        hyps: vec![],
        claim: eq(call(n.var()), step),
    };
    let out = defs.recursive_equations(&goal).unwrap();
    assert_eq!(out.binders.len(), 4);
    for i in -2..=3 {
        let env = BTreeMap::from([
            (n.id, i),
            (out.binders[1].bv.id, model(5, i)),
            (out.binders[2].bv.id, model(5, i - 1)),
            (out.binders[3].bv.id, model(5, i - 2)),
        ]);
        assert!(out.hyps.iter().all(|h| eval(&h.term, &env) != 0));
        assert_eq!(eval(&out.claim, &env) != 0, i > 0);
    }
    let local = Bv::new("n");
    let goal = Goal {
        binders: vec![binder(n)],
        hyps: vec![],
        claim: Term::Forall(
            local.clone(),
            Carrier::Int,
            Box::new(eq(call(local.var()), int(5))),
        ),
    };
    assert!(defs.recursive_equations(&goal).is_err());
}

// Both the valid step and the mutated one strictly decrease. Only the former
// preserves the domain on every reachable recursive edge.
fn arrays(delta: i128, bad_base: bool) -> DefinitionBodies {
    use makoto_core::IntTy;
    let ty = Ty::Array(Box::new(Ty::Int(IntTy::U8)), 3);
    let mut p = ProgramBuilder::new("arrays");
    let other = p.reserve_spec_fn();
    let mut g = SpecFnBuilder::new("test", "g", ty.clone());
    let v = g.param("n", Ty::MathInt);
    let n = g.var(v);
    g.requires(s_ge(n.clone(), s_int(0)));
    g.decreases(n.clone());
    let body = s_if(
        s_eq(n.clone(), s_int(0)),
        s_int_array(IntTy::U8, &[0, 0, 0]),
        s_call(other, vec![s_sub(n, s_int(1))], ty.clone()),
    );
    p.define_spec_fn(other, g.finish(Some(other), body));
    let id = p.reserve_spec_fn();
    let mut f = SpecFnBuilder::new("test", "f", ty.clone());
    let v = f.param("n", Ty::MathInt);
    let n = f.var(v);
    f.requires(s_ge(n.clone(), s_int(0)));
    f.decreases(n.clone());
    let base = if bad_base {
        s_call(other, vec![s_int(-1)], ty.clone())
    } else {
        s_int_array(IntTy::U8, &[0, 0, 0])
    };
    let body = s_if(
        s_eq(n.clone(), s_int(0)),
        base,
        s_update(
            s_call(id, vec![s_sub(n, s_int(delta))], ty),
            s_int(0),
            s_mint(0, IntTy::U8),
        ),
    );
    p.define_spec_fn(id, f.finish(Some(id), body));
    DefinitionBodies::from_program(&common::finish(p)).unwrap()
}

fn counterexample(goal: &Goal, bindings: &[i128]) -> bool {
    assert_eq!(goal.binders.len(), bindings.len());
    let env = goal
        .binders
        .iter()
        .map(|b| b.bv.id)
        .zip(bindings.iter().copied())
        .collect();
    goal.hyps.iter().all(|h| eval(&h.term, &env) != 0) && eval(&goal.claim, &env) == 0
}

#[test]
fn induction_replays_both_paths_without_borrowing_caller_facts_or_out_of_domain_ihs() {
    use ukehi::term::seq_len;
    let n = Bv::new("n");
    for (delta, bad_base) in [(1, false), (2, false), (1, true)] {
        let defs = arrays(delta, bad_base);
        let goal = Goal {
            binders: vec![binder(n.clone())],
            hyps: vec![],
            claim: eq(seq_len(call(n.var())), int(3)),
        };
        let leaves = defs.recursive_induction_goals(&goal).unwrap();
        let [base, step, caller] = leaves.as_slice() else {
            panic!("missing induction cases")
        };
        assert_eq!(
            base.hyps
                .iter()
                .filter(|h| h.origin.contains("induction hypothesis"))
                .count(),
            0
        );
        assert_eq!(
            step.hyps
                .iter()
                .filter(|h| h.origin.contains("induction hypothesis"))
                .count(),
            1
        );
        assert_eq!(counterexample(base, &[0, 0]), bad_base);
        assert_eq!(counterexample(step, &[1, 0, 0]), delta == 2);
        assert!(counterexample(caller, &[-1, 0]));
        // Setting false as a hypothesis makes the caller trivial, but must
        // not mask a false universal induction step.
        let mut absurd = goal.clone();
        absurd.hyps.push(ukehi::Hyp {
            term: Term::False,
            origin: "caller only".into(),
        });
        let with_false = defs.recursive_induction_goals(&absurd).unwrap();
        assert_eq!(counterexample(&with_false[1], &[1, 0, 0]), delta == 2);
        if delta == 1 && !bad_base {
            for i in -3..=5 {
                for smaller_len in 0..=4 {
                    for result_len in 0..=4 {
                        assert!(!counterexample(step, &[i, smaller_len, result_len]));
                    }
                }
            }
        }
    }
}

#[test]
fn element_induction_requires_a_separate_smaller_domain_proof_and_never_splits_a_local_guard() {
    use ukehi::term::seq_get;
    let n = Bv::new("n");
    let i = Bv::new("n");
    let claim = Term::Forall(
        i.clone(),
        Carrier::Int,
        Box::new(Term::Ite(
            Box::new(eq(i.var(), int(0))),
            Box::new(infix(Op::Le, int(0), seq_get(call(n.var()), i.var()))),
            Box::new(Term::True),
        )),
    );
    let goal = Goal {
        binders: vec![binder(n)],
        hyps: vec![],
        claim,
    };
    for delta in [1, 2] {
        let leaves = arrays(delta, false)
            .recursive_induction_goals(&goal)
            .unwrap();
        // This obligation has only the function's arbitrary formal argument.
        let domain = leaves
            .iter()
            .find(|g| g.binders.len() == 1 && matches!(g.claim, Term::Infix(Op::Ge | Op::Le, _, _)))
            .unwrap();
        assert!(domain
            .hyps
            .iter()
            .all(|h| !h.origin.contains("induction hypothesis")));
        assert_eq!(counterexample(domain, &[1]), delta == 2);
        for g in leaves {
            assert!(!g
                .hyps
                .iter()
                .any(|h| h.origin == "recursive caller conditional"));
        }
    }
}

#[test]
fn a_previously_checked_recursive_function_still_needs_its_own_domain_in_a_different_step() {
    use ukehi::term::{le, seq_get, seq_len};
    let n = Bv::new("n");
    let i = Bv::new("i");
    let a = call(n.var());
    let goal = Goal {
        binders: vec![binder(n)],
        hyps: vec![],
        claim: infix(
            Op::And,
            eq(seq_len(a.clone()), int(3)),
            Term::Forall(
                i.clone(),
                Carrier::Int,
                Box::new(le(int(0), seq_get(a, i.var()))),
            ),
        ),
    };
    let bad = arrays(1, true);
    // The call g(-1) at the base of f cannot inherit g's in-domain
    // theorem. Even after establishing g by induction, this independently
    // replayed domain check has the concrete counterexample n=0.
    let leaves = bad.recursive_induction_goals(&goal).unwrap();
    let false_domain = infix(Op::Ge, int(-1), int(0));
    let candidates = leaves
        .iter()
        .filter(|g| g.claim == false_domain || g.claim == Term::False)
        .collect::<Vec<_>>();
    assert!(!candidates.is_empty());
    assert!(candidates
        .iter()
        .any(|g| counterexample(g, &vec![0; g.binders.len()])));
}

#[test]
fn a_nonrecursive_array_supplier_must_prove_its_length_on_arbitrary_inputs() {
    use makoto_core::IntTy;
    use ukehi::term::{le, seq_get, seq_len};
    let ty = Ty::Array(Box::new(Ty::Int(IntTy::U8)), 3);
    let mut p = ProgramBuilder::new("supplier");
    let id = p.reserve_spec_fn();
    let mut f = SpecFnBuilder::new("test", "f", ty.clone());
    let arg = f.param("a", ty);
    let body = f.var(arg);
    p.define_spec_fn(id, f.finish(None, body));
    let defs = DefinitionBodies::from_program(&common::finish(p)).unwrap();
    let list = Bv::new("list");
    let g = Goal {
        binders: vec![GoalBinder {
            bv: list.clone(),
            carrier: Carrier::List(Box::new(Carrier::Int)),
            source: "caller".into(),
        }],
        hyps: vec![ukehi::Hyp {
            term: Term::False,
            origin: "caller only".into(),
        }],
        claim: infix(
            Op::And,
            eq(seq_len(call(list.var())), int(3)),
            le(int(0), seq_get(call(list.var()), int(0))),
        ),
    };
    let leaves = defs.recursive_induction_goals(&g).unwrap();
    let step = &leaves[0];
    assert!(step
        .hyps
        .iter()
        .all(|h| h.origin == "canonical declaration domain"));
    assert_eq!(step.binders.len(), 1);
    // An arbitrary Lean List may be empty despite the Core parameter's
    // fixed-size array type. The theorem's first conjunct then fails.
    let Term::Infix(Op::And, length, _) = &step.claim else {
        panic!("missing full supplier property")
    };
    let env = BTreeMap::from([(step.binders[0].bv.id, 0)]);
    assert_eq!(eval(length, &env), 0);
}

#[test]
fn argument_congruence_keeps_the_equality_guard_for_distinct_symbolic_calls() {
    let defs = table(4);
    let (x, y) = (Bv::new("x"), Bv::new("y"));
    let goal = Goal {
        binders: vec![binder(x.clone()), binder(y.clone())],
        hyps: vec![],
        claim: eq(call(x.var()), call(y.var())),
    };
    let out = defs.recursive_equations(&goal).unwrap();
    assert!(out
        .hyps
        .iter()
        .any(|h| h.origin == "congruence of observed recursive applications"));
    assert_eq!(out.binders.len(), 6);
    for a in -2..=2 {
        for b in -2..=2 {
            let values = [
                a,
                b,
                model(4, a),
                model(4, b),
                model(4, a - 1),
                model(4, b - 1),
            ];
            let env = out.binders.iter().map(|v| v.bv.id).zip(values).collect();
            assert!(out.hyps.iter().all(|h| eval(&h.term, &env) != 0));
            assert_eq!(eval(&out.claim, &env) != 0, model(4, a) == model(4, b));
        }
    }
}

#[test]
fn outer_predicate_preserves_nested_function_identity_and_argument_order() {
    let mut program = ProgramBuilder::new("outer");
    let mut read = SpecFnBuilder::new("test", "read", Ty::MathInt);
    let a = read.param("offset", Ty::MathInt);
    let b = read.param("value", Ty::MathInt);
    let arithmetic = s_sub(read.var(a), read.var(b));
    let read_id = program.add_spec_fn(read.finish(None, arithmetic));
    let mut valid = SpecFnBuilder::new("test", "valid", Ty::Bool);
    let x = valid.param("x", Ty::MathInt);
    let y = valid.param("y", Ty::MathInt);
    let inner = s_call(read_id, vec![valid.var(y), valid.var(x)], Ty::MathInt);
    program.add_spec_fn(valid.finish(None, s_eq(inner, s_int(1))));
    let table = DefinitionBodies::from_program(&common::finish(program)).unwrap();
    let apply = |name: &str, xs| {
        app(
            Term::SpecFn {
                module: "test".into(),
                name: name.into(),
            },
            xs,
        )
    };
    let (x, y) = (Bv::new("x"), Bv::new("x"));
    let swapped = apply("read", vec![y.var(), x.var()]);
    let mut g = Goal {
        binders: vec![binder(x.clone()), binder(y.clone())],
        hyps: vec![ukehi::Hyp {
            term: eq(x.var(), int(4)),
            origin: "test".into(),
        }],
        claim: apply("valid", vec![x.var(), y.var()]),
    };
    let out = table.outer_predicate(&g).unwrap();
    assert_eq!(out.claim, eq(swapped, int(1)));
    assert_ne!(out.claim, eq(apply("read", vec![x.var(), y.var()]), int(1)));
    assert_eq!(out.hyps[0].term, g.hyps[0].term);
    g.claim = apply("read", vec![x.var(), y.var()]);
    assert!(table.outer_predicate(&g).is_none());
    g.claim = apply("valid", vec![x.var(), Bv::new("x").var()]);
    assert!(table.outer_predicate(&g).is_none());
}
