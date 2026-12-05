//! Check native rewriting against independently constructed expected syntax and
//! the shared Defs printer, including calls outside a nonrecursive requires.
mod common;
use makoto_core::Ty;
use makoto_validate::build::*;
use ukehi::term::{app, eq, infix, int, Bv, Carrier, Op, Term};
use ukehi::{DefinitionBodies, Goal};

fn call(name: &str, args: Vec<Term>) -> Term {
    app(
        Term::SpecFn {
            module: "model".into(),
            name: name.into(),
        },
        args,
    )
}

fn goal(claim: Term) -> Goal {
    Goal {
        binders: Vec::new(),
        hyps: Vec::new(),
        claim,
    }
}

#[test]
fn shared_bodies_expand_at_calls_and_keep_caller_scope() {
    let mut pb = ProgramBuilder::new("unfold");
    let mut f = SpecFnBuilder::new("model", "difference", Ty::MathInt);
    let x = f.param("x", Ty::MathInt);
    let y = f.param("y", Ty::MathInt);
    f.requires(s_gt(f.var(x), s_int(0)));
    let diff = s_sub(f.var(x), f.var(y));
    let difference = pb.add_spec_fn(f.finish(None, diff));
    let mut g = SpecFnBuilder::new("model", "negative", Ty::Bool);
    let a = g.param("a", Ty::MathInt);
    let b = g.param("b", Ty::MathInt);
    let lt = s_lt(
        s_call(difference, vec![g.var(b), g.var(a)], Ty::MathInt),
        s_int(0),
    );
    pb.add_spec_fn(g.finish(None, lt));
    let p = common::finish(pb);
    let generated = ukehi::emit(&p, &ukehi::enumerate(&p).unwrap()).unwrap();
    assert!(generated
        .defs
        .contains("def m_model.sf_difference (x0_x : Int) (x0_y : Int) : Int :=\n  x0_x - x0_y"));
    let table = DefinitionBodies::from_program(&p).unwrap();
    let lhs = call("difference", vec![int(-2), int(5)]);
    let expected = eq(infix(Op::Sub, int(-2), int(5)), int(-7));
    assert_eq!(
        table.unfold(&goal(eq(lhs, int(-7)))).unwrap().claim,
        expected
    );

    let x = Bv::new("x0_x");
    let y = Bv::new("x0_x");
    let wrap = |t| {
        Term::Forall(
            x.clone(),
            Carrier::Int,
            Box::new(Term::Forall(y.clone(), Carrier::Int, Box::new(t))),
        )
    };
    let nested = call("negative", vec![x.var(), y.var()]);
    let expected = infix(Op::Lt, infix(Op::Sub, y.var(), x.var()), int(0));
    assert_eq!(
        table.unfold(&goal(wrap(nested))).unwrap().claim,
        wrap(expected)
    );
    assert!(table
        .unfold(&goal(call("difference", vec![int(42)])))
        .is_err());
}

#[test]
fn recursion_stays_opaque_and_universal_instances_have_distinct_scopes() {
    let invoke = |module: &str, name: &str| {
        app(
            Term::SpecFn {
                module: module.into(),
                name: name.into(),
            },
            vec![Term::ListLit(Carrier::Int, vec![])],
        )
    };
    let recursive = goal(invoke("ledger", "sum"));
    let table = DefinitionBodies::from_program(&common::ledger_sum()).unwrap();
    assert_eq!(table.unfold(&recursive).unwrap(), recursive);
    let call = invoke("search", "sorted");
    let table = DefinitionBodies::from_program(&common::search_sorted()).unwrap();
    let out = table
        .unfold(&goal(infix(Op::Iff, call.clone(), call)))
        .unwrap();
    let Term::Infix(Op::Iff, a, b) = out.claim else {
        panic!("expected equivalence")
    };
    let (Term::Forall(x, _, lhs), Term::Forall(y, _, rhs)) = (*a, *b) else {
        panic!("expected independent quantifiers");
    };
    assert_ne!(x.id, y.id);
    let wrap = |bv, body| Term::Forall(bv, Carrier::Int, body);
    let mut printer = ukehi::term::Printer::new();
    printer.term(&wrap(x, lhs)).unwrap();
    printer.term(&wrap(y, rhs)).unwrap();
}

#[test]
fn exponential_substitution_exhausts_a_deterministic_budget() {
    let mut pb = ProgramBuilder::new("unfold");
    let mut f = SpecFnBuilder::new("model", "sum", Ty::MathInt);
    let x = f.param("x", Ty::MathInt);
    let body = s_add(f.var(x), f.var(x));
    pb.add_spec_fn(f.finish(None, body));
    let table = DefinitionBodies::from_program(&common::finish(pb)).unwrap();
    let mut term = int(1);
    for _ in 0..18 {
        term = call("sum", vec![term]);
    }
    let input = goal(eq(term, int(0)));
    assert_eq!(
        table.unfold(&input).unwrap_err(),
        "native proof limit: specification unfolding"
    );
}

#[test]
fn shallow_instances_keep_nested_calls_and_freshen_both_kinds_of_local_binder() {
    let mut p = ProgramBuilder::new("shallow");
    let mut inner = SpecFnBuilder::new("model", "positive", Ty::Bool);
    let n = inner.param("n", Ty::MathInt);
    let predicate = s_gt(inner.var(n), s_int(0));
    let inner_id = p.add_spec_fn(inner.finish(None, predicate));
    let mut f = SpecFnBuilder::new("model", "option_test", Ty::Bool);
    let word = Ty::Int(makoto_core::IntTy::U8);
    let o = f.param("o", Ty::Option(Box::new(word.clone())));
    let x = f.binder("x", word);
    let y = f.binder("x", Ty::MathInt);
    let body = s_match(
        f.var(o),
        vec![
            (
                makoto_core::SpecPattern::Some(Some(x.clone())),
                s_exists(
                    vec![y.clone()],
                    s_and(
                        s_eq(s_lift(s_bound(&x)), s_bound(&y)),
                        s_call(inner_id, vec![s_bound(&y)], Ty::Bool),
                    ),
                ),
            ),
            (makoto_core::SpecPattern::None, s_eq(s_int(0), s_int(1))),
        ],
    );
    p.add_spec_fn(f.finish(None, body));
    let defs = DefinitionBodies::from_program(&common::finish(p)).unwrap();
    let arg = Bv::new("x");
    let outer = call("option_test", vec![arg.var()]);
    let run = || {
        let term = defs.unfold_head(&outer).unwrap().unwrap();
        let mut printer = ukehi::term::Printer::new();
        printer.open(&arg);
        printer.term(&term).unwrap();
        let rendered = printer.finish();
        assert!(rendered.contains("sf_positive"), "{rendered}");
        let Term::Match(subject, arms) = term else {
            panic!("expected option match")
        };
        assert_eq!(*subject, arg.var());
        let (ukehi::term::Pat::Some(Some(x)), Term::Exists(y, _, body)) = &arms[0] else {
            panic!("expected fresh pattern and existential")
        };
        assert_ne!(x.id, y.id);
        assert_ne!(x.id, arg.id);
        assert_ne!(y.id, arg.id);
        let nested = call("positive", vec![y.var()]);
        assert_eq!(**body, ukehi::term::and(eq(x.var(), y.var()), nested));
        (x.id, y.id)
    };
    let a = run();
    let b = run();
    assert_ne!(a.0, b.0);
    assert_ne!(a.1, b.1);
}

#[test]
fn let_unfolding_keeps_outer_values_distinct_from_shadowing_names() {
    let mut p = ProgramBuilder::new("let_model");
    let mut f = SpecFnBuilder::new("model", "project", Ty::MathInt);
    let a = f.param("a", Ty::MathInt);
    let x = f.binder("a", Ty::MathInt);
    let y = f.binder("a", Ty::MathInt);
    let term = s_let(
        x.clone(),
        s_add(f.var(a), s_int(3)),
        s_let(
            y.clone(),
            s_sub(s_bound(&x), s_int(1)),
            s_sub(s_bound(&x), s_bound(&y)),
        ),
    );
    p.add_spec_fn(f.finish(None, term));
    let defs = DefinitionBodies::from_program(&common::finish(p)).unwrap();
    let a = Bv::new("a");
    let x = infix(Op::Add, a.var(), int(3));
    let y = infix(Op::Sub, x.clone(), int(1));
    assert_eq!(
        defs.unfold_head(&call("project", vec![a.var()])).unwrap(),
        Some(infix(Op::Sub, x, y))
    );
}
