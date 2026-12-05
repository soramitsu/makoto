//! Small printer-only fixtures for constructors and lexical scopes not present in the releases.
use super::{binder, carrier, term, terms};
use serde_json::{json, Value};
use std::fs;
use ukehi::term::{and, app, eq, goal_statement, infix, int, nat, Bv, Carrier, Op, Pat, Term};

type Fixture = (&'static str, Vec<(Bv, Carrier)>, Vec<Term>, Term);

fn applications() -> Fixture {
    let nested = Carrier::Option(Box::new(Carrier::List(Box::new(Carrier::Unit))));
    let explicit = app(
        Term::Const("@id"),
        vec![Term::Type(Carrier::Unit), Term::Unit],
    );
    let implicit = app(Term::Const("@id"), vec![Term::Hole, Term::Unit]);
    let value = Term::NoneLit(Carrier::List(Box::new(Carrier::Unit)));
    let typed = app(Term::Const("@id"), vec![Term::Type(nested), value.clone()]);
    let empty = app(app(Term::Const("id"), vec![]), vec![]);
    (
        "applications",
        vec![],
        vec![eq(explicit, implicit), eq(app(empty, vec![nat(5)]), nat(5))],
        eq(typed, value),
    )
}

fn conditions() -> Fixture {
    let proposition = Bv::new("c1");
    let outer = Bv::witness();
    let inner = Bv::witness();
    let condition = Term::Dite(
        inner.clone(),
        Box::new(proposition.var()),
        Box::new(eq(inner.var(), inner.var())),
        Box::new(eq(inner.var(), inner.var())),
    );
    let rhs = Term::CDite(
        Carrier::Prop,
        outer.clone(),
        Box::new(condition),
        Box::new(eq(outer.var(), outer.var())),
        Box::new(eq(outer.var(), outer.var())),
    );
    let list = Carrier::List(Box::new(Carrier::Bool));
    let ordinary = Term::CIte(
        list,
        Box::new(proposition.var()),
        Box::new(Term::ListLit(Carrier::Bool, vec![Term::BTrue])),
        Box::new(Term::ListLit(Carrier::Bool, vec![Term::BFalse])),
    );
    (
        "conditionals",
        vec![(proposition, Carrier::Prop)],
        vec![eq(ordinary.clone(), ordinary)],
        rhs,
    )
}

fn bindings() -> Fixture {
    let taken = Bv::new("m0");
    let occupied = Bv::new("z0");
    let outer = Bv::match_let();
    let value_binder = Bv::match_let();
    let inner = Bv::new("m0");
    let value = Term::Let(
        value_binder.clone(),
        Carrier::Int,
        Box::new(taken.var()),
        Box::new(value_binder.var()),
    );
    let right = Term::Exists(
        inner.clone(),
        Carrier::Int,
        Box::new(eq(inner.var(), outer.var())),
    );
    let formula = Term::Let(
        outer.clone(),
        Carrier::Int,
        Box::new(value),
        Box::new(and(eq(outer.var(), taken.var()), right)),
    );
    let shadow = Bv::new("m0");
    let premise = Term::Forall(
        shadow.clone(),
        Carrier::Int,
        Box::new(eq(shadow.var(), shadow.var())),
    );
    (
        "bindings",
        vec![(taken, Carrier::Int), (occupied, Carrier::Int)],
        vec![premise],
        formula,
    )
}

fn patterns() -> Fixture {
    let scrutinee = Bv::new("value");
    let outside = Bv::new("x");
    let bound = Bv::new("x");
    let conditional = Term::Ite(
        Box::new(Term::True),
        Box::new(scrutinee.var()),
        Box::new(Term::NoneLit(Carrier::Int)),
    );
    let binding_match = Term::Match(
        Box::new(conditional),
        vec![
            (
                Pat::Some(Some(bound.clone())),
                eq(bound.var(), outside.var()),
            ),
            (Pat::None, eq(outside.var(), outside.var())),
        ],
    );
    let ignored = Term::Match(
        Box::new(scrutinee.var()),
        vec![(Pat::Some(None), Term::True), (Pat::Wild, Term::False)],
    );
    let ctor = Term::Ctor {
        module: "printer".into(),
        ty: "Choice".into(),
        variant: "On".into(),
    };
    let choices = Term::Match(
        Box::new(ctor),
        vec![
            (
                Pat::Ctor {
                    module: "printer".into(),
                    ty: "Choice".into(),
                    variant: "On".into(),
                },
                ignored,
            ),
            (Pat::Wild, Term::False),
        ],
    );
    (
        "patterns",
        vec![
            (scrutinee, Carrier::Option(Box::new(Carrier::Int))),
            (outside, Carrier::Int),
        ],
        vec![],
        and(binding_match, choices),
    )
}

fn structures() -> Fixture {
    let marker = Carrier::Named {
        module: "printer".into(),
        name: "Marker".into(),
    };
    let row = Carrier::Named {
        module: "printer".into(),
        name: "Row".into(),
    };
    let outer = Carrier::Named {
        module: "printer".into(),
        name: "Outer".into(),
    };
    let x = Bv::new("x");
    let row_value = Term::StructLit(
        row,
        vec![
            ("f_number".into(), int(-5)),
            ("f_marker".into(), Term::StructLit(marker, vec![])),
        ],
    );
    let updated = Term::StructUpdate(Box::new(x.var()), "f_row".into(), Box::new(row_value));
    let read = |v| {
        Term::Proj(
            Box::new(Term::Proj(Box::new(v), "f_row".into())),
            "f_number".into(),
        )
    };
    let called = app(
        Term::SpecFn {
            module: "printer".into(),
            name: "copy".into(),
        },
        vec![x.var()],
    );
    (
        "structures",
        vec![(x.clone(), outer)],
        vec![eq(read(x.var()), read(called))],
        eq(read(updated), int(-5)),
    )
}

fn operators() -> Fixture {
    let x = Bv::new("x");
    let y = Bv::new("y");
    let arithmetic = [Op::Add, Op::Sub, Op::Mul, Op::Div, Op::Mod]
        .into_iter()
        .fold(Term::Neg(Box::new(x.var())), |v, op| infix(op, v, y.var()));
    let mut premises = vec![
        eq(arithmetic, x.var()),
        eq(Term::BNot(Box::new(Term::BFalse)), Term::BTrue),
    ];
    for op in [Op::Eq, Op::Ne, Op::Lt, Op::Le, Op::Gt, Op::Ge] {
        premises.push(infix(op, x.var(), y.var()));
    }
    let logical = [Op::And, Op::Or, Op::Imp, Op::Iff]
        .into_iter()
        .fold(Term::Not(Box::new(Term::False)), |v, op| {
            infix(op, v, Term::True)
        });
    (
        "operators",
        vec![(x, Carrier::Int), (y, Carrier::Int)],
        premises,
        logical,
    )
}

fn unbound() -> Vec<Fixture> {
    let b = Bv::new("absent");
    let proof = Bv::witness();
    vec![
        ("undeclared", vec![], vec![], b.var()),
        (
            "let_value",
            vec![],
            vec![],
            Term::Let(
                b.clone(),
                Carrier::Int,
                Box::new(b.var()),
                Box::new(b.var()),
            ),
        ),
        (
            "dite_condition",
            vec![],
            vec![],
            Term::Dite(
                proof.clone(),
                Box::new(proof.var()),
                Box::new(Term::True),
                Box::new(Term::False),
            ),
        ),
        (
            "cdite_condition",
            vec![],
            vec![],
            Term::CDite(
                Carrier::Prop,
                proof.clone(),
                Box::new(proof.var()),
                Box::new(Term::True),
                Box::new(Term::False),
            ),
        ),
        (
            "escaped_pattern",
            vec![],
            vec![],
            Term::Match(
                Box::new(Term::NoneLit(Carrier::Int)),
                vec![(Pat::Some(Some(b.clone())), b.var()), (Pat::Wild, b.var())],
            ),
        ),
        (
            "premise_scope",
            vec![],
            vec![Term::Exists(
                b.clone(),
                Carrier::Int,
                Box::new(eq(b.var(), b.var())),
            )],
            b.var(),
        ),
    ]
}

fn observation((name, ds, ps, claim): Fixture, success: bool) -> Value {
    let variables: Vec<_> = ds
        .iter()
        .map(|(b, k)| json!([binder(b), carrier(k)]))
        .collect();
    let mut raw = vec![
        json!(name),
        json!(variables),
        json!(terms(&ps)),
        term(&claim),
    ];
    let result = goal_statement(&ds, &ps, &claim);
    if success {
        let (statement, names) = result.expect("well-scoped control");
        raw.extend([json!(statement), json!(names)]);
    } else {
        result.expect_err("mis-scoped fixture accepted");
    }
    Value::Array(raw)
}

pub(super) fn export() {
    let goals: Vec<_> = [
        applications(),
        conditions(),
        bindings(),
        patterns(),
        structures(),
        operators(),
    ]
    .into_iter()
    .map(|f| observation(f, true))
    .collect();
    let unbound: Vec<_> = unbound()
        .into_iter()
        .map(|f| observation(f, false))
        .collect();
    let output = std::env::var_os("MAKOTO_AUDIT_TRACE").unwrap();
    let data = json!({"definitions":"","goals":goals,"unbound":unbound});
    fs::write(output, serde_json::to_vec(&data).unwrap()).unwrap();
}
