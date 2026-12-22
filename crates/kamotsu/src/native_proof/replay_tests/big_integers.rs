//! [0.2] `makoto-linear/4-big-integers/1` (A3 §5). Supported contracts with false variants
//! that keep the original obligation open, evidence outside the identity, and a semantic
//! check of the preparation and of the lifted rows against an evaluator of its own.
use super::linear4::generate_02;
use super::semantics::{eval, holds, Random, Value};
use super::*;
use crate::native_proof::derivation::Step;
use crate::native_proof::linear4::{big_integers_with_values, prepare_big_integers};
use num_bigint::BigInt;
use ukehi::term::{app, app1, infix, int, Bv, Carrier, Op, Term};
use ukehi::{Goal, GoalBinder, Hyp};

fn power(bits: usize) -> BigInt {
    BigInt::from(1) << bits
}

/// `2^bits + n`.
fn near(bits: usize, n: i64) -> BigInt {
    power(bits) + n
}

fn copy(cert: &Certificate) -> Certificate {
    serde_json::from_slice(&cert.encode().unwrap()).unwrap()
}

/// The obligation of `test` with this class and number, such as `postcondition.1`.
fn obligation(g: &Generated, name: &str) -> usize {
    let suffix = format!(".{name}");
    let found: Vec<usize> = (0..g.obligations.list.len())
        .filter(|&i| {
            let id = &g.obligations.list[i].id;
            id.starts_with("main::test#") && id.ends_with(&suffix)
        })
        .collect();
    let [i] = found[..] else {
        panic!(
            "{name} in {:?}",
            g.obligations.list.iter().map(|o| &o.id).collect::<Vec<_>>()
        )
    };
    i
}

/// Evidence under this identity. The ordinary rules may close the same goal first, so the
/// identity is asked directly. The complete search must also find a proof.
fn evidence(g: &Generated, defs: &DefinitionBodies, i: usize) -> Certificate {
    let base = base(g, &Digest([7; 32]));
    let id = &g.obligations.list[i].id;
    let goal = prepare_big_integers(&g.obligations.list[i].goal, defs)
        .unwrap_or_else(|e| panic!("{id}: {e}"));
    let outcome = search_goal(defs, g, base, i, &goal, Some(BIG_INTEGERS), &mut 0);
    let Outcome::Accepted { evidence, .. } = &outcome else {
        panic!("{id}: {outcome:?}")
    };
    assert!(replay(defs, g, base, i, evidence).accepted());
    assert!(produce(defs, g, base, i).accepted(), "{id}");
    let cert: Certificate = serde_json::from_slice(evidence).unwrap();
    assert_eq!(
        (cert.profile.as_str(), cert.prepared),
        (BIG_INTEGERS, true),
        "{id}"
    );
    cert
}

fn open(g: &Generated, defs: &DefinitionBodies, i: usize) {
    let outcome = produce(defs, g, base(g, &Digest([7; 32])), i);
    assert!(
        matches!(
            outcome,
            Outcome::Open {
                reason: OpenReason::NoEvidence,
                ..
            }
        ),
        "{}: {outcome:?}",
        g.obligations.list[i].id
    );
}

/// Why replay refuses this evidence.
fn refusal(g: &Generated, defs: &DefinitionBodies, i: usize, cert: &Certificate) -> String {
    match replay(defs, g, cert.base, i, &cert.encode().unwrap()) {
        Outcome::Open {
            reason: OpenReason::Rejected,
            diagnostic,
        } => diagnostic.message,
        outcome => panic!("{outcome:?}"),
    }
}

const BINDING: &str = "native evidence does not match the regenerated profile, base or obligation";
const IDENTITY: &str = "lifted products outside the big integer interpretation";
const BRANCHES: &str = "native evidence has the wrong number of branches";
const WITNESS: &str = "Makoto rejected the arithmetic witness";

/// Evidence for one goal, bound to another. The refusal has to come from the arithmetic.
fn transplanted(cert: &Certificate, g: &Generated, defs: &DefinitionBodies, i: usize) {
    let mut rebound = copy(cert);
    rebound.id = g.obligations.list[i].id.clone();
    rebound.base = base(g, &Digest([7; 32]));
    rebound.goal = g.bundle.goal_names[i].digest;
    let reason = refusal(g, defs, i, &rebound);
    assert!(
        reason != BINDING && reason != IDENTITY,
        "{}: {reason}",
        rebound.id
    );
}

/// The named obligation is proved under this identity. In each false variant the same
/// obligation has no evidence, and the evidence of the true one does not transfer.
fn exercise(source: &str, id: &str, changes: &[(&str, &str)]) -> Certificate {
    let (g, defs) = generate_02(source);
    let cert = evidence(&g, &defs, obligation(&g, id));
    for (from, to) in changes {
        assert!(source.contains(from), "{from}");
        let (other, other_defs) = generate_02(&source.replacen(from, to, 1));
        let j = obligation(&other, id);
        transplanted(&cert, &other, &other_defs, j);
        open(&other, &other_defs, j);
    }
    cert
}

fn program(function: &str) -> String {
    format!("{function}\nfn main() {{}}")
}

/// Widths beyond the matrix cells, through 16384 bits.
const WIDTHS: [usize; 3] = [200, 4096, 16_384];

#[test]
fn a_shifted_quadratic_has_its_minimum_at_the_shift() {
    for bits in WIDTHS {
        let (c, d) = (power(bits) + 17, power(130) + 7);
        let source = program(&format!(
            "fn test(x: BigInt) -> BigInt\n    ensures result >= {d}\n    ensures x == {c} ==> result == {d}\n{{ (x - {c}) * (x - {c}) + {d} }}"
        ));
        let above = format!("result >= {}", &d + 1);
        let cert = exercise(
            &source,
            "postcondition.1",
            &[(&format!("result >= {d}"), &above)],
        );
        assert!(matches!(cert.translation, Translation::LiftedProducts));
        let off = format!("x == {} ==>", &c + 1);
        exercise(
            &source,
            "postcondition.2",
            &[(&format!("x == {c} ==>"), &off)],
        );
    }
}

#[test]
fn affine_functions_and_neighbouring_literals_keep_every_digit() {
    for bits in WIDTHS {
        let (a, b) = (power(bits) - 189, power(bits / 2) + 3);
        let low: BigInt = 5 * &a + &b;
        let source = program(&format!(
            "fn test(x: BigInt) -> BigInt\n    requires x >= 5\n    ensures result >= {low}\n{{ {a} * x + {b} }}"
        ));
        let above = format!("result >= {}", &low + 1);
        exercise(
            &source,
            "postcondition.1",
            &[(&format!("result >= {low}"), &above), ("x >= 5", "x >= 4")],
        );
        let source = program(&format!(
            "fn test(x: BigInt)\n    requires x >= {a}\n    ensures x > {}\n{{ }}",
            &a - 1
        ));
        exercise(
            &source,
            "postcondition.1",
            &[(&format!("x > {}", &a - 1), &format!("x > {a}"))],
        );
    }
}

#[test]
fn division_by_a_literal_follows_the_rounding_of_each_type() {
    for bits in WIDTHS {
        let c = power(bits) + 17;
        let signed = |claim: &str| {
            program(&format!(
                "fn test(x: BigInt) -> (BigInt, BigInt)\n    ensures {claim}\n{{ (x / {c}, x % {c}) }}"
            ))
        };
        let id = "postcondition.1";
        // Truncation: the remainder has the sign of the dividend.
        for (claim, wrong) in [
            (
                format!("result.0 * {c} + result.1 == x"),
                format!("result.0 * {c} + result.1 == x + 1"),
            ),
            (
                "x <= 0 ==> result.1 <= 0".into(),
                "x <= 0 ==> result.1 >= 0".into(),
            ),
            (
                format!("x <= 0 ==> result.1 > -{c}"),
                format!("x <= 0 ==> result.1 > -{}", &c - 1),
            ),
            (
                "x >= 0 ==> result.0 >= 0".into(),
                "x <= 0 ==> result.0 >= 0".into(),
            ),
        ] {
            exercise(&signed(&claim), id, &[(&claim, &wrong)]);
        }
        let source = program(&format!(
            "fn test(x: BigUint) -> BigUint\n    ensures result < {c}\n{{ x % {c} }}"
        ));
        let below = format!("result < {}", &c - 1);
        exercise(&source, id, &[(&format!("result < {c}"), &below)]);
    }
}

#[test]
fn a_variable_divisor_needs_its_sign() {
    let source = program(
        "fn test(x: BigInt, y: BigInt) -> (BigInt, BigInt)\n    requires y != 0\n    ensures y > 0 && x >= 0 ==> result.0 <= x\n{ (x / y, x % y) }",
    );
    exercise(
        &source,
        "postcondition.1",
        &[
            ("y > 0 && x >= 0", "y > 0"),
            ("result.0 <= x", "result.0 < x"),
        ],
    );
    // An unsigned divisor may still be zero, where the quotient is zero.
    let source = program(
        "fn test(x: BigInt, y: BigInt) -> BigInt\n    requires x >= 0 && y != 0 && y > -1 && x < y * 10\n    ensures result < 10\n{ x / y }",
    );
    exercise(
        &source,
        "postcondition.1",
        &[("result < 10", "result < 9"), ("x < y * 10", "x <= y * 10")],
    );
}

#[test]
fn conditional_factors_keep_the_value_of_each_branch() {
    let (c, a) = (power(200) + 17, power(256) - 189);
    let source = program(&format!(
        "fn test(x: BigInt) -> BigInt\n    ensures result >= 0\n{{ let d = if x >= {c} {{ x - {c} }} else {{ {c} - x }}; {a} * d }}"
    ));
    exercise(
        &source,
        "postcondition.1",
        &[
            ("result >= 0", "result >= 1"),
            (
                &format!("else {{ {c} - x }}"),
                &format!("else {{ x - {c} }}"),
            ),
        ],
    );
}

/// Closed examples with division, conditionals, records, arrays and Boolean values.
#[test]
fn closed_examples_compute_nested_values_exactly() {
    let compile = |spec: &str, body: &str| {
        let files = [
            ("src/main.mkt", b"mod data; fn main() {}".as_slice()),
            ("src/data.spec.mkt", spec.as_bytes()),
            ("src/data.mkt", body.as_bytes()),
        ];
        let options = makoto_front::Options {
            package: "examples".into(),
            granted: None,
        };
        let p = makoto_front::check_linked_package_as(
            makoto_front::LanguageProfile::V0_2,
            &files,
            &options,
            &[],
        )
        .unwrap_or_else(|ds| panic!("{}", ds.render(&makoto_front::source_map(&files))))
        .program;
        super::linear4::generated(&p, ukehi::Rules::V2)
    };
    let x = -near(16_384, 17);
    let y = power(4096) - 3;
    // BigInt's own operators truncate toward zero.
    let (q, r) = (&x / &y, &x % &y);
    let n = power(16_384) + 5;
    let point = "#[derive(Copy)]\npub struct Point { pub x: BigInt, pub on: bool }\n";
    let cases = [
        (
            format!("pub fn f(x: BigInt, y: BigInt) -> (BigInt, BigInt)\n    requires y != 0\n    ensures x >= 0 && y > 0 ==> result.0 == x as int / y as int\n    ensures result.0 * y + result.1 == x;\nexample f({x}, {y}) admits ({q}, {r});"),
            "pub fn f(x: BigInt, y: BigInt) -> (BigInt, BigInt) { (x / y, x % y) }".to_owned(),
            vec![(format!("admits ({q}, {r})"), format!("admits ({}, {r})", &q - 1))],
        ),
        (
            format!("{point}pub fn f(p: Point) -> Point\n    ensures result.x == p.x * p.x\n    ensures result.on == !p.on;\nexample f(Point {{ x: {n}, on: true }}) admits Point {{ x: {}, on: false }};", &n * &n),
            "pub fn f(p: Point) -> Point { Point { x: p.x * p.x, on: !p.on } }".to_owned(),
            vec![
                ("on: false }".to_owned(), "on: true }".to_owned()),
                (format!("x: {}", &n * &n), format!("x: {}", &n * &n + 1)),
            ],
        ),
        (
            format!("pub fn f(a: [BigUint; 2], i: usize) -> BigUint\n    requires i < 2\n    ensures result == a[i as int] + 1;\nexample f([3, {n}], 1) admits {};", &n + 1),
            "pub fn f(a: [BigUint; 2], i: usize) -> BigUint { a[i] + 1 }".to_owned(),
            vec![("], 1) admits".to_owned(), "], 0) admits".to_owned())],
        ),
        (
            format!("pub fn f(x: BigInt, strict: bool) -> bool\n    ensures result == (if strict {{ x > {n} }} else {{ x >= {n} }});\nexample f({n}, true) admits false;"),
            format!("pub fn f(x: BigInt, strict: bool) -> bool {{ if strict {{ x > {n} }} else {{ x >= {n} }} }}"),
            vec![("admits false".to_owned(), "admits true".to_owned()), (", true)".to_owned(), ", false)".to_owned())],
        ),
    ];
    for (spec, body, changes) in cases {
        let (g, defs) = compile(&spec, &body);
        // The last obligation of the example is its membership in the contract.
        let i = g
            .obligations
            .list
            .iter()
            .rposition(|o| o.class == Class::Example)
            .unwrap();
        let cert = evidence(&g, &defs, i);
        for (from, to) in changes {
            assert!(spec.contains(&from));
            let (other, other_defs) = compile(&spec.replacen(&from, &to, 1), &body);
            assert_eq!(other.obligations.list[i].id, cert.id);
            transplanted(&cert, &other, &other_defs, i);
            open(&other, &other_defs, i);
        }
    }
}

#[test]
fn evidence_outside_the_identity_is_rejected() {
    let (c, d) = (power(200) + 17, power(130) + 7);
    let quadratic = program(&format!(
        "fn test(x: BigInt) -> BigInt\n    ensures result >= {d}\n{{ (x - {c}) * (x - {c}) + {d} }}"
    ));
    let (g, defs) = generate_02(&quadratic);
    let i = obligation(&g, "postcondition.1");
    let cert = evidence(&g, &defs, i);
    assert!(matches!(cert.translation, Translation::LiftedProducts));
    let changed = |change: &dyn Fn(&mut Certificate)| {
        let mut bad = copy(&cert);
        change(&mut bad);
        refusal(&g, &defs, i, &bad)
    };
    // Lifted products are a rule of this identity alone, on every path that selects one.
    for profile in [PROFILE_4, CONTIGUOUS, RECORD_SEQUENCES] {
        assert_eq!(changed(&|c| c.profile = profile.into()), IDENTITY);
        assert_eq!(
            changed(&|c| {
                c.profile = profile.into();
                c.translation = Translation::Tree;
                c.steps = vec![Step::By(Translation::LiftedProducts)];
            }),
            IDENTITY
        );
        assert_eq!(
            changed(&|c| {
                c.profile = profile.into();
                c.translation = Translation::Components;
                c.components = vec![Translation::LiftedProducts];
            }),
            IDENTITY
        );
    }
    assert_eq!(
        changed(&|c| (c.profile, c.prepared) = (PROFILE_4.into(), false)),
        IDENTITY
    );
    // An identity of the older rules, an unknown one, and this one without its preparation.
    for profile in [PROFILE, "makoto-linear/4-big-integers/2"] {
        assert_eq!(changed(&|c| c.profile = profile.into()), BINDING);
    }
    assert_eq!(changed(&|c| c.prepared = false), BINDING);
    assert_eq!(changed(&|c| c.goal = Digest([9; 32])), BINDING);
    // Another translation of the same goal has other rows.
    for other in [
        Translation::Direct,
        Translation::Polynomial,
        Translation::Abstract,
    ] {
        let name = serde_json::to_string(&other).unwrap();
        let reason = changed(&|c| c.translation = serde_json::from_str(&name).unwrap());
        assert!(reason != BINDING && reason != IDENTITY, "{name}: {reason}");
    }
    assert_eq!(changed(&|c| c.weights.clear()), BRANCHES);
    let extra = changed(&|c| c.weights.push(vec![1]));
    assert_eq!(extra, BRANCHES);
    let used = cert.weights[0].iter().filter(|&&w| w > 0).count();
    assert!(used > 1);
    for k in (0..cert.weights[0].len()).filter(|&k| cert.weights[0][k] > 0) {
        assert_eq!(changed(&|c| c.weights[0][k] = 0), WITNESS, "{k}");
        assert_eq!(changed(&|c| c.weights[0][k] += 1), WITNESS, "{k}");
    }
    assert_eq!(changed(&|c| c.weights[0].push(0)), WITNESS);

    // The preparation does not apply without a wide literal or a nonlinear operation, and no
    // selector reaches the arithmetic there.
    let (g, defs) = generate_02(&program(
        "fn test(x: BigInt)\n    requires x >= 5\n    ensures x >= 4\n{ }",
    ));
    let i = obligation(&g, "postcondition.1");
    let Err(inapplicable) = prepare_big_integers(&g.obligations.list[i].goal, &defs) else {
        panic!()
    };
    let base = base(&g, &Digest([7; 32]));
    let Outcome::Accepted { evidence, .. } = produce(&defs, &g, base, i) else {
        panic!()
    };
    let mut bad: Certificate = serde_json::from_slice(&evidence).unwrap();
    assert_ne!(bad.profile, BIG_INTEGERS);
    (bad.profile, bad.prepared) = (BIG_INTEGERS.into(), true);
    assert_eq!(refusal(&g, &defs, i, &bad), inapplicable);
}

/// The opaque width of the unbounded bitwise operators is an atom. No rule may read it as a
/// machine width, and only closed operands are evaluated.
#[test]
fn bitwise_terms_with_a_symbolic_width_stay_opaque() {
    let (mut g, defs) = generate_02(&program("fn test(x: BigInt)\n    ensures x == x\n{ }"));
    let i = obligation(&g, "postcondition.1");
    let (x, y) = (Bv::new("x"), Bv::new("y"));
    let bits = |op: &'static str, a: &Term, b: &Term| {
        let square = |t: &Term| infix(Op::Mul, t.clone(), t.clone());
        let sum = infix(Op::Add, infix(Op::Add, square(a), square(b)), int(1));
        app(
            Term::Const(op),
            vec![
                Term::Proj(Box::new(sum), "toNat".into()),
                Term::BTrue,
                a.clone(),
                b.clone(),
            ],
        )
    };
    let goal = |hyps: Vec<Term>, claim| Goal {
        binders: [&x, &y]
            .map(|bv| GoalBinder {
                bv: bv.clone(),
                carrier: Carrier::Int,
                source: "integer".into(),
            })
            .to_vec(),
        hyps: hyps
            .into_iter()
            .map(|term| Hyp {
                term,
                origin: "requires".into(),
            })
            .collect(),
        claim,
    };
    let le = |a, b| infix(Op::Le, a, b);
    for op in ["Makoto.band", "Makoto.bor", "Makoto.bxor"] {
        let term = bits(op, &x.var(), &y.var());
        let small = vec![
            le(int(0), x.var()),
            le(x.var(), int(255)),
            le(int(0), y.var()),
            le(y.var(), int(255)),
        ];
        // An implied premise is used as stated.
        let mut with_bound = small.clone();
        with_bound.push(le(term.clone(), int(255)));
        g.obligations.list[i].goal = goal(with_bound, le(term.clone(), int(256)));
        evidence(&g, &defs, i);
        // Without one, not even a range that holds for every operand here is derived.
        g.obligations.list[i].goal = goal(small, le(term, int(255)));
        open(&g, &defs, i);
        let (a, b) = (near(4096, 9), -near(300, 5));
        let exact = match op {
            "Makoto.band" => &a & &b,
            "Makoto.bor" => &a | &b,
            _ => &a ^ &b,
        };
        let closed = bits(op, &Term::Int(a), &Term::Int(b));
        g.obligations.list[i].goal = goal(
            vec![],
            infix(Op::Eq, closed.clone(), Term::Int(exact.clone())),
        );
        assert_eq!(evidence(&g, &defs, i).profile, BIG_INTEGERS);
        g.obligations.list[i].goal = goal(vec![], infix(Op::Eq, closed, Term::Int(exact + 1)));
        open(&g, &defs, i);
    }
    let shift = |k: Term| app1("Makoto.pow2", k);
    let floor = |n: Term, k: Term| infix(Op::Div, n, shift(k));
    let nonnegative = vec![le(int(0), x.var())];
    g.obligations.list[i].goal = goal(nonnegative.clone(), le(floor(x.var(), y.var()), x.var()));
    assert_eq!(evidence(&g, &defs, i).profile, BIG_INTEGERS);
    g.obligations.list[i].goal = goal(vec![], le(floor(x.var(), y.var()), x.var()));
    open(&g, &defs, i);
    g.obligations.list[i].goal = goal(nonnegative, infix(Op::Lt, floor(x.var(), y.var()), x.var()));
    open(&g, &defs, i);
}

/// Under the canonical assignment every added premise is true and the prepared goal has the
/// truth value of the original.
#[test]
fn the_preparation_preserves_truth_under_the_canonical_assignment() {
    let defs = DefinitionBodies::default();
    let mut random = Random::wide(11);
    let (mut prepared, mut constants, mut quotients, mut refuted) = (0, 0, 0, 0);
    for _ in 0..600 {
        let goal = random.goal();
        let Ok((out, values)) = big_integers_with_values(&goal, &defs) else {
            continue;
        };
        prepared += 1;
        for _ in 0..12 {
            let mut env = random.valuation();
            for (fresh, value) in &values {
                let Term::Var(id) = fresh else { panic!() };
                let Value::Int(n) = eval(value, &env) else {
                    panic!()
                };
                env.insert(*id, n);
            }
            if holds(&goal, &env) {
                assert!(holds(&out, &env), "{goal:?}\n{out:?}\n{env:?}");
            } else {
                // A counterexample extends: in particular every premise holds.
                assert!(!holds(&out, &env), "{goal:?}\n{out:?}\n{env:?}");
                refuted += 1;
            }
            // The bounds of a quotient may use the signs that the premises state.
            let premises = goal
                .hyps
                .iter()
                .all(|h| eval(&h.term, &env) == Value::Prop(true));
            for h in out.hyps.iter().filter(|h| {
                matches!(
                    h.origin.as_str(),
                    "integer literal relation" | "power of two"
                ) || premises && h.origin == "quotient and remainder"
            }) {
                assert_eq!(eval(&h.term, &env), Value::Prop(true), "{:?}", h.term);
            }
        }
        constants += usize::from(values.iter().any(|(_, v)| matches!(v, Term::Int(_))));
        quotients += usize::from(values.iter().any(|(_, v)| !matches!(v, Term::Int(_))));
    }
    assert!(
        prepared > 300 && constants > 200 && quotients > 100 && refuted > 300,
        "{prepared} {constants} {quotients} {refuted}"
    );
}
