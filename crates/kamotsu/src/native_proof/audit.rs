//! Optional test-harness observation of the ordinary native replay path.
//! Every serialized field is an input to an independent proof, never a verdict.
use super::{lower::Formula, Branches};
use serde_json::{json, Value};
use std::{cell::RefCell, fs, path::PathBuf};
use ukehi::{
    term::{carrier_text, goal_statement, Op, Printer, Term},
    Goal,
};

#[derive(Default)]
struct Trace {
    dags: Vec<Value>,
    matrices: Vec<Value>,
    classes: Vec<Value>,
    calls: Vec<Value>,
}

thread_local! {
    static TRACE: RefCell<Option<Trace>> = const { RefCell::new(None) };
}

pub(super) fn roots(pending: &[(usize, bool)]) -> Option<Vec<(usize, bool)>> {
    TRACE.with_borrow(|trace| trace.as_ref().map(|_| pending.to_vec()))
}

pub(super) fn active() -> bool {
    TRACE.with_borrow(Option::is_some)
}

fn scoped(goal: &Goal, term: &Term) -> String {
    let mut printer = Printer::new();
    for b in &goal.binders {
        printer.open(&b.bv);
    }
    printer.term(term).expect("print scoped expression");
    printer.finish()
}

fn original_statement(goal: &Goal) -> (String, Vec<String>) {
    let vars: Vec<_> = goal
        .binders
        .iter()
        .map(|b| (b.bv.clone(), b.carrier.clone()))
        .collect();
    let hyps: Vec<_> = goal.hyps.iter().map(|h| h.term.clone()).collect();
    goal_statement(&vars, &hyps, &goal.claim).expect("print regenerated goal")
}

fn describe(goal: &Goal) -> Value {
    let (statement, names) = original_statement(goal);
    let show = |term: &Term| scoped(goal, term);
    let bindings: Vec<_> = names
        .iter()
        .zip(&goal.binders)
        .map(|(name, b)| json!([name, carrier_text(&b.carrier)]))
        .collect();
    json!({"statement":statement,"binders":bindings,"claim":show(&goal.claim),"hyps":goal.hyps.iter().map(|h| show(&h.term)).collect::<Vec<_>>()})
}

fn scalar_carrier(t: &ukehi::term::Carrier) -> Option<&'static str> {
    use ukehi::term::Carrier;
    match t {
        Carrier::Int => Some("Int"),
        Carrier::Bool => Some("Bool"),
        Carrier::Prop => Some("Prop"),
        _ => None,
    }
}

fn raw_term(t: &Term) -> Option<Value> {
    Some(match t {
        Term::Var(i) => json!(["Var", i]),
        Term::Int(n) => json!(["Int", n.to_string()]),
        Term::True => json!(["Prop", true]),
        Term::False => json!(["Prop", false]),
        Term::BTrue => json!(["Bool", true]),
        Term::BFalse => json!(["Bool", false]),
        Term::Infix(op, a, b) => json!(["Infix", format!("{op:?}"), raw_term(a)?, raw_term(b)?]),
        Term::Not(a) => json!(["Not", raw_term(a)?]),
        Term::BNot(a) => json!(["BNot", raw_term(a)?]),
        Term::Neg(a) => json!(["Neg", raw_term(a)?]),
        Term::Let(bv, k, value, body) => {
            json!([
                "Let",
                bv.id,
                scalar_carrier(k)?,
                raw_term(value)?,
                raw_term(body)?
            ])
        }
        Term::Const(s) => json!(["Const", s]),
        Term::SpecFn { module, name } => json!(["SpecFn", module, name]),
        Term::Proj(x, field) => json!(["Proj", raw_term(x)?, field]),
        Term::App(f, args) => {
            json!([
                "App",
                raw_term(f)?,
                args.iter().map(raw_term).collect::<Option<Vec<_>>>()?
            ])
        }
        _ => return None,
    })
}

/// Scalar Ukehi constructors taken from the same goal passed to ordinary replay.
fn mixed_source(goal: &Goal) -> Option<Value> {
    let binders: Option<Vec<_>> = goal
        .binders
        .iter()
        .map(|b| Some(json!([b.bv.id, scalar_carrier(&b.carrier)?])))
        .collect();
    let hyps: Option<Vec<_>> = goal.hyps.iter().map(|h| raw_term(&h.term)).collect();
    let spellings: Vec<_> = goal.binders.iter().map(|b| b.bv.spelling()).collect();
    Some(
        json!({"binders": binders?, "spellings": spellings, "hyps": hyps?, "claim": raw_term(&goal.claim)?}),
    )
}

fn rows(branches: &[Vec<Vec<i128>>]) -> Value {
    json!(branches
        .iter()
        .map(|b| b
            .iter()
            .map(|r| r.iter().map(i128::to_string).collect::<Vec<_>>())
            .collect::<Vec<_>>())
        .collect::<Vec<_>>())
}

pub(super) fn dag(
    goal: &Goal,
    nodes: &[Formula],
    roots: &[(usize, bool)],
    included: &[bool],
    columns: &[usize],
    positions: impl Iterator<Item = usize>,
    branches: &Branches,
) {
    TRACE.with_borrow_mut(|trace| {
        let Some(trace) = trace else { return };
        let nodes: Vec<_> = nodes
            .iter()
            .map(|node| match node {
                Formula::Constant(b) => json!(["constant", b]),
                Formula::Nonnegative(r) => json!([
                    "atom",
                    columns
                        .iter()
                        .map(|&i| r[i].to_string())
                        .collect::<Vec<_>>()
                ]),
                Formula::Not(a) => json!(["not", a]),
                Formula::And(a, b) => json!(["and", a, b]),
                Formula::Or(a, b) => json!(["or", a, b]),
                Formula::Iff(a, b) => json!(["iff", a, b]),
            })
            .collect();
        trace.dags.push(
            json!({"goal":describe(goal),"columns":positions.collect::<Vec<_>>(),
            "nodes":nodes,"roots":roots,"included":included,"branches":rows(branches)}),
        );
    });
}

pub(super) fn classes(
    goal: &Goal,
    terms: &[Term],
    edges: &[&[usize]],
    representatives: &[usize],
    columns: &std::collections::BTreeMap<usize, usize>,
    branches: &Branches,
) {
    TRACE.with_borrow_mut(|trace| {
        let Some(trace) = trace else { return };
        let mut by_column: Vec<_> = columns.iter().map(|(&id, &col)| (col, id)).collect();
        by_column.sort_unstable();
        trace.classes.push(json!({"goal":describe(goal),
            "nodes":terms.iter().map(|x| scoped(goal,x)).collect::<Vec<_>>(),
            "edges":edges,"representatives":representatives,
            "columns":by_column.iter().map(|&(_,id)| id).collect::<Vec<_>>(),
            "branches":rows(branches)}));
    });
}

pub(super) fn matrices(branches: &Branches) {
    TRACE.with_borrow_mut(|trace| {
        if let Some(trace) = trace {
            trace.matrices.push(rows(branches));
        }
    });
}

pub(super) fn call(args: &[makoto_interp::Value; 3]) {
    use makoto_core::IntTy;
    use makoto_interp::Value::{Array, Int};
    TRACE.with_borrow_mut(|trace| {
        let Some(trace) = trace else { return };
        let [Array(cells), Array(weights), Int(columns, IntTy::Usize)] = args else {
            panic!("unexpected arithmetic-kernel arguments")
        };
        let words = |values: &[makoto_interp::Value]| {
            values
                .iter()
                .map(|v| match v {
                    Int(n, IntTy::U64) => u64::try_from(*n).expect("out of word range"),
                    _ => panic!("arithmetic input is not a u64"),
                })
                .collect::<Vec<_>>()
        };
        trace.calls.push(
            json!({"op":"contradiction","columns":u64::try_from(*columns).unwrap(),
            "cells":words(cells),"weights":words(weights)}),
        );
    });
}

fn released(pkg: &crate::Package, goal: &str) -> Vec<u8> {
    let reporter = crate::Reporter::silent();
    let mut ctx = crate::commands::Ctx::new(pkg.root.clone(), &reporter);
    ctx.request.unreviewed = true;
    assert_eq!(
        crate::release::run_with_profile(&ctx, false, Some(crate::proof_profile::Profile::Linear)),
        0
    );
    let dir = ctx.root.join("target/release");
    let archive = dir.join(format!("{}.ofuda", pkg.name()));
    assert_eq!(
        crate::verify::run(&ctx, &archive, &dir.join(pkg.name()), None),
        0
    );
    let package: Value = serde_json::from_slice(&fs::read(&archive).unwrap()).unwrap();
    let obligation = package["obligations"]
        .as_array()
        .unwrap()
        .iter()
        .find(|o| o["id"].as_str() == Some(goal))
        .unwrap();
    let selected = obligation["evidence"]
        .as_str()
        .unwrap()
        .strip_prefix("sha256:")
        .unwrap();
    fs::read(crate::verify::bundle_dir(&archive).join(selected)).unwrap()
}

#[test]
#[ignore = "maintainer audit invoked by the independent Lean replay driver"]
fn export() {
    let path = |key| PathBuf::from(std::env::var_os(key).expect("missing audit path"));
    let pkg = crate::package::load(&path("MAKOTO_AUDIT_PACKAGE"))
        .unwrap_or_else(|e| panic!("{}", e.diagnostics.render(&e.map)));
    let g = crate::prove::generate_goals(&pkg).unwrap();
    let defs = ukehi::DefinitionBodies::from_program(pkg.program()).unwrap();
    super::check_definitions(&g, &defs).unwrap();
    let base = super::base(&g, &super::identity().kernel.build);
    let id = std::env::var("MAKOTO_AUDIT_GOAL").expect("missing audited goal");
    let i = g.obligations.list.iter().position(|o| o.id == id).unwrap();
    let artifact = path("MAKOTO_AUDIT_EVIDENCE");
    let bytes = if artifact.exists() {
        fs::read(&artifact).unwrap()
    } else if std::env::var("MAKOTO_AUDIT_SELECTOR").as_deref() == Ok("released") {
        let bytes = released(&pkg, &id);
        fs::write(&artifact, &bytes).unwrap();
        bytes
    } else {
        let chosen = std::env::var("MAKOTO_AUDIT_SELECTOR").expect("explicit native selection");
        let translation: super::Translation = serde_json::from_value(json!(chosen)).unwrap();
        let weights = super::witness(translation, &defs, &g.obligations.list[i].goal).unwrap();
        let cert = super::Certificate {
            profile: super::PROFILE.into(),
            base,
            id: id.clone(),
            goal: g.bundle.goal_names[i].digest,
            translation,
            components: vec![],
            steps: vec![],
            cuts: vec![],
            prepared: false,
            weights,
        };
        let bytes = cert.encode().unwrap();
        fs::write(&artifact, &bytes).unwrap();
        bytes
    };
    let cert: super::Certificate = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(cert.id, id);
    TRACE.set(Some(Trace::default()));
    let result = super::replay(&defs, &g, base, i, &bytes);
    assert!(result.accepted(), "ordinary replay: {result:?}");
    let trace = TRACE.take().unwrap();
    assert_eq!(trace.matrices.len(), 1);
    assert_eq!(trace.calls.len(), cert.weights.len());
    let kernel: Value = serde_json::from_str(
        &super::kernel::observed_program()
            .to_canonical_json()
            .unwrap(),
    )
    .unwrap();
    let result = json!({"id":cert.id,"digest":cert.goal,"selector":cert.translation,
        "expected":{"id":g.obligations.list[i].id,"goal":g.bundle.goal_names[i].digest,"base":base,"profile":super::PROFILE},
        "mixedSource":mixed_source(&g.obligations.list[i].goal),
        "goal":describe(&g.obligations.list[i].goal),"statement":g.bundle.goal_names[i].statement,
        "definitions":g.bundle.defs,"weights":cert.weights,"dags":trace.dags,"classes":trace.classes,"branches":trace.matrices[0],
        "calls":trace.calls,"kernel":kernel});
    fs::write(
        path("MAKOTO_AUDIT_TRACE"),
        serde_json::to_vec(&result).unwrap(),
    )
    .unwrap();
}

// Preserve the original hypothesis index and only descend through positive conjunctions.
// One quantified sibling must not discard a usable sibling on the other side.
fn record_conjuncts(index: usize, term: &Term, path: &mut Vec<u8>, out: &mut Vec<Value>) {
    match term {
        Term::Infix(Op::And, left, right) => {
            path.push(0);
            record_conjuncts(index, left, path, out);
            path.pop();
            path.push(1);
            record_conjuncts(index, right, path, out);
            path.pop();
        }
        leaf => {
            if let Some(raw) = raw_term(leaf) {
                out.push(json!([index, path, raw]));
            }
        }
    }
}

fn selected_source(goal: &Goal) -> Value {
    let (statement, names) = original_statement(goal);
    let binders: Vec<_> = goal
        .binders
        .iter()
        .map(|b| (b.bv.id, carrier_text(&b.carrier)))
        .collect();
    let spellings: Vec<_> = goal.binders.iter().map(|b| b.bv.spelling()).collect();
    let raw_premises: Vec<_> = goal.hyps.iter().map(|h| raw_term(&h.term)).collect();
    let mut conjuncts = Vec::new();
    for (i, h) in goal.hyps.iter().enumerate() {
        record_conjuncts(i, &h.term, &mut Vec::new(), &mut conjuncts);
    }
    json!({"binders":binders, "names":names, "spellings":spellings, "premises":goal.hyps.len(),
           "statement":statement, "rawPremises":raw_premises, "conjuncts":conjuncts, "claim":raw_term(&goal.claim)})
}

/// Export the inputs of the goal and base digests before certificate selection.
#[test]
#[ignore = "maintainer audit of released goal identities"]
fn export_identity_inventory() {
    let package = PathBuf::from(std::env::var_os("MAKOTO_AUDIT_PACKAGE").unwrap());
    let output = PathBuf::from(std::env::var_os("MAKOTO_AUDIT_TRACE").unwrap());
    let pkg = crate::package::load(&package)
        .unwrap_or_else(|e| panic!("{}", e.diagnostics.render(&e.map)));
    let generated = crate::prove::generate_goals(&pkg).unwrap();
    let statements: Vec<_> = generated
        .obligations
        .list
        .iter()
        .map(|o| {
            let (statement, _) = original_statement(&o.goal);
            json!([o.id, statement])
        })
        .collect();
    let selected = std::env::var("MAKOTO_AUDIT_GOAL").ok().map(|id| {
        let obligation = generated
            .obligations
            .list
            .iter()
            .find(|o| o.id == id)
            .expect("unknown audited goal");
        selected_source(&obligation.goal)
    });
    let selections = std::env::var_os("MAKOTO_AUDIT_GOALS").map(|file| {
        let names: Vec<String> = serde_json::from_slice(&fs::read(file).unwrap()).unwrap();
        let requested: std::collections::BTreeSet<_> = names.iter().collect();
        assert_eq!(requested.len(), names.len(), "duplicate audited goal");
        let matrices_for = std::env::var("MAKOTO_AUDIT_SELECTOR").ok().map(|name| {
            let selector: super::Translation = serde_json::from_value(json!(name)).unwrap();
            let defs = ukehi::DefinitionBodies::from_program(pkg.program()).unwrap();
            (selector, defs)
        });
        let mut goals = serde_json::Map::new();
        for o in &generated.obligations.list {
            if requested.contains(&o.id) {
                let mut source = selected_source(&o.goal);
                if let Some((selector, defs)) = &matrices_for {
                    let (branches, _) = super::matrices(*selector, defs, &o.goal).unwrap();
                    source["matrices"] = rows(&branches);
                }
                goals.insert(o.id.clone(), source);
            }
        }
        assert_eq!(goals.len(), requested.len(), "unknown audited goal");
        goals
    });
    let data = json!({"definitions": generated.bundle.defs, "statements": statements,
        "selected": selected, "selections": selections});
    fs::write(output, serde_json::to_vec(&data).unwrap()).unwrap();
}

mod statement_syntax;

/// Compare every regenerated Ukehi term and binder with an independent statement printer.
#[test]
#[ignore = "maintainer audit of canonical statement syntax"]
fn export_statement_syntax() {
    statement_syntax::export();
}


mod direct_receipts;

#[test]
#[ignore = "maintainer audit of all signed direct receipts"]
fn export_direct_receipts() {
    direct_receipts::export();
}

#[test]
fn replay_trace_connects_original_premises_to_the_exact_nonzero_kernel_rows() {
    use super::replay_tests::{certificate, generate};

    let (g, defs) = generate("fn test(a: u8) requires a > 5 { assert a >= 6; } fn main() {}");
    let i = g.obligations.get("main::test#s0.assert.1").unwrap().0 - 1;
    let goal = &g.obligations.list[i].goal;
    let raw = mixed_source(goal).unwrap();
    let selected = selected_source(goal);
    assert_eq!(selected["statement"], g.bundle.goal_names[i].statement);
    assert_eq!(selected["rawPremises"], raw["hyps"]);
    assert_eq!(selected["claim"], raw["claim"]);
    assert_eq!(
        selected["conjuncts"],
        json!([
            [0, [0], raw["hyps"][0][2]],
            [0, [1], raw["hyps"][0][3]],
            [1, [], raw["hyps"][1]]
        ])
    );

    // The negated claim gives a <= 5. Its coefficient cancels that of
    // a >= 6 only with matching weights. Both unsigned byte bounds are unused.
    let mut cert = certificate(&g, &defs, i, super::Translation::Direct);
    for weight in [2, 1] {
        cert.weights = vec![vec![2, 0, 0, weight]];
        TRACE.set(Some(Trace::default()));
        let result = super::replay(&defs, &g, cert.base, i, &cert.encode().unwrap());
        let trace = TRACE.take().unwrap();
        assert_eq!(result.accepted(), weight == 2, "{result:?}");
        let rows = json!([[["5", "-1"], ["255", "-1"], ["0", "1"], ["-6", "1"]]]);
        assert_eq!(trace.matrices, [rows.clone()]);
        assert_eq!(trace.dags.len(), 1);
        assert_eq!(trace.dags[0]["branches"], rows);
        assert_eq!(trace.dags[0]["goal"]["statement"], selected["statement"]);
        assert_eq!(
            trace.calls,
            [json!({
                "op": "contradiction",
                "columns": 2,
                "weights": [2, weight],
                "cells": [0,5,0, 1,1,0, 1,6,0, 0,1,0]
            })]
        );
    }
}

mod roundtrip;
