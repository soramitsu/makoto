//! Optional test-harness observation of the ordinary native replay path.
//! Every serialized field is an input to an independent proof, never a verdict.
use super::{lower::Formula, Branches};
use serde_json::{json, Value};
use std::{cell::RefCell, fs, path::PathBuf};
use ukehi::{
    term::{carrier_text, goal_statement, Printer, Term},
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

fn describe(goal: &Goal) -> Value {
    let vars: Vec<_> = goal
        .binders
        .iter()
        .map(|b| (b.bv.clone(), b.carrier.clone()))
        .collect();
    let hyps: Vec<_> = goal.hyps.iter().map(|h| h.term.clone()).collect();
    let (statement, names) =
        goal_statement(&vars, &hyps, &goal.claim).expect("print regenerated goal");
    let show = |term: &Term| scoped(goal, term);
    let bindings: Vec<_> = names
        .iter()
        .zip(&vars)
        .map(|(name, (_, ty))| json!([name, carrier_text(ty)]))
        .collect();
    json!({"statement":statement,"binders":bindings,"claim":show(&goal.claim),"hyps":hyps.iter().map(show).collect::<Vec<_>>()})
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
    let ctx = crate::commands::Ctx {
        root: pkg.root.clone(),
        reporter: &reporter,
    };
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
        "goal":describe(&g.obligations.list[i].goal),"statement":g.bundle.goal_names[i].statement,
        "definitions":g.bundle.defs,"weights":cert.weights,"dags":trace.dags,"classes":trace.classes,"branches":trace.matrices[0],
        "calls":trace.calls,"kernel":kernel});
    fs::write(
        path("MAKOTO_AUDIT_TRACE"),
        serde_json::to_vec(&result).unwrap(),
    )
    .unwrap();
}
