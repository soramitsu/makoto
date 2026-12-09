//! Check the writer and reader against the same single-field edits. The
//! unchecked JSON encoding lets a malformed model reach the reader too.
use super::*;
use crate::testutil::sample_ofuda;
use codes::{OFUDA_INCONSISTENT as INCONSISTENT, OFUDA_INVALID_VALUE as INVALID, OFUDA_ORDER as ORDER};

type Edit = fn(&mut Ofuda);

#[test]
fn both_directions_reject_malformed_identity_ledger_and_example_fields() {
    let mut original = sample_ofuda();
    original.assumptions.push(Assumption {
        kind: AssumptionKind::Axiom,
        id: "main::premise".into(),
        span: "src/main.mkt:1:1".into(),
        statement: "true".into(),
    });
    assert_eq!(read_ofuda(&original.to_canonical_bytes().unwrap()).unwrap(), original);
    let edits: &[(&str, &str, Edit)] = &[
        ("package.name", INVALID, |o| o.package.name = "../other".into()),
        ("package.version", INVALID, |o| o.package.version = "1.2".into()),
        ("entry_points", INVALID, |o| o.entry_points.clear()),
        ("entry_points[0]", INVALID, |o| o.entry_points[0] = "main".into()),
        ("entry_points[1]", ORDER, |o| o.entry_points.push(o.entry_points[0].clone())),
        ("interfaces[0].module", INVALID, |o| o.interfaces[0].module = "a::b".into()),
        ("interfaces[1]", ORDER, |o| o.interfaces.push(o.interfaces[0].clone())),
        ("obligations[0]", INVALID, |o| o.obligations[0].depends_on = BTreeSet::from(["bad id".into()])),
        ("obligations[0].axioms", INCONSISTENT, |o| {
            let goal = &mut o.obligations[0];
            goal.status = Status::Open;
            goal.evidence = None;
            goal.axioms = BTreeSet::from(["unexpected".into()]);
        }),
        ("assumptions[0].id", INVALID, |o| o.assumptions[0].id.clear()),
        ("assumptions[1]", ORDER, |o| o.assumptions.push(o.assumptions[0].clone())),
        ("assumptions[0].span", INVALID, |o| o.assumptions[0].span = "src/main.mkt".into()),
        ("assumptions[0].statement", INVALID, |o| o.assumptions[0].statement.clear()),
        ("examples[0].function", INVALID, |o| o.examples[0].function = "unqualified".into()),
        ("examples[0].positive[0].example", INVALID, |o| o.examples[0].positive[0].example = "main::f".into()),
        ("examples[0].positive[1]", ORDER, |o| {
            let uses = &mut o.examples[0].positive;
            uses.push(uses[0].clone());
        }),
        ("examples[0].positive[0].goals", INVALID, |o| o.examples[0].positive[0].goals.clear()),
        ("examples[0].positive[0].goals[1]", ORDER, |o| {
            let goals = &mut o.examples[0].positive[0].goals;
            goals[1] = goals[0].clone();
        }),
        ("codegen.target", INVALID, |o| o.codegen.native.as_mut().unwrap().target.clear()),
        ("codegen.recipe.id", INVALID, |o| o.codegen.native.as_mut().unwrap().recipe.id = "two words".into()),
        ("codegen.tools.cc.version", INVALID, |o| {
            o.codegen.native.as_mut().unwrap().tools.cc.version = "one\ntwo".into()
        }),
        ("artifact.name", INVALID, |o| o.artifact.name = "../file".into()),
    ];
    for &(field, code, edit) in edits {
        let mut changed = original.clone();
        edit(&mut changed);
        let write = changed.to_canonical_bytes().unwrap_err();
        assert_eq!(write.code, code, "{field}: {write:?}");
        assert!(write.message.contains(field), "{field}: {write:?}");
        let text = makoto_base::to_canonical(&changed.to_json()).unwrap();
        let read = read_ofuda(text.as_bytes()).unwrap_err();
        assert_eq!(read.code, code, "{field}: {read:?}");
    }
}
