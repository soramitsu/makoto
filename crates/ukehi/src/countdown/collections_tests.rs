use super::{ARG, GUARD, MEASURE};
use crate::{Countdowns, DefinitionBodies};
use makoto_core::Program;
use makoto_front::{check_linked_package_with_std, source_map, LanguageProfile, Options};

fn checked(files: &[(&str, &[u8])], modules: &[String]) -> Program {
    let p = check_linked_package_with_std(
        LanguageProfile::V0_2,
        files,
        &Options::default(),
        modules,
        &modules.iter().cloned().collect(),
    )
    .unwrap_or_else(|ds| panic!("{}", ds.render(&source_map(files))))
    .program;
    makoto_validate::validate(&p).unwrap();
    p
}

fn admission(p: &Program, module: &str, name: &str, reason: Option<&str>) {
    let table = Countdowns::from_program(p).unwrap();
    assert_eq!(table.blocked_reason(module, name), reason, "{module}::{name}");
    assert_eq!(table.contains(module, name), reason.is_none());
    let defs = DefinitionBodies::from_program(p).unwrap();
    assert_eq!(defs.recursive_refusal(module, name), reason);
    assert_eq!(defs.recursive_body(module, name).is_some(), reason.is_none());
}

#[test]
fn linked_store_checks_the_prefix_folds_and_the_refined_history_measure() {
    let files = [
        (
            "src/main.mkt",
            include_bytes!("../../../../examples/0.2/kvstore/src/main.mkt").as_slice(),
        ),
        (
            "src/main.proof.mkt",
            include_bytes!("../../../../examples/0.2/kvstore/src/main.proof.mkt"),
        ),
        (
            "src/kvstore.mkt",
            include_bytes!("../../../../examples/0.2/kvstore/src/kvstore.mkt"),
        ),
        (
            "src/kvstore.proof.mkt",
            include_bytes!("../../../../examples/0.2/kvstore/src/kvstore.proof.mkt"),
        ),
        (
            "src/kvstore.spec.mkt",
            include_bytes!("../../../../examples/0.2/kvstore/src/kvstore.spec.mkt"),
        ),
        (
            "src/collections.mkt",
            include_bytes!("../../../../std/collections/src/collections.mkt"),
        ),
        (
            "src/collections.proof.mkt",
            include_bytes!("../../../../std/collections/src/collections.proof.mkt"),
        ),
        (
            "src/collections.spec.mkt",
            include_bytes!("../../../../std/collections/src/collections.spec.mkt"),
        ),
        ("src/string.mkt", include_bytes!("../../../../std/text/src/string.mkt")),
        (
            "src/string.proof.mkt",
            include_bytes!("../../../../std/text/src/string.proof.mkt"),
        ),
        (
            "src/string.spec.mkt",
            include_bytes!("../../../../std/text/src/string.spec.mkt"),
        ),
    ];
    let p = checked(&files, &["collections".into(), "string".into()]);
    admission(&p, "collections", "include_entries", None);
    admission(&p, "collections", "chain_valid", None);
    admission(&p, "kvstore", "replay", None);

    // The store is enumerated before the collection folds that define its
    // view. Their guarded equations must be available across modules.
    let defs = DefinitionBodies::from_program(&p).unwrap();
    let goals = crate::enumerate_with(&p, crate::Rules::V2).unwrap();
    for item in [
        "kvstore::view",
        "kvstore::restore",
        "kvstore::replay",
        "kvstore::origin",
        "collections::include_entries",
        "collections::singleton_table",
    ] {
        let id = format!("{item}#d.refinement.1");
        let goal = &goals.list.iter().find(|o| o.id == id).unwrap().goal;
        assert!(defs.structural_result(goal), "{id}");
        let mut changed = goal.clone();
        changed.claim = crate::term::not(changed.claim);
        assert!(!defs.structural_result(&changed), "{id}");
    }
}

fn countdown(extra: &str, guard: &str, measure: &str, reason: Option<&str>) {
    // The first call always takes a unit step. The second can occur anywhere
    // inside a collection operation, including a key or an inserted value.
    let source = format!(
        "
        spec fn step(n: int, m: Map<int, int>, s: Set<int>) -> int
            requires {guard}
            decreases {measure}
        {{
            if n == 0 {{ 0 }} else {{ step(n - 1, m, s) + ({extra}) }}
        }}
        fn main() {{}}"
    );
    let p = checked(&[("src/main.mkt", source.as_bytes())], &[]);
    admission(&p, "main", "step", reason);
}

#[test]
fn every_nested_collection_call_must_strictly_decrease() {
    for expr in [
        "m.insert(CALL, 1).dom().len()",
        "m.insert(1, CALL).dom().len()",
        "m.remove(CALL).dom().len()",
        "if m.get(CALL) == Some(0) { 1 } else { 0 }",
        "s.insert(CALL).len()",
        "s.remove(CALL).len()",
        "if s.contains(CALL) { 1 } else { 0 }",
    ] {
        countdown(&expr.replace("CALL", "step(n - 1, m, s)"), "0 <= n", "n", None);
        countdown(&expr.replace("CALL", "step(n, m, s)"), "0 <= n", "n", Some(ARG));
    }
}

#[test]
fn collection_membership_and_cardinality_do_not_supply_arithmetic_facts() {
    countdown("0", "s.contains(n)", "n", Some(GUARD));
    countdown("0", "m.contains_key(n)", "n", Some(GUARD));
    for measure in ["m.dom().len()", "s.len()"] {
        countdown("0", "0 <= n", measure, Some(MEASURE));
    }
}
