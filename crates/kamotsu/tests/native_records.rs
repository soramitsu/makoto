//! `kamotsu test --native --message-format json` (`crates/kamotsu/NOTES.md`, message schema):
//! every test and every example gets exactly one native record, with `passed` — and
//! `skipped` when it was not run natively (`K0506`), which never counts as agreeing.
//!
//! The test needs the native tools: it is ignored by default and fails when it is asked to
//! run without them.

mod common;

use common::*;
use serde_json::Value;

const MANIFEST: &str = "[package]\nname = \"records\"\nversion = \"0.1.0\"\nedition = \"2027\"\n\n[toolchain]\nmakoto = \"0.1.0\"\n\n[capabilities]\nio = true\n";
const MAIN: &str = "mod calc;\n\nuse calc::id;\n\nfn main() {}\n\n#[test]\nfn id_returns_its_argument() {\n    let x = id(7);\n    assert x == 7;\n}\n";
const CALC: &str = "pub fn id(x: u64) -> u64 {\n    x\n}\n";
// The second example's argument is a spec-function call, evaluated once for both executions.
const CALC_SPEC: &str = "spec fn two() -> u64 {\n    2\n}\n\npub fn id(x: u64) -> u64\n    ensures result == x;\n\nexample id(5) == 5;\nexample id(two()) != 3;\n";

#[test]
fn admitted_unit_example_reports_a_different_mutable_referent() {
    let d = Dir::new("example-poststate");
    let pkg = d.path();
    std::fs::create_dir_all(pkg.join("src")).unwrap();
    std::fs::write(pkg.join("Kamotsu.toml"), MANIFEST).unwrap();
    std::fs::write(pkg.join("src/main.mkt"), r#"
fn main() {}
fn set(a: &mut [u8; 2]) ensures a[0] == 1 { a[0] = 1; }
example set([0, 0] => [1, 2]);
example set([0, 0] => [0, 0]) forbids ();
"#).unwrap();
    let r = kamotsu_without_lean(pkg, &["test"]);
    assert_eq!(r.code, 0, "{}", r.summary());
    let e = r.record("example").unwrap();
    assert_eq!(e["passed"], true);
    assert_eq!(e["stated_outcome_matches"], false);
    assert_eq!(e["difference"], serde_json::json!({
        "path": "final a[1]", "stated": "2", "observed": "0"
    }));
}

#[test]
fn the_qualification_never_passes_without_the_native_tools() {
    assert_native_qualifications(&["every_native_test_and_example_has_one_record"]);
}

#[test]
#[ignore = "requires the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn every_native_test_and_example_has_one_record() {
    require_native_tools();
    let d = Dir::new("native-records");
    let pkg = d.path();
    std::fs::create_dir_all(pkg.join("src")).unwrap();
    for (path, text) in [("Kamotsu.toml", MANIFEST), ("src/main.mkt", MAIN), ("src/calc.mkt", CALC), ("src/calc.spec.mkt", CALC_SPEC)] {
        std::fs::write(pkg.join(path), text).unwrap();
    }
    let r = kamotsu(pkg, &["test", "--native"]);
    assert_eq!(r.code, 0, "{}", r.summary());
    let native = |kind: &str| -> Vec<&Value> { r.messages.iter().filter(|m| m["kind"] == kind && m["mode"] == "native").collect() };
    let interpreter = |kind: &str| r.messages.iter().filter(|m| m["kind"] == kind && m["mode"] == "interpreter").count();
    assert_eq!((interpreter("test"), interpreter("example")), (1, 2), "{}", r.summary());

    let tests = native("test");
    assert_eq!(tests.len(), 1, "{}", r.summary());
    assert_eq!((&tests[0]["passed"], &tests[0]["skipped"]), (&Value::Bool(true), &Value::Bool(false)), "{}", r.summary());

    let examples = native("example");
    assert_eq!(examples.len(), 2, "one record per example, run natively or not: {}", r.summary());
    assert!(examples.iter().all(|m| m["passed"] == true && m["skipped"] == false), "{}", r.summary());
    assert_ne!(examples[0]["name"], examples[1]["name"]);
    assert!(!r.messages.iter().any(|m| m["code"] == "K0506"), "{}", r.summary());
    // Every record carries exactly the documented fields.
    for m in tests.iter().chain(&examples) {
        let mut keys: Vec<&str> = m.as_object().unwrap().keys().map(String::as_str).collect();
        keys.sort_unstable();
        assert_eq!(keys, ["kind", "mode", "name", "passed", "schema", "skipped"], "{m}");
    }
}
