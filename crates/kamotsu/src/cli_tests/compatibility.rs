use super::*;
use std::path::PathBuf;

pub(super) fn record(mut path: PathBuf, outcome: &Value) -> PathBuf {
    for key in ["from", "to", "certificate"] {
        path.push(
            outcome[key]
                .as_str()
                .unwrap()
                .strip_prefix("sha256:")
                .unwrap(),
        );
    }
    path.join("record.json")
}

fn compare(root: &Path, from: &str, to: &str, code: i32) -> Value {
    let issued = run(
        root,
        &["compat", "--from", from, "--to", to, "--cert-dir", "certs"],
        code,
    );
    let result = issued.get("compat");
    if code == 3 {
        assert_eq!(result["verdict"], "unknown");
        assert!(result["certificate"].is_null());
        assert!(!result["open"].as_array().unwrap().is_empty());
    } else {
        let path = record(root.join("certs"), result);
        let checked = run(
            root,
            &[
                "compat",
                "--from",
                from,
                "--to",
                to,
                "--replay",
                path.to_str().unwrap(),
            ],
            code,
        );
        let replayed = checked.get("compat");
        assert_eq!(replayed["replayed"], true);
        for key in ["verdict", "certificate", "break", "narrowed"] {
            assert_eq!(replayed[key], result[key]);
        }
    }
    result.clone()
}

#[test]
fn reversing_a_narrower_result_contract_produces_a_replayable_counterexample() {
    let tmp = Scratch::new();
    let root = &tmp.0;
    for (name, post) in [("wide", "result <= 2"), ("narrow", "result == 1")] {
        let dir = root.join(name);
        library(&dir, "api", "", "pub fn choice() -> u8 { 1 }\n");
        fs::write(dir.join("src/api.spec.mkt"),format!("pub fn choice() -> u8 ensures {post};\nexample choice() == 1;\nexample choice() != 3;\n")).unwrap();
    }
    let green = compare(root, "wide", "narrow", 0);
    assert_eq!(green["narrowed"], json!(["api/api::choice"]));
    let red = compare(root, "narrow", "wide", 1);
    assert_eq!(red["break"]["rule"], "outcome");
    let value: u8 = red["break"]["bindings"][0]
        .as_str()
        .unwrap()
        .parse()
        .unwrap();
    assert!(value <= 2 && value != 1);

    // A compatible verdict must still replay every referenced proof object.
    let path = record(root.join("certs"), &green);
    let saved: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    let row = saved["goals"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row[0] == "comparison")
        .unwrap();
    let file = path
        .parent()
        .unwrap()
        .join("evidence")
        .join(row[3].as_str().unwrap().strip_prefix("sha256:").unwrap());
    fs::write(file, b"changed").unwrap();
    let denied = run(
        root,
        &[
            "compat",
            "--from",
            "wide",
            "--to",
            "narrow",
            "--replay",
            path.to_str().unwrap(),
        ],
        1,
    );
    assert_eq!(denied.get("diagnostic")["code"], "K0211");
    assert!(!denied.0.iter().any(|v| v["kind"] == "compat"));
}

#[test]
fn entry_and_exit_values_are_distinct_in_a_mutable_slice_counterexample() {
    let tmp = Scratch::new();
    let root = &tmp.0;
    for (name, post) in [("old", "ensures s == old(s)"), ("new", "")] {
        let dir = root.join(name);
        library(&dir, "api", "", "pub fn keep(s: &mut [u8]) -> u8 { 0 }\n");
        fs::write(dir.join("src/api.spec.mkt"),format!("pub fn keep(s: &mut [u8]) -> u8 ensures result == 0 {post};\nexample keep([] => []) == 0;\nexample keep([] => []) != 1;\n")).unwrap();
    }
    let red = compare(root, "old", "new", 1);
    assert_eq!(red["break"]["rule"], "outcome");
    let tuple = red["break"]["bindings"].as_array().unwrap();
    assert_eq!(tuple[1], "0");
    assert_eq!(
        tuple[0].as_array().unwrap().len(),
        tuple[2].as_array().unwrap().len()
    );
    assert_ne!(tuple[0], tuple[2]);
}

#[test]
fn a_private_layout_change_is_open_but_removing_a_public_field_is_a_break() {
    let tmp = Scratch::new();
    let root = &tmp.0;
    for (name, decl) in [
        ("old", "pub n: u8, hidden: bool"),
        ("layout", "pub n: u8, hidden: u16"),
        ("private", "n: u8, hidden: bool"),
    ] {
        library(
            &root.join(name),
            "api",
            "",
            &format!("pub struct Handle {{ {decl} }}\n"),
        );
    }
    let open = compare(root, "old", "layout", 3);
    assert!(open["open"]
        .as_array()
        .unwrap()
        .iter()
        .any(|r| r["rule"] == "representation"));
    let red = compare(root, "old", "private", 1);
    assert_eq!(red["break"]["rule"], "field-access/n");
}

#[test]
fn a_changed_spec_helper_must_qualify_before_its_semantic_break_can_be_issued() {
    let tmp = Scratch::new();
    let root = &tmp.0;
    let old =
        "spec fn offset(x: int) -> int { x + 1 }\npub spec fn price(x: int) -> int { offset(x) }\n";
    let new = old.replace("x + 1", "x + 2");
    library(&root.join("new"), "api", "", &new);
    library(
        &root.join("old"),
        "api",
        "",
        &format!("{old}fn local() -> u8 ensures result == 1 {{ 0 }}\n"),
    );
    let open = compare(root, "old", "new", 3);
    assert!(open["open"]
        .as_array()
        .unwrap()
        .iter()
        .any(|r| r["rule"] == "qualification"));
    fs::write(root.join("old/src/api.mkt"), old).unwrap();
    let red = compare(root, "old", "new", 1);
    assert!(red["break"]["item"]
        .as_str()
        .unwrap()
        .ends_with("api::price"));
    assert!(red["break"]["bindings"].is_array());
}
