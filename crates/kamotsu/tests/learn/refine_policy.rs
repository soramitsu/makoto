//! The examples pin only the zero input. All stronger claims in this suite
//! must follow from symbolic comparison and replay of the selected policy.
use super::{kamotsu, learn, report, success, Dir, Run};
use serde_json::{json, Value};
use std::{
    fs,
    path::{Path, PathBuf},
};

const MANIFEST: &str = r#"[package]
name = "policy"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"
[library]
modules = ["step"]
"#;

const HELPERS: &str = r#"
fn better(a: u8, b: u8) -> bool { b >= a }
fn tied(a: u8, b: u8) -> bool { true }
fn same(a: u8, b: u8) -> bool { a == b }
fn hole(a: u8, b: u8) -> bool { if a == 42 { return false; } a == b }
fn chain(a: u8, b: u8) -> bool {
    if a == b { return true; }
    if a == 1 { return b == 2; }
    if a == 2 { return b == 3; }
    false
}
fn middle(x: u8) -> u8 { if x == 0 { return 0; } 2 }
fn work(x: u8) -> u8 { x }
"#;

const COMPARE: &[&str] = &[
    "--compare",
    "--item",
    "step::exact",
    "--as",
    "step::preview",
    "--prove-refinement",
];
const REPLAY: &[&str] = &["learn", "--check-refinement"];

fn fixture(tmp: &Dir, mutable: bool, left: &str, right: &str) -> PathBuf {
    let pkg = tmp.path().join("source");
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::write(pkg.join("Kamotsu.toml"), MANIFEST).unwrap();
    let (params, input, example) = if mutable {
        ("x: &mut u8, y: &mut u8", "old(x)", "0 => 0, 0 => 0")
    } else {
        ("x: u8", "x", "0")
    };
    let mut src = HELPERS.to_owned();
    let mut spec = String::new();
    for (name, body) in [("exact", left), ("preview", right)] {
        let sig = format!("pub fn {name}({params}) -> u8");
        spec.push_str(&format!(
            "{sig} ensures {input} == 0 ==> result == 0;
             example {name}({example}) == 0;
             example {name}({example}) != 1;\n"
        ));
        src.push_str(&format!("{sig} {{ if x == 0 {{ return 0; }} {body} }}\n"));
    }
    fs::write(pkg.join("src/step.spec.mkt"), spec).unwrap();
    fs::write(pkg.join("src/step.mkt"), src).unwrap();
    pkg
}

fn proved(pkg: &Path, request: &[&str], out: &Path) -> Value {
    success(learn(pkg, &[COMPARE, request].concat(), out));
    let info = report(out, "step::exact", "step::preview");
    assert_eq!(info["refinement"]["status"], "proved");
    success(kamotsu(out, REPLAY));
    info
}

fn refused(run: Run) {
    assert!(run.code != 0 && run.has_error("K0603"), "{}", run.summary());
}

fn rejected(pkg: &Path, request: &[&str]) {
    let out = pkg.with_file_name("rejected");
    refused(learn(pkg, &[COMPARE, request].concat(), &out));
    assert!(!out.exists(), "{request:?}");
}

#[test]
fn order_laws_cover_unreachable_outcomes_and_distinguish_ties() {
    let tmp = Dir::new("refine-orders");
    // Both entries always return zero. Every predicate below agrees on
    // that pair, even the ones failing a law elsewhere.
    let pkg = fixture(&tmp, false, "0", "0");
    for (law, good, bad) in [
        ("preorder", "step::same", "step::hole"),
        ("partial-order", "step::same", "step::tied"),
        ("total-preorder", "step::tied", "step::same"),
        ("total-order", "step::better", "step::tied"),
    ] {
        let info = proved(
            &pkg,
            &["behavioral", "--laws", law, "--predicate", good],
            &tmp.path().join(law),
        );
        assert_eq!(info["refinement"]["laws"], law);
        rejected(&pkg, &["behavioral", "--laws", law, "--predicate", bad]);
    }
    rejected(
        &pkg,
        &[
            "behavioral",
            "--predicate",
            "step::chain",
            "--laws",
            "preorder",
        ],
    );
}

#[test]
fn composition_checks_each_edge_and_certifies_transitivity() {
    let tmp = Dir::new("refine-via");
    let pkg = fixture(&tmp, false, "1", "3");
    let out = tmp.path().join("proved");
    let args = [
        "behavioral",
        "--via",
        "step::middle",
        "--predicate",
        "step::better",
    ];
    let mut info = proved(&pkg, &args, &out);
    let proof = &mut info["refinement"];
    assert_eq!(proof["laws"], "preorder");
    assert_eq!(proof["via"][0]["entry"], "step::middle");
    let edges = proof["composition"].as_array_mut().unwrap();
    assert_eq!(edges.len(), 2);
    assert_eq!(edges[0]["from"], "step::exact");
    assert_eq!(edges[0]["to"], "step::middle");
    assert_eq!(edges[1]["from"], "step::middle");
    assert_eq!(edges[1]["to"], "step::preview");
    edges.swap(0, 1);
    fs::write(out.join("learn.json"), info.to_string()).unwrap();
    refused(kamotsu(&out, REPLAY));

    // Both 1 -> 2 and 2 -> 3 hold, yet 1 -> 3 fails.
    rejected(
        &pkg,
        &[
            "behavioral",
            "--via",
            "step::middle",
            "--predicate",
            "step::chain",
        ],
    );
    // The endpoints agree. The second edge is a regression.
    let pkg = fixture(&tmp, false, "1", "1");
    rejected(&pkg, &args);
}

#[test]
fn a_state_predicate_relaxes_only_the_selected_mutable_argument() {
    let tmp = Dir::new("refine-state-policy");
    let left = "x=1; 0";
    let pkg = fixture(&tmp, true, left, "x=2; 0");
    let strict = ["strict", "--state-predicate", "0=step::better"];
    let weak = ["behavioral", "--state-predicate", "0=step::better"];
    let info = proved(&pkg, &strict, &tmp.path().join("strict"));
    let proof = &info["refinement"];
    assert_eq!(proof["result_comparison"], "equal");
    assert_eq!(proof["state_predicates"][0]["parameter"], 0);
    assert_eq!(proof["state_predicates"][0]["predicate"], "step::better");
    assert!(proof["strict_witness"]["set_bits"].is_array());
    for right in ["x=2; 1", "x=2; y=0; 0", "x=0; 0"] {
        let pkg = fixture(&tmp, true, left, right);
        rejected(&pkg, &weak);
    }
    let pkg = fixture(&tmp, true, left, left);
    proved(&pkg, &weak, &tmp.path().join("tie"));
    rejected(&pkg, &strict);
}

#[test]
fn every_resource_metric_charges_statements_and_opaque_calls() {
    let tmp = Dir::new("refine-resources");
    let slow = "let y=x +% 0; work(y)";
    let fast = "work(x)";
    let pkg = fixture(&tmp, false, slow, fast);
    let model = tmp.path().join("target.json");
    let file = model.to_str().unwrap();
    let base = json!({
        "target": "test-device",
        "statement": {"nanoseconds": 2, "memory_bytes": 3, "allocations": 5, "io_bytes": 7},
        "calls": {"step::work": {"nanoseconds": 11, "memory_bytes": 13, "allocations": 17, "io_bytes": 19}}
    });
    // The nonzero path of the candidate executes four Core statements
    // including the opaque call. Its additional charge must occur once.
    for (metric, bound) in [
        ("nanoseconds", 19),
        ("memory_bytes", 25),
        ("allocations", 37),
        ("io_bytes", 47),
    ] {
        let args = ["cost", "--metric", metric, "--resources", file];
        let mut target = base.clone();
        target["limits"][metric] = json!(bound);
        fs::write(&model, target.to_string()).unwrap();
        let info = proved(&pkg, &args, &tmp.path().join(metric));
        assert_eq!(info["refinement"]["metrics"], json!([metric]));
        assert_eq!(info["refinement"]["candidate_maximum"][metric], bound);
        assert_eq!(info["refinement"]["resources"]["target"], "test-device");
        assert_eq!(info["refinement"]["resources"]["limits"][metric], bound);
        target["limits"][metric] = json!(bound - 1);
        fs::write(&model, target.to_string()).unwrap();
        rejected(&pkg, &args);
    }
    let args = ["cost", "--metric", "nanoseconds", "--resources", file];
    let mut missing = base.clone();
    missing["calls"] = json!({});
    fs::write(&model, missing.to_string()).unwrap();
    rejected(&pkg, &args);
    fs::write(&model, base.to_string()).unwrap();
    let slower = fixture(&tmp, false, fast, slow);
    rejected(&slower, &args);
}

#[test]
fn one_strict_link_suffices_but_a_chain_of_ties_stays_weak() {
    let tmp = Dir::new("refine-strict-chain");
    let args = [
        "strict",
        "--via",
        "step::middle",
        "--predicate",
        "step::better",
    ];
    for (name, left, right) in [("first", "1", "2"), ("second", "2", "3")] {
        let pkg = fixture(&tmp, false, left, right);
        let info = proved(&pkg, &args, &tmp.path().join(name));
        assert!(info["refinement"]["strict_witness"]["inputs"].is_array());
    }
    let pkg = fixture(&tmp, false, "2", "2");
    rejected(&pkg, &args);
    let pkg = fixture(&tmp, false, "let y=x +% 0; 2", "2");
    let timed = [
        "timed",
        "--via",
        "step::middle",
        "--deadline",
        "3",
        "--deadline-policy",
        "improve",
    ];
    let info = proved(&pkg, &timed, &tmp.path().join("deadline-chain"));
    assert!(info["refinement"]["deadline_witness"]["inputs"].is_array());
}
