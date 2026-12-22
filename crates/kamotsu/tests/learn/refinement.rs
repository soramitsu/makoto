//! All examples exercise x = 0. The proof must also cover unseen keys and
//! distinguish a genuine improvement from a possible opaque helper reply.
use super::{kamotsu, learn, report, success, Dir, Run};
use serde_json::{json, Value};
use std::{
    fs,
    path::{Path, PathBuf},
};

const MANIFEST: &str = r#"[package]
name = "refine"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"
[library]
modules = ["step"]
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
const BEHAVIORAL: &[&str] = &["behavioral", "--predicate", "step::better"];
const STRICT: &[&str] = &["strict", "--predicate", "step::better"];

// A timeout is None. Every successful read must return the requested key.
const RETRIEVAL: &str = r#"
fn valid(key: u8, file: u8) -> bool { file == key }
fn better(key: u8, a: Option<u8>, b: Option<u8>) -> bool {
    match b {
        Some(file) => valid(key, file),
        None => match a {
            Some(_) => false,
            None => true,
        },
    }
}
fn other(a: Option<u8>, b: Option<u8>) -> bool { true }
"#;

const SCALAR: &str = r#"
fn better(a: u8, b: u8) -> bool { b >= a }
fn smaller(a: u8, b: u8) -> bool { b <= a }
fn same_zero(a: u8, b: u8) -> bool { (a == 0) == (b == 0) }
fn hidden(x: u8) -> bool { false }
fn consult(a: u8, b: u8) -> bool { if hidden(a) { return false; } true }
fn wrong(a: u8, b: u8) -> u8 { b }
"#;

enum Case {
    Files,
    Bytes,
    Mutable,
}

fn fixture(tmp: &Dir, kind: Case, left: &str, right: &str) -> PathBuf {
    let pkg = tmp.path().join("source");
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::write(pkg.join("Kamotsu.toml"), MANIFEST).unwrap();
    let (arg, ret, input, example, yes, no, helpers) = match kind {
        Case::Files => (
            "u8",
            "Option<u8>",
            "x",
            "0",
            "Some(0)",
            "Some(1)",
            RETRIEVAL,
        ),
        Case::Bytes => ("u8", "u8", "x", "0", "0", "1", SCALAR),
        Case::Mutable => ("&mut u8", "u8", "old(x)", "0 => 0", "0", "1", SCALAR),
    };
    let mut src = helpers.to_owned();
    let mut spec = String::new();
    for (name, body) in [("exact", left), ("preview", right)] {
        let signature = format!("pub fn {name}(x: {arg}) -> {ret}");
        spec.push_str(&format!(
            "{signature} ensures {input} == 0 ==> result == {yes};
             example {name}({example}) == {yes};
             example {name}({example}) != {no};\n"
        ));
        src.push_str(&format!("{signature} {{ {body} }}\n"));
    }
    fs::write(pkg.join("src/step.spec.mkt"), spec).unwrap();
    fs::write(pkg.join("src/step.mkt"), src).unwrap();
    pkg
}

fn pinned(out: &Path, request: &[&str]) -> Run {
    let info = report(out, "step::exact", "step::preview");
    let digest = info["refinement"]["policy_digest"].as_str().unwrap();
    kamotsu(
        out,
        &[
            REPLAY,
            &["--expect-policy", digest, "--prove-refinement"],
            request,
        ]
        .concat(),
    )
}

fn prove(pkg: &Path, request: &[&str], out: &Path) -> Value {
    success(learn(pkg, &[COMPARE, request].concat(), out));
    let info = report(out, "step::exact", "step::preview");
    assert!(info.get("equivalence").is_none());
    let proof = &info["refinement"];
    assert_eq!(proof["status"], "proved");
    assert_eq!(proof["domain"], "all");
    assert_eq!(proof["mode"], request[0]);
    assert_eq!(
        proof["method"],
        format!("core-{}-refinement-v2", request[0])
    );
    success(kamotsu(out, REPLAY));
    success(pinned(out, request));
    info
}

fn refused(run: Run) {
    assert!(run.code != 0 && run.has_error("K0603"), "{}", run.summary());
}

fn reject(pkg: &Path, request: &[&str]) {
    let out = pkg.with_file_name("rejected");
    refused(learn(pkg, &[COMPARE, request].concat(), &out));
    assert!(!out.exists(), "{request:?}");
}

#[test]
fn retrieval_requires_a_valid_result_and_preserves_successes() {
    let tmp = Dir::new("retrieve");
    let misses = "if x == 0 { return Some(x); } None";
    let pkg = fixture(&tmp, Case::Files, misses, "Some(x)");
    let out = tmp.path().join("strict");
    let info = prove(&pkg, STRICT, &out);
    assert_eq!(info["refinement"]["predicates"], json!(["step::better"]));
    // Key zero already succeeds, so its all-zero encoding cannot witness a gain.
    let witness = &info["refinement"]["strict_witness"];
    assert!(!witness["set_bits"].as_array().unwrap().is_empty());
    let weak = tmp.path().join("weak");
    prove(&pkg, BEHAVIORAL, &weak);
    refused(pinned(&weak, &["behavioral", "--predicate", "step::other"]));
    prove(
        &pkg,
        &["timed", "--deadline", "2", "--predicate", "step::better"],
        &tmp.path().join("deadline"),
    );
    refused(kamotsu(&out, &["learn", "--check-equivalence"]));
    refused(pinned(&out, BEHAVIORAL));
    refused(pinned(&out, &["strict", "--predicate", "step::other"]));
    refused(pinned(&out, &["strict"]));
    for (field, value) in [
        ("predicates", json!(["step::other"])),
        ("predicate_digests", json!([])),
        (
            "strict_witness",
            json!({"encoding":"core-input-bits-v1","set_bits":[]}),
        ),
        ("mode", json!("behavioral")),
        ("domain", json!("all-success")),
        ("method", json!("core-state-semantic-v1")),
    ] {
        let mut changed = info.clone();
        changed["refinement"][field] = value;
        fs::write(out.join("learn.json"), changed.to_string()).unwrap();
        refused(kamotsu(&out, REPLAY));
    }
    fs::write(out.join("learn.json"), info.to_string()).unwrap();
    let path = out.join("src/step.mkt");
    let source = fs::read_to_string(&path).unwrap();
    fs::write(path, source.replace("file == key", "file == file")).unwrap();
    refused(kamotsu(&out, REPLAY));

    for (left, right) in [
        ("Some(x)", misses),
        (misses, "if x == 42 { return Some(0); } Some(x)"),
    ] {
        let pkg = fixture(&tmp, Case::Files, left, right);
        success(kamotsu(&pkg, &["test"]));
        reject(&pkg, BEHAVIORAL);
        reject(&pkg, STRICT);
    }
}

#[test]
fn strict_improvement_needs_a_real_input_even_with_opaque_calls() {
    let tmp = Dir::new("strict");
    let pkg = fixture(&tmp, Case::Bytes, "x", "x");
    prove(&pkg, BEHAVIORAL, &tmp.path().join("tie"));
    reject(&pkg, STRICT);
    // The helper actually returns false. There is a formal improvement for
    // one hypothetical reply, yet none that holds regardless of its reply.
    let pkg = fixture(
        &tmp,
        Case::Bytes,
        "if x == 0 { return 0; } if hidden(x) { return 1; } 0",
        "if x == 0 { return 0; } if hidden(x) { return 2; } 0",
    );
    prove(&pkg, BEHAVIORAL, &tmp.path().join("opaque"));
    reject(&pkg, STRICT);
    // A comparison cannot inspect the helper's implementation via its predicate.
    reject(&pkg, &["behavioral", "--predicate", "step::consult"]);
}

#[test]
fn deadlines_and_pointwise_costs_make_different_claims() {
    let tmp = Dir::new("cost");
    let slow = "if x == 0 { return 0; } let y = x + 0; y";
    let pkg = fixture(&tmp, Case::Bytes, slow, "x");
    let cost = tmp.path().join("cost");
    let info = prove(&pkg, &["cost"], &cost);
    assert_eq!(info["refinement"]["metrics"], json!(["steps"]));
    assert_eq!(info["refinement"]["candidate_maximum"]["steps"], 1);
    assert_eq!(info["refinement"]["teacher_maximum"]["steps"], 4);
    refused(pinned(&cost, &["cost", "--metric", "branches"]));
    let metrics = &["pareto", "--metric", "steps", "--metric", "branches"];
    prove(&pkg, metrics, &tmp.path().join("metrics"));
    prove(
        &pkg,
        &["timed", "--deadline", "1"],
        &tmp.path().join("faster"),
    );

    let pkg = fixture(&tmp, Case::Bytes, "x", slow);
    reject(&pkg, &["cost", "--metric", "steps"]);
    reject(&pkg, &["cost", "--metric", "branches"]);
    reject(&pkg, &["timed", "--deadline", "1"]);
    let out = tmp.path().join("timed");
    prove(&pkg, &["timed", "--deadline", "100"], &out);
    refused(pinned(&out, &["timed", "--deadline", "101"]));
    let pkg = fixture(&tmp, Case::Bytes, slow, "0");
    reject(&pkg, &["cost"]);
    reject(&pkg, metrics);
    reject(&pkg, &["timed", "--deadline", "100"]);

    // Both maxima are four steps. Only x = 0 regresses from three to four.
    let pkg = fixture(
        &tmp,
        Case::Bytes,
        "if x == 0 { return x; } x + 0",
        "if x == 0 { return x + 0; } x",
    );
    reject(&pkg, &["cost"]);
    reject(&pkg, &["timed", "--deadline", "3"]);
}

#[test]
fn pareto_requires_every_objective_and_a_strict_improvement() {
    let tmp = Dir::new("pareto");
    let both = &[
        "pareto",
        "--predicate",
        "step::better",
        "--predicate",
        "step::same_zero",
    ];
    let mixed = &[
        "pareto",
        "--predicate",
        "step::better",
        "--metric",
        "branches",
    ];
    let a = "if x == 0 { return 0; } 1";
    let b = "if x == 0 { return 0; } 2";
    let pkg = fixture(&tmp, Case::Bytes, a, b);
    prove(&pkg, both, &tmp.path().join("both"));
    prove(&pkg, mixed, &tmp.path().join("mixed"));
    reject(
        &pkg,
        &[
            "pareto",
            "--predicate",
            "step::better",
            "--predicate",
            "step::smaller",
        ],
    );
    let pkg = fixture(&tmp, Case::Bytes, a, a);
    reject(&pkg, both);
    reject(&pkg, mixed);
    let pkg = fixture(&tmp, Case::Bytes, "0", b);
    prove(&pkg, STRICT, &tmp.path().join("quality"));
    reject(&pkg, mixed);
}

#[test]
fn mutable_state_remains_part_of_every_refinement() {
    let tmp = Dir::new("mutable");
    let pkg = fixture(
        &tmp,
        Case::Mutable,
        "x",
        "if x == 0 { return 0; } let y = x; x = 0; y",
    );
    success(kamotsu(&pkg, &["test"]));
    reject(&pkg, BEHAVIORAL);
    reject(&pkg, &["timed", "--deadline", "100"]);
    let pkg = fixture(&tmp, Case::Mutable, "x = x; x", "x");
    let proof = prove(
        &pkg,
        &["cost", "--metric", "writes"],
        &tmp.path().join("writes"),
    );
    assert_eq!(proof["refinement"]["mutable_parameters"], json!([0]));
    let pkg = fixture(&tmp, Case::Mutable, "x", "x = x; x");
    reject(&pkg, &["cost", "--metric", "writes"]);
}

#[test]
fn incomplete_or_mixed_requests_publish_nothing() {
    let tmp = Dir::new("refine-options");
    let pkg = fixture(&tmp, Case::Bytes, "x", "x");
    for request in [
        &["unknown"][..],
        &["behavioral"],
        &["behavioral", "--predicate", "step::wrong"],
        &["behavioral", "--predicate", "step::missing"],
        &["strict"],
        &["timed"],
        &["timed", "--deadline", "0"],
        &["cost", "--metric", "unsupported"],
        &["cost", "--prove-equivalent", "all"],
        &["cost", "--equivalence", "return-value"],
        &["cost", "--semantic"],
        &["pareto", "--metric", "steps"],
        &["pareto", "--metric", "steps", "--metric", "steps"],
    ] {
        reject(&pkg, request);
    }
}

#[test]
fn trusted_policy_survives_candidate_edits_and_rejects_fresh_weaker_proofs() {
    let tmp = Dir::new("refine-pin");
    let old = "if x == 0 { return Some(x); } None";
    let pkg = fixture(&tmp, Case::Files, old, "Some(x)");
    let out = tmp.path().join("reviewed");
    let approved = prove(&pkg, STRICT, &out);
    let pin = approved["refinement"]["policy_digest"].as_str().unwrap();
    let check = [REPLAY, &["--expect-policy", pin]].concat();
    success(kamotsu(&out, &check));
    refused(kamotsu(
        &out,
        &[REPLAY, &["--prove-refinement"], STRICT].concat(),
    ));
    let alt = fixture(&tmp, Case::Files, old, "if x == 3 { return None; } Some(x)");
    success(learn(
        &alt,
        &[COMPARE, STRICT, &["--expect-policy", pin]].concat(),
        &tmp.path().join("other"),
    ));
    let bad = fixture(
        &tmp,
        Case::Files,
        old,
        "if x == 42 { return Some(0); } Some(x)",
    );
    let failure = learn(&bad, &[COMPARE, STRICT].concat(), &tmp.path().join("bad"));
    assert!(
        failure.summary().contains("inputs [42]"),
        "{}",
        failure.summary()
    );
    refused(failure);
    let src = bad.join("src/step.mkt");
    fs::write(
        &src,
        fs::read_to_string(&src)
            .unwrap()
            .replace("file == key", "file == file"),
    )
    .unwrap();
    let forged = tmp.path().join("weaker");
    prove(&bad, STRICT, &forged);
    refused(kamotsu(&forged, &check));
    reject(&bad, &[STRICT, &["--expect-policy", pin]].concat());
}

#[test]
fn deadlines_are_absolute_and_recovery_requires_a_witness() {
    let tmp = Dir::new("absolute-deadline");
    let slow = "if x == 0 {return 0;} let y=x + 0; y";
    let slower = "if x == 0 {return 0;} let y=x + 0; let z=y + 0; z";
    let pkg = fixture(&tmp, Case::Bytes, slow, slower);
    reject(&pkg, &["timed", "--deadline", "1"]);
    let recover = ["timed", "--deadline", "1", "--deadline-policy", "improve"];
    let pkg = fixture(&tmp, Case::Bytes, slow, "x");
    let info = prove(&pkg, &recover, &tmp.path().join("recover"));
    assert!(info["refinement"]["deadline_witness"]["inputs"].is_array());
    let pkg = fixture(&tmp, Case::Bytes, "x", "x");
    reject(&pkg, &recover);
}

#[test]
fn pareto_rejects_extensionally_equal_objectives() {
    let tmp = Dir::new("pareto-alias");
    let pkg = fixture(&tmp, Case::Bytes, "0", "x");
    let path = pkg.join("src/step.mkt");
    let source = fs::read_to_string(&path).unwrap();
    for body in ["b >= a", "a <= b", "if b < a { return false; } true"] {
        fs::write(
            &path,
            format!("{source}\nfn alias(a: u8,b: u8)->bool {{ {body} }}\n"),
        )
        .unwrap();
        success(kamotsu(&pkg, &["test"]));
        reject(
            &pkg,
            &[
                "pareto",
                "--predicate",
                "step::better",
                "--predicate",
                "step::alias",
            ],
        );
    }
}
