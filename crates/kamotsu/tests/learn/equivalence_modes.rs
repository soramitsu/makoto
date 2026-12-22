//! Each comparison requests a particular proof and replays that exact claim.
use super::{kamotsu, learn, report, same_file, success, Dir};
use serde_json::{json, Value};
use std::{
    fs,
    path::{Path, PathBuf},
};

const MANIFEST: &str = r#"[package]
name = "modes"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"
[library]
modules = ["step"]
"#;

const ARGS: &[&str] = &[
    "--compare",
    "--item",
    "step::exact",
    "--as",
    "step::preview",
    "--prove-equivalent",
    "all",
];
const REPLAY: &[&str] = &["learn", "--check-equivalence"];

fn fixture(tmp: &Dir, mutable: bool, left: &str, right: &str) -> PathBuf {
    let pkg = tmp.path().join("source");
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::write(pkg.join("Kamotsu.toml"), MANIFEST).unwrap();
    // The sealed examples cover only the idle input. No difference on the
    // other inputs can be found by checking those examples alone.
    let mut spec = String::new();
    let mut src = String::new();
    let (arg, condition, example) = if mutable {
        spec.push_str(
            "#[derive(Copy)] pub struct Inner { bytes: [u8; 2] }
             #[derive(Copy)] pub struct State { flag: bool, inner: Inner }\n",
        );
        let state = "State { flag: true, inner: Inner { bytes: [0; 2] } }";
        (
            "s: &mut State",
            "old(s).flag",
            format!("{state} => {state}"),
        )
    } else {
        ("x: u8", "x == 0", "0".to_owned())
    };
    for (name, body) in [("exact", left), ("preview", right)] {
        let signature = format!("pub fn {name}({arg}) -> u8");
        spec.push_str(&format!(
            "{signature} ensures {condition} ==> result == 0;
             example {name}({example}) == 0;
             example {name}({example}) != 1;\n"
        ));
        src.push_str(&format!("{signature} {{ {body} }}\n"));
    }
    fs::write(pkg.join("src/step.spec.mkt"), spec).unwrap();
    fs::write(pkg.join("src/step.mkt"), src).unwrap();
    pkg
}

fn prove(pkg: &Path, mode: &str, extra: &[&str], out: &Path) -> Value {
    success(learn(
        pkg,
        &[ARGS, &["--equivalence", mode], extra].concat(),
        out,
    ));
    let record = report(out, "step::exact", "step::preview");
    let proof = &record["equivalence"];
    assert_eq!(proof["status"], "proved");
    assert_eq!(proof["domain"], "all");
    if mode != "full-state" {
        assert_eq!(proof["mode"], mode);
    }
    success(kamotsu(out, REPLAY));
    record
}

fn reject(pkg: &Path, extra: &[&str], out: &Path) {
    let run = learn(pkg, &[ARGS, extra].concat(), out);
    assert!(
        run.code != 0 && run.has_error("K0603"),
        "{extra:?}: {}",
        run.summary()
    );
    assert!(!out.exists(), "{extra:?}");
}

#[test]
fn executable_comparisons_require_the_selected_method() {
    let one = "let mut i = 0u8; while i < x invariant i <= x decreases x - i { i += 1; } i";
    let two = "let mut i = 0u8; while i < x invariant i <= x decreases x - i {
                   i += 1; if i < x { i += 1; }
               } i";
    for (mode, method, left, right) in [
        ("syntactic", "core-identity-v1", "x", "x"),
        ("scalar", "core-scalar-v1", "x + 0", "x"),
        (
            "control-flow",
            "core-control-v1",
            "if x == 0 { return 0; } 1",
            "if x > 0 { return 1; } 0",
        ),
        ("loop", "core-loop-v1", one, two),
    ] {
        let tmp = Dir::new(mode);
        let pkg = fixture(&tmp, false, left, right);
        let info = prove(&pkg, mode, &[], &tmp.path().join("proved"));
        assert_eq!(info["equivalence"]["method"], method);
        if mode == "loop" {
            assert_eq!(info["equivalence"]["candidate_unrolls"], 1);
        }
        // A semantically valid rewrite must not pass a stricter request.
        if mode == "scalar" {
            reject(
                &pkg,
                &["--equivalence", "syntactic"],
                &tmp.path().join("bad"),
            );
        }
    }
}

#[test]
fn automatic_comparison_cannot_skip_replay_by_removing_selection() {
    let tmp = Dir::new("auto-selection");
    let pkg = fixture(&tmp, false, "x", "x");
    let out = tmp.path().join("auto");
    success(learn(&pkg, ARGS, &out));
    success(kamotsu(&out, REPLAY));
    let mut info = report(&out, "step::exact", "step::preview");
    info.as_object_mut().unwrap().remove("selection");
    fs::write(out.join("learn.json"), info.to_string()).unwrap();
    let run = kamotsu(&out, REPLAY);
    assert!(run.code != 0 && run.has_error("K0603"), "{}", run.summary());
}

#[test]
fn structural_normalization_and_full_state_are_distinct_proofs() {
    let tmp = Dir::new("structural");
    let pkg = fixture(
        &tmp,
        true,
        "if s.flag { return 0; } s.flag = true; 1",
        "if !s.flag { s.flag = true; return 1; } 0",
    );
    let normalized = prove(&pkg, "structural", &[], &tmp.path().join("structural"));
    assert_eq!(normalized["equivalence"]["method"], "core-state-v1");
    assert_eq!(normalized["equivalence"]["candidate_inverted_guards"], 1);
    let out = tmp.path().join("full");
    let full = prove(&pkg, "full-state", &[], &out);
    assert_eq!(full["equivalence"]["method"], "core-state-semantic-v1");
    assert_eq!(full["equivalence"]["mutable_parameters"], json!([0]));
    success(kamotsu(
        &out,
        &[REPLAY, &["--equivalence", "full-state"]].concat(),
    ));
    let legacy = tmp.path().join("legacy");
    success(learn(&pkg, &[ARGS, &["--semantic"]].concat(), &legacy));
    same_file(&out, &legacy, "learn.json");
}

const LEFT: &str = "if s.flag { return 0; } s.inner.bytes[0] = 1; 1";
const RIGHT: &str = "if s.flag { return 0; } s.inner.bytes[0] = 2; 1";

#[test]
fn a_hidden_mutation_requires_an_explicitly_weaker_claim() {
    let tmp = Dir::new("observations");
    let pkg = fixture(&tmp, true, LEFT, RIGHT);
    let bad = tmp.path().join("rejected");
    reject(&pkg, &[], &bad);
    reject(&pkg, &["--equivalence", "full-state"], &bad);
    reject(&pkg, &["--equivalence", "structural"], &bad);
    let returns = prove(&pkg, "return-value", &[], &tmp.path().join("return"));
    assert_eq!(returns["equivalence"]["method"], "core-return-value-v1");
    assert_eq!(
        returns["equivalence"]["ignored_mutable_parameters"],
        json!([0])
    );
    let out = tmp.path().join("observed");
    let report = prove(
        &pkg,
        "observational",
        &["--observe", "0.flag", "--observe", "0.inner.bytes.1"],
        &out,
    );
    assert_eq!(report["equivalence"]["method"], "core-observational-v1");
    assert_eq!(
        report["equivalence"]["observations"],
        json!(["0.flag", "0.inner.bytes.1"])
    );
    let pinned = [
        REPLAY,
        &["--equivalence", "observational", "--observe", "0.flag"],
    ]
    .concat();
    success(kamotsu(
        &out,
        &[&pinned[..], &["--observe", "0.inner.bytes.1"]].concat(),
    ));
    // Even a valid claim is insufficient if the consumer requires another scope.
    for args in [
        pinned,
        [REPLAY, &["--equivalence", "full-state"]].concat(),
        [REPLAY, &["--equivalence", "return-value"]].concat(),
    ] {
        let run = kamotsu(&out, &args);
        assert!(run.code != 0 && run.has_error("K0603"), "{}", run.summary());
    }
    for path in [
        "0",
        "0.inner",
        "0.inner.bytes.0",
        "0.inner.bytes.2",
        "0.missing",
        "1",
    ] {
        reject(
            &pkg,
            &["--equivalence", "observational", "--observe", path],
            &bad,
        );
    }

    // Even deleting a true observation changes the recorded claim.
    for (field, value) in [
        ("observations", json!(["0.flag"])),
        ("observations", json!(["0.inner.bytes.0"])),
        ("mode", json!("full-state")),
    ] {
        let mut changed = report.clone();
        changed["equivalence"][field] = value;
        fs::write(out.join("learn.json"), changed.to_string()).unwrap();
        let replay = kamotsu(&out, REPLAY);
        assert!(
            replay.code != 0 && replay.has_error("K0603"),
            "{}",
            replay.summary()
        );
    }
}

#[test]
fn partial_observations_still_require_equal_returns_and_cannot_enable_tuning() {
    let tmp = Dir::new("mode-options");
    let pkg = fixture(
        &tmp,
        true,
        LEFT,
        "if s.flag { return 0; } s.inner.bytes[0] = 1; 2",
    );
    let bad = tmp.path().join("bad");
    success(kamotsu(&pkg, &["test"]));
    reject(&pkg, &["--equivalence", "return-value"], &bad);
    reject(
        &pkg,
        &["--equivalence", "observational", "--observe", "0.flag"],
        &bad,
    );

    let pkg = fixture(&tmp, true, LEFT, LEFT);
    fs::write(pkg.join("rows.json"), "[[1,0,0]]").unwrap();
    for extra in [
        &["--equivalence", "observational"][..],
        &["--equivalence", "unknown"],
        &["--equivalence", "scalar"],
        &["--equivalence", "return-value", "--observe", "0"],
        &["--equivalence", "return-value", "--semantic"],
        &[
            "--equivalence",
            "full-state",
            "--equivalence",
            "return-value",
        ],
        &["--observe", "0.flag"],
        &[
            "--equivalence",
            "return-value",
            "--inputs",
            "rows.json",
            "--selection",
            "native",
            "--optimize",
            "latency",
        ],
    ] {
        reject(&pkg, extra, &bad);
    }
}
