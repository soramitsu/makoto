//! Exercise proof-guided search without depending on the host's fastest schedule.
mod common;

use common::{kamotsu_without_lean as kamotsu, Dir};
use std::{fs, path::PathBuf};

const SOURCE: &str = r#"fn advance(x: &mut u8) { x = x +% 1; }

pub fn exact(x: &mut u8, idle: bool, paused: bool) -> u8 {
    if idle { return 0; }
    if paused { return 0; }
    advance(&mut x);
    0
}

pub fn preview(x: &mut u8, idle: bool, paused: bool) -> u8 { 0 }
"#;

fn fixture(tmp: &Dir) -> PathBuf {
    let pkg = tmp.path().join("source");
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::write(
        pkg.join("Kamotsu.toml"),
        r#"[package]
name = "transitions"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"
[library]
modules = ["step"]
"#,
    )
    .unwrap();
    let mut spec = String::new();
    for name in ["exact", "preview"] {
        spec.push_str(&format!(
            "pub fn {name}(x: &mut u8, idle: bool, paused: bool) -> u8 ensures result == 0;
             example {name}(7 => 7, true, false) == 0;
             example {name}(7 => 7, true, false) != 1;\n"
        ));
    }
    fs::write(pkg.join("src/step.spec.mkt"), spec).unwrap();
    fs::write(pkg.join("src/step.mkt"), SOURCE).unwrap();
    // Both the placeholder and the real transition fit every timing row.
    // Only the all-input proof requires the opaque write on the active path.
    fs::write(pkg.join("rows.json"), "[[7,1,0],[9,0,1]]").unwrap();
    pkg
}

const ARGS: &[&str] = &[
    "learn",
    "--superoptimize",
    "--opaque-callees",
    "--item",
    "step::exact",
    "--as",
    "step::preview",
    "--prove-equivalent",
    "all",
    "--equivalence",
    "full-state",
    "--inputs",
    "rows.json",
    "--optimize",
    "latency",
    "--selection",
    "native",
    "--search-budget",
    "3",
    "--confidence",
    "95",
    "--out",
    "../result",
];

#[cfg(any(target_os = "macos", target_os = "linux"))]
#[test]
fn bounded_search_only_times_proved_candidates_and_replays_without_timings() {
    use serde_json::{json, Value};

    let tmp = Dir::new("superoptimize");
    let pkg = fixture(&tmp);
    let run = kamotsu(&pkg, ARGS);
    assert_eq!(run.code, 0, "{}\n{}", run.summary(), run.stderr);
    assert_eq!(
        fs::read_to_string(pkg.join("src/step.mkt")).unwrap(),
        SOURCE
    );

    let out = tmp.path().join("result");
    let read = |file: &str| -> Value {
        serde_json::from_slice(&fs::read(out.join(file)).unwrap()).unwrap()
    };
    let search = read("synthesis.json");
    assert_eq!(search["selection_rule"]["compiler_profile"], "release");
    assert_eq!(search["selection_rule"]["tuning"]["selected"], 0);
    let attempts = search["attempts"].as_array().unwrap();
    assert!((2..=4).contains(&attempts.len()));
    assert_eq!(attempts[0]["family"], "baseline");
    assert_eq!(attempts[0]["accepted"], true);
    for (index, attempt) in attempts.iter().enumerate() {
        if index > 0 {
            let parent = attempt["parent"].as_u64().unwrap() as usize;
            assert!(parent < index);
            assert_eq!(attempts[parent]["accepted"], true);
        }
        if attempt["accepted"] == false {
            assert!(attempt.get("native").is_none());
            continue;
        }
        let report = &attempt["report"];
        assert_eq!(attempt["native"]["flags"], attempts[0]["native"]["flags"]);
        assert!(!attempt["native"]["flags"]
            .as_array()
            .unwrap()
            .contains(&json!("-mllvm")));
        assert_eq!(report["proof"]["assumptions"], 0);
        let proof = &report["equivalence"];
        assert_eq!(proof["method"], "core-state-semantic-v1");
        assert_eq!(proof["domain"], "all");
        assert_eq!(proof["mutable_parameters"], json!([0]));
        assert_eq!(proof["opaque_helpers"], json!(["step::advance"]));
    }
    let winner = search["selected_attempt"].as_u64().unwrap() as usize;
    assert_eq!(attempts[winner]["accepted"], true);
    assert_eq!(attempts[winner]["report"], read("learn.json"));
    fs::remove_file(out.join("synthesis.json")).unwrap();
    let replay = [
        "learn",
        "--check-equivalence",
        "--equivalence",
        "full-state",
    ];
    let run = kamotsu(&out, &replay);
    assert_eq!(run.code, 0, "{}", run.summary());

    // The original placeholder still passes the examples but must fail replay.
    fs::write(out.join("src/step.mkt"), SOURCE).unwrap();
    assert_ne!(kamotsu(&out, &replay).code, 0);
}

#[test]
fn rejects_invalid_search_limits_and_weaker_claims_before_publication() {
    let tmp = Dir::new("superoptimize-invalid");
    let pkg = fixture(&tmp);
    for (from, to) in [
        ("3", "0"),
        ("3", "129"),
        ("95", "100"),
        ("full-state", "return-value"),
        ("all", "all-success"),
        ("native", "static"),
    ] {
        let mut args = ARGS.to_vec();
        let index = args.iter().position(|&a| a == from).unwrap();
        args[index] = to;
        let run = kamotsu(&pkg, &args);
        assert!(run.code != 0 && run.has_error("K0603"), "{}", run.summary());
        assert!(!tmp.path().join("result").exists());
    }
}

#[cfg(any(target_os = "macos", target_os = "linux"))]
#[test]
fn lean_search_requires_the_pinned_checker() {
    common::assert_lean_qualifications(&["lean_replays_the_selected_body_without_timings"]);
    let tmp = Dir::new("superoptimize-no-lean");
    let pkg = fixture(&tmp);
    let mut args = ARGS.to_vec();
    let mode = args.iter().position(|&a| a == "full-state").unwrap();
    args[mode] = "lean-full-state";
    let run = kamotsu(&pkg, &args);
    assert!(run.code != 0 && run.has_error("K0603"), "{}", run.summary());
    assert!(!tmp.path().join("result").exists());
}

#[cfg(any(target_os = "macos", target_os = "linux"))]
#[test]
#[ignore = "requires the pinned Lean 4.30.0 and Clang"]
fn lean_replays_the_selected_body_without_timings() {
    common::require_lean();
    let tmp = Dir::new("superoptimize-lean");
    let pkg = fixture(&tmp);
    fs::write(pkg.join("validation.json"), "[[19,0,0],[1,1,0]]").unwrap();
    let mut args = ARGS.to_vec();
    let mode = args.iter().position(|&a| a == "full-state").unwrap();
    args[mode] = "lean-full-state";
    args.extend([
        "--target",
        "native",
        "--tie-inputs",
        "validation.json",
        "--compiler-profile",
        "auto",
    ]);
    let check = |dir: &std::path::Path, options: &[&str]| {
        let run = common::kamotsu_env(dir, options, &[("KAMOTSU_EVIDENCE_CACHE", "off")]);
        assert_eq!(run.code, 0, "{}\n{}", run.summary(), run.stderr);
    };
    check(&pkg, &args);
    let out = tmp.path().join("result");
    let read = |file: &str| -> serde_json::Value {
        serde_json::from_slice(&fs::read(out.join(file)).unwrap()).unwrap()
    };
    let search = read("synthesis.json");
    let report = read("learn.json");
    let index = search["selected_attempt"].as_u64().unwrap() as usize;
    assert_eq!(search["attempts"][index]["report"], report);
    assert_eq!(search["selection_rule"]["tie_rows"], 2);
    assert_eq!(search["selection_rule"]["compiler_profile"], "auto");
    assert_eq!(
        search["selection_rule"]["tuning"]["profiles"]
            .as_array()
            .unwrap()
            .len(),
        2
    );
    assert_eq!(report["proof"]["assumptions"], 0);
    assert_eq!(
        report["equivalence"]["lean"]["protocol"],
        "lean4-leanchecker-v1"
    );
    fs::remove_file(out.join("synthesis.json")).unwrap();
    check(
        &out,
        &[
            "learn",
            "--check-equivalence",
            "--equivalence",
            "lean-full-state",
        ],
    );
}
