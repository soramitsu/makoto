//! Learn must regenerate and check the full-state theorem on every replay.
mod common;

use common::{kamotsu_env, kamotsu_without_lean, Dir, Run};
use serde_json::{json, Value};
use std::{
    fs,
    path::{Path, PathBuf},
};

const CALL: &str = "touch(&mut state, j);";
const REPLAY: &[&str] = &["learn", "--check-equivalence"];
const PIN: &[&str] = &["--equivalence", "lean-full-state"];

fn step_package(tmp: &Dir) -> PathBuf {
    let pkg = tmp.path().join("source");
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::write(
        pkg.join("Kamotsu.toml"),
        r#"[package]
name = "lean-loops"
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
    pkg
}

fn fixture(tmp: &Dir, inner: &str) -> PathBuf {
    let pkg = step_package(tmp);
    let mut spec = String::new();
    let mut source = String::from(
        "fn touch(state:&mut u8, x:u8) { state = state +% x; }
         fn identical(state:&mut u8, x:u8) { state = state +% x; }\n",
    );
    for (name, body) in [("exact", CALL), ("preview", inner)] {
        let sig = format!("pub fn {name}(n:u8, m:u8, state:&mut u8) -> u8");
        // The examples alone cannot expose any change to the inner loop.
        spec.push_str(&format!(
            "{sig} ensures result == 0;
             example {name}(0, 0, 7 => 7) == 0;
             example {name}(0, 0, 7 => 7) != 1;\n"
        ));
        source.push_str(&format!(
            "{sig} {{
                let mut i = 0u8;
                while i < n invariant i <= n decreases n - i {{
                    let mut j = 0u8;
                    while j < m invariant j <= m decreases m - j {{
                        {body}
                        j += 1;
                    }}
                    i += 1;
                }}
                0
            }}\n"
        ));
    }
    fs::write(pkg.join("src/step.spec.mkt"), spec).unwrap();
    fs::write(pkg.join("src/step.mkt"), source).unwrap();
    pkg
}

fn compare(out: &Path) -> Vec<&str> {
    vec![
        "learn",
        "--compare",
        "--item",
        "step::exact",
        "--as",
        "step::preview",
        "--prove-equivalent",
        "all",
        "--equivalence",
        "lean-full-state",
        "--out",
        out.to_str().unwrap(),
    ]
}

fn refused(run: Run) {
    assert!(run.code != 0 && run.has_error("K0603"), "{}", run.summary());
}

fn native_fixture(tmp: &Dir) -> PathBuf {
    let pkg = step_package(tmp);
    let mut source = String::new();
    let mut spec = String::new();
    for name in ["exact", "preview"] {
        let sig = format!("pub fn {name}(s:&mut u8, idle:bool, paused:bool) -> u8");
        source.push_str(&format!(
            "{sig} {{
                if idle {{ return 0; }}
                if paused {{ return 0; }}
                s = s +% 1;
                0
            }}\n"
        ));
        spec.push_str(&format!(
            "{sig} ensures result == 0;
             example {name}(7 => 7, true, false) == 0;
             example {name}(7 => 7, true, false) != 1;\n"
        ));
    }
    fs::write(pkg.join("src/step.mkt"), source).unwrap();
    fs::write(pkg.join("src/step.spec.mkt"), spec).unwrap();
    // No timing row or sealed example exercises the write. A fit that
    // preserves the byte on all inputs must fail before native selection.
    fs::write(pkg.join("inputs.json"), "[[7,1,0],[9,0,1]]").unwrap();
    pkg
}

fn native_args<'a>(out: &'a Path, action: &'a str) -> Vec<&'a str> {
    let mut args = compare(out);
    args[1] = action;
    args.extend([
        "--inputs",
        "inputs.json",
        "--optimize",
        "latency",
        "--selection",
        "native",
    ]);
    args
}

#[test]
fn native_lean_requires_all_and_a_pinned_checker() {
    let tmp = Dir::new("lean-native-mode");
    let pkg = native_fixture(&tmp);
    let out = tmp.path().join("rejected");
    for action in ["--compare", "--synthesize"] {
        let args = native_args(&out, action);
        let missing = kamotsu_without_lean(&pkg, &args);
        assert!(missing.summary().contains("W0001"), "{}", missing.summary());
        refused(missing);
        assert!(!out.exists());
        for (old, new) in [("all", "all-success"), ("lean-full-state", "return-value")] {
            let invalid: Vec<_> = args
                .iter()
                .map(|&a| if a == old { new } else { a })
                .collect();
            let run = kamotsu_without_lean(&pkg, &invalid);
            assert!(!run.summary().contains("W0001"), "{}", run.summary());
            refused(run);
            assert!(!out.exists());
        }
    }
}

#[cfg(any(target_os = "macos", target_os = "linux"))]
#[test]
#[ignore = "requires the pinned Lean 4.30.0 and Clang"]
fn native_synthesis_and_tuning_preserve_lean_full_state() {
    common::require_lean();
    let tmp = Dir::new("lean-native");
    let pkg = native_fixture(&tmp);
    let plain = tmp.path().join("plain");
    let tuned = tmp.path().join("tuned");
    let synth = tmp.path().join("synth");
    let success = |pkg: &Path, args: &[&str]| {
        let run = kamotsu_env(pkg, args, &[("KAMOTSU_EVIDENCE_CACHE", "off")]);
        assert_eq!(run.code, 0, "{}\n{}", run.summary(), run.stderr);
    };
    let read = |dir: &Path, name: &str| -> Value {
        serde_json::from_slice(&fs::read(dir.join(name)).unwrap()).unwrap()
    };
    let check = |report: &Value| {
        assert_eq!(report["proof"]["assumptions"], 0);
        let proof = &report["equivalence"];
        assert_eq!(proof["domain"], "all");
        assert_eq!(proof["mode"], "lean-full-state");
        assert_eq!(proof["method"], "core-lean-full-state-v1");
        assert_eq!(proof["status"], "proved");
        assert_eq!(proof["mutable_parameters"], json!([0]));
        assert_eq!(proof["lean"]["protocol"], "lean4-leanchecker-v1");
        assert_eq!(proof["lean"]["theorem"], "MakotoProof.equivalent");
        assert_eq!(proof["lean"]["source_digest"].as_str().unwrap().len(), 71);
    };

    success(&pkg, &compare(&plain));
    success(&pkg, &native_args(&tuned, "--compare"));
    assert_eq!(
        fs::read(plain.join("learn.json")).unwrap(),
        fs::read(tuned.join("learn.json")).unwrap()
    );
    let tuned_report = read(&tuned, "learn.json");
    check(&tuned_report);
    let latency = read(&tuned, "latency.json");
    assert_eq!(latency["selection"], "native");
    assert_eq!(latency["output_sources"], tuned_report["output_sources"]);
    let rule = &latency["selection_rule"];
    assert_eq!(rule["method"], "native-paired-v2");
    assert_eq!(rule["tie_rows"], 0);
    let settings = latency["attempts"].as_array().unwrap();
    assert_eq!(settings[0]["settings"], json!([0, 0]));
    let selected = latency["selected_attempt"].as_u64().unwrap() as usize;
    assert_eq!(rule["contenders"][0], selected);
    let confirmation = &settings[selected]["confirmation"];
    assert_eq!(confirmation["runs"].as_array().unwrap().len(), 9);
    assert_eq!(
        confirmation["teacher_artifact"],
        settings[0]["native"]["candidate_artifact"]
    );
    fs::remove_file(tuned.join("latency.json")).unwrap();
    success(&tuned, &[REPLAY, PIN].concat());

    success(&pkg, &native_args(&synth, "--synthesize"));
    let search = read(&synth, "synthesis.json");
    assert_eq!(search["selection"], "native");
    let attempts = search["attempts"].as_array().unwrap();
    let winner = search["selected_attempt"].as_u64().unwrap() as usize;
    assert_eq!(attempts[winner]["accepted"], true);
    assert_eq!(attempts[winner]["report"], read(&synth, "learn.json"));
    assert!(attempts
        .iter()
        .any(|a| a["family"] == "observed-updates" && a["accepted"] == false));
    assert!(attempts.iter().filter(|a| a["accepted"] == true).count() > 1);
    for attempt in attempts {
        if attempt["accepted"] == false {
            assert!(attempt.get("native").is_none());
            assert!(attempt.get("confirmation").is_none());
            continue;
        }
        let report = &attempt["report"];
        check(report);
        assert_eq!(
            report["equivalence"]["candidate_digest"],
            attempt["candidate_digest"]
        );
        assert_eq!(report["output_sources"], attempt["output_sources"]);
        assert!(attempt["native"]["runs"].is_array());
    }
    fs::remove_file(synth.join("synthesis.json")).unwrap();
    success(&synth, &[REPLAY, PIN].concat());
    refused(kamotsu_without_lean(&synth, &[REPLAY, PIN].concat()));
}

#[test]
#[ignore = "requires the pinned Lean 4.30.0"]
fn large_array_preserves_opaque_writeback_and_checks_last_byte() {
    common::require_lean();
    let tmp = Dir::new("lean-large-array");
    let pkg = step_package(&tmp);
    let mut spec =
        String::from("#[derive(Copy)] pub struct Frame { bytes: [u8; 4096], ready: bool }\n");
    let mut source = String::from("fn refresh(s:&mut Frame) -> bool { s.ready = true; false }\n");
    let before = "Frame { bytes: [0u8; 4096], ready: false }";
    let after = "Frame { bytes: [0u8; 4096], ready: true }";
    for (name, update) in [
        ("exact", "s.bytes[4095] = s.bytes[4095] ^ 1;"),
        (
            "preview",
            "let last = s.bytes[4095]; s.bytes[4095] = last ^ 1;",
        ),
    ] {
        let sig = format!("pub fn {name}(s:&mut Frame) -> u8");
        spec.push_str(&format!(
            "{sig} ensures result == 0;
             example {name}({before} => {after}) == 0;
             example {name}({before} => {after}) != 1;\n"
        ));
        source.push_str(&format!(
            "{sig} {{
                 let changed = refresh(&mut s);
                 if changed {{ {update} }}
                 0
             }}\n"
        ));
    }
    let path = pkg.join("src/step.mkt");
    fs::write(pkg.join("src/step.spec.mkt"), spec).unwrap();
    fs::write(&path, &source).unwrap();
    let out = tmp.path().join("proof");
    let run =
        |pkg: &Path, args: &[&str]| kamotsu_env(pkg, args, &[("KAMOTSU_EVIDENCE_CACHE", "off")]);
    let success = |run: Run| assert_eq!(run.code, 0, "{}\n{}", run.summary(), run.stderr);
    success(run(&pkg, &compare(&out)));
    let report: Value = serde_json::from_slice(&fs::read(out.join("learn.json")).unwrap()).unwrap();
    let proof = &report["equivalence"];
    assert_eq!(proof["status"], "proved");
    assert_eq!(proof["method"], "core-lean-full-state-v1");
    assert_eq!(proof["input_coordinates"], 4097);
    assert_eq!(proof["mutable_parameters"], json!([0]));
    assert_eq!(proof["opaque_helpers"], json!(["step::refresh"]));
    assert_eq!(proof["lean"]["protocol"], "lean4-leanchecker-v1");
    success(run(&out, &[REPLAY, PIN].concat()));

    // The concrete helper always returns false. Only an opaque true reply
    // exposes this difference, and only in the last private byte.
    let changed = source.replace("last ^ 1", "last ^ 2");
    assert_ne!(changed, source);
    fs::write(path, changed).unwrap();
    let bad = tmp.path().join("bad");
    refused(run(&pkg, &compare(&bad)));
    assert!(!bad.exists());
}

#[test]
#[ignore = "requires the pinned Lean 4.30.0"]
fn large_byte_literal_elaborates_with_unequal_halves() {
    common::require_lean();
    let tmp = Dir::new("lean-large-literal");
    let pkg = step_package(&tmp);
    // This exercises an explicit array, not the compact repeat constructor.
    let bytes = format!("b\"{}c\"", "ab".repeat(2048));
    let mut src = String::new();
    let mut spec = String::new();
    for name in ["exact", "preview"] {
        let sig = format!("pub fn {name}(s:&mut [u8;4097]) -> u8");
        src.push_str(&format!("{sig} {{ s = {bytes}; 0 }}\n"));
        spec.push_str(&format!(
            "{sig} ensures result == 0;
             example {name}([0u8;4097] => {bytes}) == 0;
             example {name}([0u8;4097] => {bytes}) != 1;\n"
        ));
    }
    fs::write(pkg.join("src/step.mkt"), src).unwrap();
    fs::write(pkg.join("src/step.spec.mkt"), spec).unwrap();
    let out = tmp.path().join("proof");
    let run = kamotsu_env(&pkg, &compare(&out), &[("KAMOTSU_EVIDENCE_CACHE", "off")]);
    assert_eq!(run.code, 0, "{}\n{}", run.summary(), run.stderr);
}

#[test]
fn explicit_mode_requires_all_and_a_pinned_checker() {
    let tmp = Dir::new("lean-mode");
    let pkg = fixture(&tmp, CALL);
    let out = tmp.path().join("proof");
    let mut args = compare(&out);
    let missing = kamotsu_without_lean(&pkg, &args);
    assert!(missing.summary().contains("W0001"), "{}", missing.summary());
    refused(missing);
    args.extend(["--observe", "2"]);
    refused(kamotsu_without_lean(&pkg, &args));
    let args: Vec<_> = compare(&out)
        .into_iter()
        .map(|a| if a == "all" { "all-success" } else { a })
        .collect();
    refused(kamotsu_without_lean(&pkg, &args));
    assert!(!out.exists());
}

#[test]
fn pinned_lean_is_required_for_the_end_to_end_test() {
    common::assert_lean_qualifications(&[
        "large_array_preserves_opaque_writeback_and_checks_last_byte",
        "large_byte_literal_elaborates_with_unequal_halves",
        "nested_opaque_calls_and_full_state_replay",
        "kernel_rejects_a_changed_writeback_after_generation",
        "kernel_checks_different_loop_boundaries",
        #[cfg(any(target_os = "macos", target_os = "linux"))]
        "native_synthesis_and_tuning_preserve_lean_full_state",
    ]);
}

// Exercise the generator without requiring a Lean installation. The two
// implementations of visit give different concrete replies. No equation
// for either implementation may appear in the Lean definitions.
fn guard_theorem(helper: &str, extra: &str) -> (String, Value) {
    let mut src = format!("fn visit(x:&mut u8, i:u8) -> bool {{ {helper} }}\n");
    for (name, cmp, tail) in [("exact", "<", ""), ("preview", "!=", extra)] {
        src.push_str(&format!(
            "fn {name}(n:u8, state:&mut u8) -> u8 {{
                let mut i = 0u8;
                while i {cmp} n && {{ let keep = visit(&mut state, i); keep }}
                    invariant i <= n decreases n - i {{
                    i += 1;
                }}
                {tail}
                i
            }}\n"
        ));
    }
    generate(src).unwrap()
}

fn nested_state(extra: &str) -> String {
    let mut src = String::from(
        "#[derive(Copy)] struct Pair { x:u8, y:u8, keep:u8 }
         fn visit(x:&mut u8, y:&mut u8, i:u8) -> u8 { x = i; y = 0; x }
         fn stop(count:&mut u8, sample:u8) -> bool { count = sample; false }\n",
    );
    for (name, guard, update) in [("exact", "<", ""), ("preview", "!=", extra)] {
        src.push_str(&format!(
            "fn {name}(n:u8, state:&mut Pair, count:&mut u8) -> u8 {{
                let mut i = 0u8;
                while i {guard} n invariant i <= n decreases n - i {{
                    let mut j = 0u8;
                    while j < 2 invariant j <= 2 decreases 2 - j {{
                        let mut k = 0u8;
                        while k < 2 invariant k <= 2 decreases 2 - k {{
                            let sample = visit(&mut state.x, &mut state.y, i);
                            let done = stop(&mut count, sample);
                            if done {{ {update} return count; }}
                            k += 1;
                        }}
                        j += 1;
                    }}
                    i += 1;
                }}
                count
            }}\n"
        ));
    }
    src
}

fn generate(mut src: String) -> Result<(String, Value), String> {
    use makoto_core::{equivalence::lean, FnId};
    use makoto_front::{check_linked_package_as, LanguageProfile, Options};
    src.push_str("fn main() {}");
    let p = check_linked_package_as(
        LanguageProfile::V0_2,
        &[("src/main.mkt", src.as_bytes())],
        &Options::default(),
        &[],
    )
    .unwrap()
    .program;
    let id = |name: &str| FnId(p.fns.iter().position(|f| f.name.name == name).unwrap() as u32);
    lean::generate(&p, id("exact"), id("preview"))
}

#[test]
fn large_arrays_stay_compact_across_opaque_calls_and_nested_writes() {
    // A right-nested product for these bytes used to exhaust Lean's recursion
    // limit while elaborating the signatures, before it reached the proof.
    let mut src = String::from(
        "#[derive(Copy)] struct Page { bytes:[u8;4096], ready:bool }
         #[derive(Copy)] struct Frame { page:Page, tag:[u8;32] }
         fn refresh(s:&mut Frame) { s.page.ready = true; }\n",
    );
    for name in ["exact", "preview"] {
        src.push_str(&format!(
            "fn {name}(s:&mut Frame) -> [u8;32] {{
                refresh(&mut s);
                s.page.bytes[4095] = s.page.bytes[4095] ^ 1;
                s.tag
            }}\n"
        ));
    }
    let (module, pending) = generate(src).unwrap();
    assert_eq!(pending["status"], "pending");
    assert_eq!(pending["input_coordinates"], 4096 + 1 + 32);
    let frame = "(((Vector (BitVec 8) 4096) × Bool) × (Vector (BitVec 8) 32))";
    assert!(module.contains(&format!("abbrev Inputs := {frame}")));
    assert!(module.contains(&format!(
        "abbrev Answer := (Nat × (Vector (BitVec 8) 32) × {frame})"
    )));
    assert!(module.contains(&format!("Nat → {frame} → (Unit × {frame})")));
    assert!(module.contains("(4095 : BitVec 64)"));
    assert!(module.contains("Vector.getD"));
    assert!(module.contains("Vector.setIfInBounds"));
}

fn alignment(left: &str, right: &str) -> (String, Value) {
    let mut src = String::from(
        "fn visit(x:&mut u8, i:u8) { x = x +% i; }
         fn observe(i:u8) -> bool { false }\n",
    );
    for (name, code) in [("exact", left), ("preview", right)] {
        src.push_str(&format!(
            "fn {name}(n:u8, x:&mut u8) -> u8 {{
                let mut i = 0u8;
                {code}
                0
            }}\n"
        ));
    }
    generate(src).unwrap()
}

fn rows(body: &str) -> String {
    format!("while i < n invariant i <= n decreases n - i {{ {body} }}")
}

const ONE: &str = "visit(&mut x,i); i += 1;";
const INNER: &str = "let mut j = 0u8;
    while j < 2 invariant j <= 2 decreases 2 - j { visit(&mut x,j); j += 1; }";
const TWO: &str = "visit(&mut x,0); visit(&mut x,1);";

#[test]
fn alignment_records_which_side_takes_each_step() {
    let simple = rows(ONE);
    let grouped = rows(&format!("{ONE} if i < n {{ {ONE} }}"));
    let (module, pending) = alignment(&grouped, &simple);
    assert_eq!(pending["status"], "pending");
    assert_eq!(pending["alignment"]["proof"][0]["steps"], json!([1, 2]));
    assert!(module.contains("pairedStride"));
    assert!(module.contains("abbrev History := List Event"));
    let (_, pending) = alignment(
        &rows(&format!("{INNER} i += 1;")),
        &rows(&format!("{TWO} i += 1;")),
    );
    assert_eq!(pending["alignment"]["left_loops"], 2);
    assert_eq!(pending["alignment"]["right_loops"], 1);
    assert_eq!(pending["alignment"]["proof"][0]["steps"], 3);
}

#[test]
#[ignore = "requires the pinned Lean 4.30.0"]
fn kernel_checks_different_loop_boundaries() {
    common::require_lean();
    let tmp = Dir::new("lean-alignment");
    let tools = saniwa::Toolchain::locate().unwrap();
    let check = |left: &str, right: &str, expected: bool| {
        let (source, pending) = alignment(left, right);
        assert_eq!(pending["status"], "pending");
        fs::write(tmp.path().join("Alignment.lean"), source).unwrap();
        let result = std::process::Command::new(tools.lean())
            .current_dir(tmp.path())
            .env_remove("LEAN_PATH")
            .args([
                "-j1",
                "-Ddebug.skipKernelTC=false",
                "-DwarningAsError=true",
                "Alignment.lean",
            ])
            .output()
            .unwrap();
        let log = String::from_utf8_lossy(&result.stdout);
        assert_eq!(result.status.success(), expected, "{log}");
        if !expected {
            assert!(
                log.contains("omega") || log.contains("unsolved goals"),
                "{log}"
            );
        }
    };
    let simple = rows(ONE);
    check(&simple, &rows(&format!("{ONE} if i < n {{ {ONE} }}")), true);
    check(&format!("if i < n {{ {ONE} }} {simple}"), &simple, true);
    check(
        &rows(&format!("{INNER} i += 1;")),
        &rows(&format!("{TWO} i += 1;")),
        true,
    );
    check(INNER, TWO, true);
    // The return is always zero and the concrete visits commute. Either
    // changing only the final write or reordering arguments must fail.
    check(INNER, &format!("{TWO} x = 0;"), false);
    check(INNER, "visit(&mut x,1); visit(&mut x,0);", false);
    // Unused calls have no influence on the result or mutable state. Their
    // typed input histories must still agree, including their order.
    check(
        "while i < 2 invariant i <= 2 decreases 2 - i { let a = observe(i); i += 1; }",
        "let a = observe(1); let b = observe(0);",
        false,
    );
}

#[test]
fn early_return_keeps_every_field_and_every_mutable_parameter() {
    let (_, pending) = generate(nested_state("")).unwrap();
    assert_eq!(pending["mutable_parameters"], json!([1, 2]));
    assert_eq!(pending["lean_loops"], 3);
    assert_eq!(pending["opaque_helpers"].as_array().unwrap().len(), 2);
    // The concrete stop function always returns false. The comparison
    // must still consider the path where its opaque reply is true.
    assert!(generate(nested_state("state.keep = 0;")).is_err());
}

#[test]
fn generation_never_certifies_itself_or_specializes_a_helper() {
    let (source, pending) = guard_theorem("x = x +% 1; i != 1", "");
    assert_eq!(pending["status"], "pending");
    assert_eq!(pending["mutable_parameters"], json!([1]));
    assert_eq!(pending["lean_loops"], 1);
    assert_eq!(source, guard_theorem("x = 0; false", "").0);
    assert_ne!(
        source,
        guard_theorem("x = 0; false", "state = state +% 0;").0
    );
}

#[test]
#[ignore = "requires the pinned Lean 4.30.0"]
fn kernel_rejects_a_changed_writeback_after_generation() {
    common::require_lean();
    let tmp = Dir::new("lean-writeback");
    let tools = saniwa::Toolchain::locate().unwrap();
    let check = |source: &str| {
        fs::write(tmp.path().join("Comparison.lean"), source).unwrap();
        std::process::Command::new(tools.lean())
            .current_dir(tmp.path())
            .env_remove("LEAN_PATH")
            .args([
                "-j1",
                "-Ddebug.skipKernelTC=false",
                "-DwarningAsError=true",
                "Comparison.lean",
            ])
            .output()
            .unwrap()
    };
    let (source, _) = guard_theorem("x = 0; false", "");
    let (nested, _) = generate(nested_state("")).unwrap();
    for module in [&source, &nested] {
        let good = check(module);
        assert!(
            good.status.success(),
            "{}",
            String::from_utf8_lossy(&good.stdout)
        );
    }
    // Mutate only the right final mutable parameter. This bypasses Rust's
    // independent symbolic check while preserving the return and call count.
    let (left, right) = source.split_once("def R (h : Helpers)").unwrap();
    let changed = right.replacen("some (tick, v2, v1)", "some (tick, v2, v1 + 1)", 1);
    assert_ne!(right, changed);
    let bad = check(&format!("{left}def R (h : Helpers){changed}"));
    assert!(!bad.status.success());
    let diagnostic = String::from_utf8_lossy(&bad.stdout);
    assert!(
        diagnostic.contains("omega") || diagnostic.contains("unsolved goals"),
        "{diagnostic}"
    );
}

#[test]
#[ignore = "requires the pinned Lean 4.30.0"]
fn nested_opaque_calls_and_full_state_replay() {
    common::require_lean();
    let tmp = Dir::new("lean-nested");
    let pkg = fixture(&tmp, CALL);
    let out = tmp.path().join("proof");
    let run = |pkg: &Path, args: &[&str]| {
        kamotsu_env(
            pkg,
            args,
            &[("KAMOTSU_EVIDENCE_CACHE", "off"), ("LEAN_PATH", ".")],
        )
    };
    let success = |run: Run| assert_eq!(run.code, 0, "{}\n{}", run.summary(), run.stderr);
    success(run(&pkg, &compare(&out)));
    let path = out.join("learn.json");
    let original: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    let proof = &original["equivalence"];
    assert_eq!(proof["method"], "core-lean-full-state-v1");
    assert_eq!(proof["mode"], "lean-full-state");
    assert_eq!(proof["mutable_parameters"], json!([2]));
    assert_eq!(proof["lean"]["protocol"], "lean4-leanchecker-v1");
    assert_eq!(proof["lean"]["theorem"], "MakotoProof.equivalent");
    assert_eq!(proof["lean"]["version"], "4.30.0");
    assert_eq!(proof["lean"]["source_digest"].as_str().unwrap().len(), 71);
    // Neither the current directory's module nor its elan override can run.
    fs::write(out.join("MakotoEquivalent.olean"), "invalid").unwrap();
    fs::write(out.join("lean-toolchain"), "invalid").unwrap();
    success(run(&out, REPLAY));
    success(run(&out, &[REPLAY, PIN].concat()));
    refused(kamotsu_without_lean(&out, REPLAY));
    refused(run(
        &out,
        &[REPLAY, &["--equivalence", "full-state"]].concat(),
    ));
    for field in ["protocol", "source_digest"] {
        let mut changed = original.clone();
        changed["equivalence"]["lean"][field] = json!("wrong");
        fs::write(&path, changed.to_string()).unwrap();
        refused(run(&out, REPLAY));
    }
    for body in [
        "touch(&mut state, j); state = 0;",
        "identical(&mut state, j);",
    ] {
        let bad = tmp.path().join("bad");
        refused(run(&fixture(&tmp, body), &compare(&bad)));
        assert!(!bad.exists());
    }
}
