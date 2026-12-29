//! The package-independent gate-level rejections of `kotowari/06-bootstrap.md` §4, run against
//! one release of `examples/transfer`, plus the verifier policy and the *source-proof replay
//! passed* outcome. Every tampering must be refused at the stated point.
//!
//! The tests that tamper with the release need the pinned Lean (the committed lock of the
//! package selects it) and the native tools: they are ignored by default and fail when they
//! are asked to run without either. The two refusals that precede every proof run everywhere.

mod common;

use common::*;
use kamotsu::commands::Ctx;
use kamotsu::report::Reporter;
use kamotsu::verify::{verify, Outcome3, VerifyOptions};
use makoto_base::{digest, to_canonical, DigestKind};
use serde_json::{json, Value};
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

/// One release of `examples/transfer`, built once for all tests of this file.
struct Released {
    pkg: PathBuf,
}

fn released() -> &'static Released {
    static R: OnceLock<Released> = OnceLock::new();
    R.get_or_init(|| {
        let pkg = Path::new(env!("CARGO_TARGET_TMPDIR")).join("kamotsu-gate-release");
        let _ = std::fs::remove_dir_all(&pkg);
        std::fs::create_dir_all(&pkg).unwrap();
        copy_package(&transfer(), &pkg);
        let r = kamotsu(&pkg, &["build", "--release", "--unreviewed"]);
        assert_eq!(r.code, 0, "the shared release failed: {}", r.summary());
        Released { pkg }
    })
}

/// A copy of the release outputs (`transfer`, `transfer.ofuda`, `transfer.evidence/`) in a
/// fresh directory, to tamper with.
fn release_copy(name: &str) -> (Dir, PathBuf, PathBuf) {
    let d = Dir::new(name);
    let rel = released().pkg.join("target/release");
    std::fs::copy(rel.join("transfer"), d.path().join("transfer")).unwrap();
    std::fs::copy(rel.join("transfer.ofuda"), d.path().join("transfer.ofuda")).unwrap();
    copy_dir(&rel.join("transfer.evidence"), &d.path().join("transfer.evidence"));
    let (o, a) = (d.path().join("transfer.ofuda"), d.path().join("transfer"));
    (d, o, a)
}

fn verify_cli(pkg: &Path, ofuda: &Path, artifact: &Path, extra: &[&str]) -> Run {
    let mut args = vec!["verify", "--unreviewed", ofuda.to_str().unwrap(), artifact.to_str().unwrap()];
    args.extend_from_slice(extra);
    kamotsu(pkg, &args)
}

fn ofuda_json(p: &Path) -> Value {
    serde_json::from_slice(&std::fs::read(p).unwrap()).unwrap()
}

fn write_canonical(p: &Path, v: &Value) {
    std::fs::write(p, to_canonical(v).unwrap()).unwrap();
}

/// The refusal must come from `step` (every refusal diagnostic names its step).
fn refused_at(r: &Run, step: u8) {
    assert_eq!(r.code, 1, "expected a refusal: {}", r.summary());
    let first = r
        .messages
        .iter()
        .filter(|m| m["kind"] == "diagnostic" && m["severity"] == "error")
        .find_map(|m| m["notes"].as_array().and_then(|n| n.iter().find_map(|x| x.as_str().and_then(|s| s.strip_prefix("refused at verification step ")))).map(str::to_string));
    assert_eq!(first.as_deref(), Some(step.to_string().as_str()), "{}", r.summary());
}

/// The tests of the shared release are reported as ignored or as failed on a host without
/// Lean or without the native tools, and never as passed.
#[test]
fn release_qualifications_never_pass_without_lean_and_the_native_tools() {
    assert_lean_and_native_qualifications(&[
        "an_unmodified_release_is_accepted_and_the_outcomes_are_distinct",
        "an_obligation_removed_from_the_ofuda",
        "a_non_canonical_ofuda",
        "stage_entry_point_and_toolchain_identities_edited",
        "a_native_tool_identity_edited",
        "one_byte_of_the_executable_changed",
        "oversized_lean_evidence_is_refused_before_replay",
        "evidence_for_one_goal_presented_for_an_inequivalent_goal",
        "evidence_whose_envelope_names_another_goal",
        "a_spec_changed_after_the_ofuda_was_written",
        "an_assume_or_axiom_anywhere_in_the_package",
        "a_stale_lock_under_locked",
        "a_stricter_verifier_policy_refuses",
    ]);
}

#[test]
#[ignore = "requires the pinned Lean 4.30.0 and the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn an_unmodified_release_is_accepted_and_the_outcomes_are_distinct() {
    require_lean_and_native_tools();
    let (_d, o, a) = release_copy("accept");
    let pkg = &released().pkg;
    let r = verify_cli(pkg, &o, &a, &[]);
    assert_eq!(r.code, 0, "{}", r.summary());
    // A verifier without the native tool environment can only reach "source-proof replay
    // passed", which is not an acceptance.
    let reporter = Reporter::silent();
    let mut ctx = Ctx::new(pkg.clone(), &reporter);
    ctx.request.unreviewed = true;
    let out = verify(&ctx, &o, &a, None, &VerifyOptions { no_native: true, jobs: Some(3) });
    assert_eq!(out, Outcome3::SourceProofReplayPassed);
    assert_ne!(out.exit_code(), 0);
}

#[test]
#[ignore = "requires the pinned Lean 4.30.0 and the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn an_obligation_removed_from_the_ofuda() {
    require_lean_and_native_tools();
    let (_d, o, a) = release_copy("removed");
    let mut v = ofuda_json(&o);
    v["obligations"].as_array_mut().unwrap().remove(3);
    write_canonical(&o, &v);
    let r = verify_cli(&released().pkg, &o, &a, &[]);
    refused_at(&r, 4);
    assert!(r.has_error("O0702"), "{}", r.summary());
}

#[test]
#[ignore = "requires the pinned Lean 4.30.0 and the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn a_non_canonical_ofuda() {
    require_lean_and_native_tools();
    let (_d, o, a) = release_copy("noncanonical");
    let bytes = std::fs::read(&o).unwrap();
    let text = String::from_utf8(bytes).unwrap();
    for (what, bad) in [
        ("extra whitespace", format!("{text}\n")),
        // `edition` moved in front of `artifact`.
        ("reordered keys", text.replacen("\"edition\":\"2027\",", "", 1).replacen("{\"artifact\"", "{\"edition\":\"2027\",\"artifact\"", 1)),
    ] {
        std::fs::write(&o, bad).unwrap();
        let r = verify_cli(&released().pkg, &o, &a, &[]);
        refused_at(&r, 1);
        assert!(r.has_error("O0602"), "{what}: {}", r.summary());
    }
    let mut v: Value = serde_json::from_str(&text).unwrap();
    v["comment"] = json!("an unknown field");
    write_canonical(&o, &v);
    let r = verify_cli(&released().pkg, &o, &a, &[]);
    refused_at(&r, 1);
    assert!(r.has_error("O0603"), "{}", r.summary());
}

#[test]
#[ignore = "requires the pinned Lean 4.30.0 and the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn stage_entry_point_and_toolchain_identities_edited() {
    require_lean_and_native_tools();
    let (_d, o, a) = release_copy("identity");
    let orig = ofuda_json(&o);
    for (field, edit) in [
        ("stage", Box::new(|v: &mut Value| v["stage"] = json!("S1")) as Box<dyn Fn(&mut Value)>),
        ("entry_points", Box::new(|v: &mut Value| v["entry_points"] = json!(["main::start"]))),
        ("toolchain.kernel.build", Box::new(|v: &mut Value| v["toolchain"]["kernel"]["build"] = json!(digest(DigestKind::Tool, b"another kernel").to_string()))),
        ("toolchain.build", Box::new(|v: &mut Value| v["toolchain"]["build"] = json!(digest(DigestKind::Tool, b"another toolchain").to_string()))),
    ] {
        let mut v = orig.clone();
        edit(&mut v);
        write_canonical(&o, &v);
        let r = verify_cli(&released().pkg, &o, &a, &[]);
        refused_at(&r, 4);
        assert!(r.messages.iter().any(|m| m["code"] == "O0701" && m["message"].as_str().unwrap_or("").contains(field)), "{field}: {}", r.summary());
    }
}

#[test]
#[ignore = "requires the pinned Lean 4.30.0 and the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn a_native_tool_identity_edited() {
    require_lean_and_native_tools();
    let (_d, o, a) = release_copy("tool");
    let mut v = ofuda_json(&o);
    v["codegen"]["tools"]["cc"]["version"] = json!("Apple clang version 99.0.0");
    write_canonical(&o, &v);
    let r = verify_cli(&released().pkg, &o, &a, &[]);
    refused_at(&r, 7);
    assert!(r.messages.iter().any(|m| m["code"] == "O0701" && m["message"].as_str().unwrap_or("").contains("codegen.tools")), "{}", r.summary());
}

#[test]
#[ignore = "requires the pinned Lean 4.30.0 and the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn one_byte_of_the_executable_changed() {
    require_lean_and_native_tools();
    let (_d, o, a) = release_copy("byte");
    let mut bytes = std::fs::read(&a).unwrap();
    let i = bytes.len() / 2;
    bytes[i] ^= 0x01;
    std::fs::write(&a, bytes).unwrap();
    let r = verify_cli(&released().pkg, &o, &a, &[]);
    refused_at(&r, 7);
    assert!(r.has_error("K0403"), "{}", r.summary());
}

#[test]
#[ignore = "requires the pinned Lean 4.30.0 and the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn oversized_lean_evidence_is_refused_before_replay() {
    require_lean_and_native_tools();
    let (_d, o, a) = release_copy("evidence-limit");
    let certificate = ofuda_json(&o);
    assert_eq!(certificate["toolchain"]["saniwa_profile"], saniwa::evidence::PROFILE);
    let digest: makoto_base::Digest = certificate["obligations"][0]["evidence"].as_str().unwrap().parse().unwrap();
    let path = o.with_extension("evidence").join(digest.to_hex());
    std::fs::File::create(path).unwrap().set_len(saniwa::evidence::MAX_EVIDENCE_BYTES as u64 + 1).unwrap();
    let r = verify_cli(&released().pkg, &o, &a, &[]);
    refused_at(&r, 5);
    assert!(r.messages_of(ofuda::codes::BUNDLE_UNEXPECTED).iter().any(|m| m.contains("exceeds the profile limit")), "{}", r.summary());
}

/// Re-encode one evidence object of the bundle, replace the object the Ofuda selects for
/// `target` by it, and keep the bundle exact.
fn substitute_evidence(o: &Path, target: usize, source: usize, rebind: bool) {
    let mut v = ofuda_json(o);
    let bundle = o.with_file_name("transfer.evidence");
    let obl = v["obligations"].as_array().unwrap().clone();
    let src_digest: makoto_base::Digest = obl[source]["evidence"].as_str().unwrap().parse().unwrap();
    let tgt_digest: makoto_base::Digest = obl[target]["evidence"].as_str().unwrap().parse().unwrap();
    let bytes = std::fs::read(bundle.join(src_digest.to_hex())).unwrap();
    let mut ev = saniwa::Evidence::decode(&bytes).unwrap();
    if rebind {
        ev.goal.id = obl[target]["id"].as_str().unwrap().to_string();
        ev.goal.digest = obl[target]["goal"].as_str().unwrap().parse().unwrap();
    }
    let new = ev.encode().unwrap();
    let d = digest(DigestKind::Evidence, &new);
    std::fs::write(bundle.join(d.to_hex()), &new).unwrap();
    v["obligations"][target]["evidence"] = json!(d.to_string());
    // The target's original object is no longer referenced unless another goal shares it.
    let still = v["obligations"].as_array().unwrap().iter().any(|x| x["evidence"] == json!(tgt_digest.to_string()));
    if !still {
        std::fs::remove_file(bundle.join(tgt_digest.to_hex())).unwrap();
    }
    write_canonical(o, &v);
}

/// Indices of two obligations with genuinely different goals.
fn two_goals(o: &Path) -> (usize, usize) {
    let v = ofuda_json(o);
    let obl = v["obligations"].as_array().unwrap();
    let a = obl.iter().position(|x| x["id"].as_str().unwrap().contains("postcondition.1")).unwrap();
    let b = obl.iter().position(|x| x["id"].as_str().unwrap().ends_with("overflow.1") && x["goal"] != obl[a]["goal"]).unwrap();
    (a, b)
}

#[test]
#[ignore = "requires the pinned Lean 4.30.0 and the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn evidence_for_one_goal_presented_for_an_inequivalent_goal() {
    require_lean_and_native_tools();
    let (_d, o, a) = release_copy("swap-kernel");
    let (t, s) = two_goals(&o);
    // The envelope is rebound to the target goal: only the kernel can refuse it.
    substitute_evidence(&o, t, s, true);
    let r = verify_cli(&released().pkg, &o, &a, &[]);
    refused_at(&r, 5);
    let m = r.messages_of("K0402");
    assert_eq!(m.len(), 1, "{}", r.summary());
    assert!(m[0].contains("W0007"), "the kernel must refuse it: {m:?}");
}

#[test]
#[ignore = "requires the pinned Lean 4.30.0 and the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn evidence_whose_envelope_names_another_goal() {
    require_lean_and_native_tools();
    let (_d, o, a) = release_copy("swap-envelope");
    let (t, s) = two_goals(&o);
    substitute_evidence(&o, t, s, false);
    let r = verify_cli(&released().pkg, &o, &a, &[]);
    refused_at(&r, 5);
    let m = r.messages_of("K0402");
    assert_eq!(m.len(), 1, "{}", r.summary());
    assert!(m[0].contains("W0103"), "the envelope binding must refuse it: {m:?}");
}

#[test]
#[ignore = "requires the pinned Lean 4.30.0 and the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn a_spec_changed_after_the_ofuda_was_written() {
    require_lean_and_native_tools();
    let (_d, o, a) = release_copy("spec-changed");
    let pkg = Dir::new("spec-changed-pkg");
    copy_package(&released().pkg, pkg.path());
    // Same meaning, different bytes: the source and interface digests change.
    edit(&pkg.path().join("src/bank.spec.mkt"), "old(to) + amount <= u64::MAX", "old(to) + amount <= 18446744073709551615");
    let r = verify_cli(pkg.path(), &o, &a, &[]);
    refused_at(&r, 4);
    let fields: Vec<String> = r.messages.iter().filter(|m| m["code"] == "O0701" || m["code"] == "O0702" || m["code"] == "O0703").map(|m| m["message"].as_str().unwrap_or("").to_string()).collect();
    assert!(fields.iter().any(|f| f.contains("sources")), "{fields:?}");
    assert!(fields.iter().any(|f| f.contains("interfaces")), "{fields:?}");
}

#[test]
#[ignore = "requires the pinned Lean 4.30.0 and the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn an_assume_or_axiom_anywhere_in_the_package() {
    require_lean_and_native_tools();
    let (_d, o, a) = release_copy("ledger");
    for (what, file, from, to) in [
        ("assume in an uncalled helper", "src/main.mkt", "#[test]\nfn insufficient", "fn helper() {\n    assume false;\n}\n\n#[test]\nfn insufficient"),
        ("an unused axiom", "src/main.mkt", "#[test]\nfn insufficient", "axiom nothing(n: int)\n    ensures n == n;\n\n#[test]\nfn insufficient"),
    ] {
        let pkg = Dir::new("ledger-pkg");
        copy_package(&released().pkg, pkg.path());
        edit(&pkg.path().join(file), from, to);
        let r = kamotsu(pkg.path(), &["build", "--release", "--unreviewed"]);
        assert_eq!(r.code, 1, "{what}: {}", r.summary());
        assert!(r.has_error("K0302"), "{what}: {}", r.summary());
        assert!(!pkg.path().join("target/release").exists());
        // The certificate of the unmodified package does not describe this one.
        let v = verify_cli(pkg.path(), &o, &a, &[]);
        refused_at(&v, 4);
        assert!(v.messages.iter().any(|m| m["message"].as_str().unwrap_or("").contains("assumptions")), "{what}: {}", v.summary());
    }
}

#[test]
fn verified_codegen_is_refused_by_the_release_build() {
    let pkg = Dir::new("verified-codegen");
    copy_package(&transfer(), pkg.path());
    edit(&pkg.path().join("Kamotsu.toml"), "verified_codegen = false", "verified_codegen = true");
    let r = kamotsu(pkg.path(), &["build", "--release", "--unreviewed"]);
    assert_eq!(r.code, 1, "{}", r.summary());
    assert!(r.has_error("O0918"), "{}", r.summary());
    assert!(!r.messages.iter().any(|m| m["component"] == "Producer"), "nothing may be proved first");
}

#[test]
fn a_function_using_io_without_the_capability() {
    let pkg = Dir::new("no-io");
    copy_package(&transfer(), pkg.path());
    edit(&pkg.path().join("Kamotsu.toml"), "[capabilities]\nio = true\n", "");
    let r = kamotsu(pkg.path(), &["check"]);
    assert_eq!(r.code, 1, "{}", r.summary());
    assert!(r.has_error("E0701"), "Komainu must refuse it: {}", r.summary());
}

#[test]
#[ignore = "requires the pinned Lean 4.30.0 and the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn a_stale_lock_under_locked() {
    require_lean_and_native_tools();
    let pkg = Dir::new("stale-lock");
    copy_package(&released().pkg, pkg.path());
    // The lock written by the release is current: --locked passes its comparison...
    let lock = pkg.path().join("Kamotsu.lock");
    let text = std::fs::read_to_string(&lock).unwrap();
    // ...until the goal list changes under it (one more obligation).
    edit(&pkg.path().join("src/main.mkt"), "#[test]\nfn insufficient", "#[test]\nfn extra() {\n    assert 1 + 1 == 2;\n}\n\n#[test]\nfn insufficient");
    let r = kamotsu(pkg.path(), &["build", "--release", "--unreviewed", "--locked"]);
    assert_eq!(r.code, 1, "{}", r.summary());
    assert!(r.has_error("K0305"), "{}", r.summary());
    assert!(r.has_error("O0313") || r.has_error("O0311") || r.has_error("O0312"), "{}", r.summary());
    assert_eq!(std::fs::read_to_string(&lock).unwrap(), text, "--locked never rewrites the lock");
    assert!(!r.messages.iter().any(|m| m["component"] == "Producer"), "refused before proving");
}

#[test]
#[ignore = "requires the pinned Lean 4.30.0 and the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn a_stricter_verifier_policy_refuses() {
    require_lean_and_native_tools();
    let (d, o, a) = release_copy("policy");
    let policy = d.path().join("Kotowari.toml");
    std::fs::write(&policy, "[specification]\npositive_examples = 3\n").unwrap();
    let r = verify_cli(&released().pkg, &o, &a, &["--policy", policy.to_str().unwrap()]);
    refused_at(&r, 6);
    assert!(r.has_error("O0913"), "{}", r.summary());
}
