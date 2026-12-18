mod common;

use common::{edit, kamotsu, kamotsu_env, transfer, Dir, Run};
use std::{
    fs,
    path::{Path, PathBuf},
};

const NATIVE: &str = "proof_profile = \"makoto-linear/3\"\n";
const LEAN: &str = "proof_profile = \"saniwa/0.1\"\n";

fn run(pkg: &Path, args: &[&str]) -> Run {
    let missing = pkg.join("absent-elan");
    assert!(!missing.exists());
    kamotsu_env(pkg, args, &[("ELAN_HOME", missing.to_str().unwrap())])
}

fn success(out: Run) -> Run {
    assert_eq!(out.code, 0, "{}", out.summary());
    out
}

fn scaffold(dir: &Dir) -> PathBuf {
    success(run(dir.path(), &["new", "hello"]));
    dir.path().join("hello")
}

/// The tests that need a tool are reported as ignored or as failed on a host without it,
/// and never as passed.
#[test]
fn qualifications_never_pass_without_their_tools() {
    common::assert_native_qualifications(&["new_packages_build_and_verify_without_a_proof_flag_or_elan"]);
    common::assert_lean_qualifications(&["compilation_can_use_configured_lean_for_a_native_admission_gap"]);
}

/// Proving needs no native tool, so every host proves a new package.
#[test]
fn new_packages_select_the_native_profile_and_prove_without_a_proof_flag_or_elan() {
    let dir = Dir::new("new-native-prove");
    let pkg = scaffold(&dir);
    let manifest = fs::read_to_string(pkg.join("Kamotsu.toml")).unwrap();
    assert!(manifest.contains(NATIVE));
    success(run(&pkg, &["prove"]));
}

#[test]
#[ignore = "requires the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn new_packages_build_and_verify_without_a_proof_flag_or_elan() {
    common::require_native_tools();
    let dir = Dir::new("new-native-release");
    let pkg = scaffold(&dir);
    success(run(&pkg, &["build", "--release", "--unreviewed"]));
    let cert = "target/release/hello.ofuda";
    let record: serde_json::Value =
        serde_json::from_slice(&fs::read(pkg.join(cert)).unwrap()).unwrap();
    assert_eq!(record["toolchain"]["saniwa_profile"], "makoto-linear/3");
    assert_eq!(record["toolchain"]["kernel"]["version"], "3");
    assert_eq!(record["toolchain"]["portfolio"], "linear-elimination/3");
    // Verification follows the certificate even if the local production lock selects Lean.
    fs::copy(transfer().join("Kamotsu.lock"), pkg.join("Kamotsu.lock")).unwrap();
    let verify = success(run(&pkg, &["verify", "--unreviewed", cert, "target/release/hello"]));
    assert_eq!(verify.record("verify").unwrap()["outcome"], "accepted");
}

#[test]
fn producer_prefers_cli_then_lock_then_manifest_then_embedded_checker() {
    let dir = Dir::new("profile-order");
    let pkg = scaffold(&dir);
    let manifest = pkg.join("Kamotsu.toml");
    let lock = pkg.join("Kamotsu.lock");
    let expect_lean = || {
        let out = run(&pkg, &["prove"]);
        assert_eq!(out.code, 3, "{}", out.summary());
        assert!(out.has_error("K0101"), "{}", out.summary());
    };

    // A recognized lock overrides a freshly scaffolded native manifest.
    fs::copy(transfer().join("Kamotsu.lock"), &lock).unwrap();
    expect_lean();
    edit(
        &lock,
        "saniwa_profile = \"saniwa/0.1\"",
        "saniwa_profile = \"future/2\"",
    );
    success(run(&pkg, &["prove"])); // an unimplemented lock profile falls through to the manifest
    fs::remove_file(&lock).unwrap();

    edit(&manifest, NATIVE, LEAN);
    expect_lean();
    success(run(&pkg, &["prove", "--native-proofs"]));
    success(run(&pkg, &["prove"])); // the native lock now overrides the Lean manifest

    fs::remove_file(lock).unwrap();
    edit(&manifest, LEAN, "");
    let source = pkg.join("src/main.mkt");
    fs::write(&source, "fn main() { let x: u64 = 2; assert x < 3; }\n").unwrap();
    success(run(&pkg, &["prove"]));
    let recorded = fs::read_to_string(pkg.join("Kamotsu.lock")).unwrap();
    assert!(recorded.contains("saniwa_profile = \"makoto-linear/3\""));
    assert!(recorded.contains("main::main#s1.assert.1"));
    edit(&source, "x < 3", "x > 3");
    let refused = run(&pkg, &["check"]);
    assert_eq!(refused.code, 1, "{}", refused.summary());
    assert!(refused.has_error("K0201"), "{}", refused.summary());
}

#[test]
fn legacy_native_inputs_select_current_production_but_locked_build_checks_identity() {
    for profile in ["makoto-linear/1", "makoto-linear/2"] {
        let legacy_manifest = format!("proof_profile = \"{profile}\"\n");
        exercise_legacy_profile(profile, &legacy_manifest);
    }
}

#[test]
fn closed_test_migration_preserves_the_lock_on_partial_proof_and_failed_release() {
    let dir = Dir::new("closed-test-migration");
    let pkg = dir.path();
    let manifest = pkg.join("Kamotsu.toml");
    let lock = pkg.join("Kamotsu.lock");
    fs::create_dir(pkg.join("src")).unwrap();
    fs::write(
        &manifest,
        "[package]\nname='finite'\nversion='0.1.0'\nedition='2027'\n\
         [toolchain]\nmakoto='0.2.0'\nproof_profile='makoto-linear/5'\n\
         [library]\nmodules=['api']\n",
    ).unwrap();
    fs::write(
        pkg.join("src/api.mkt"),
        "fn sample() -> u8 { 7 }\n#[test]\nfn check_sample() { let x = sample(); assert x == 7; }\n",
    ).unwrap();
    success(run(pkg, &["prove"]));
    let original = fs::read_to_string(&lock).unwrap();
    assert!(original.contains("saniwa_profile = \"makoto-linear/5\""));
    edit(&manifest, "makoto-linear/5", "makoto-linear/4");
    let partial = run(pkg, &["prove", "--item", "api::check_sample"]);
    assert!(partial.has_error("K0305"), "{}", partial.summary());
    assert_eq!(fs::read_to_string(&lock).unwrap(), original);
    let failed = run(pkg, &["build", "--release", "--unreviewed"]);
    assert!(failed.has_error("K0301"), "{}", failed.summary());
    assert_eq!(fs::read_to_string(&lock).unwrap(), original);
    edit(&manifest, "makoto-linear/4", "makoto-linear/5");
    success(run(pkg, &["prove", "--item", "api::check_sample"]));
    assert_eq!(fs::read_to_string(&lock).unwrap(), original);
}

fn exercise_legacy_profile(profile: &str, legacy_manifest: &str) {
    let dir = Dir::new("legacy-native-profile");
    let pkg = scaffold(&dir);
    let manifest = pkg.join("Kamotsu.toml");
    let lock = pkg.join("Kamotsu.lock");
    let check_current_lock = || {
        let text = fs::read_to_string(&lock).unwrap();
        assert!(text.contains("saniwa_profile = \"makoto-linear/3\""));
        assert!(text.contains("portfolio = \"linear-elimination/3\""));
    };

    edit(&manifest, NATIVE, legacy_manifest);
    success(run(&pkg, &["check"]));
    success(run(&pkg, &["prove"]));
    check_current_lock();

    edit(&manifest, legacy_manifest, LEAN);
    edit(
        &lock,
        "saniwa_profile = \"makoto-linear/3\"",
        &format!("saniwa_profile = \"{profile}\""),
    );
    let previous = fs::read(&lock).unwrap();
    let stale = run(&pkg, &["build", "--release", "--unreviewed", "--locked"]);
    assert_eq!(stale.code, 1, "{}", stale.summary());
    assert!(stale.has_error("K0305"), "{}", stale.summary());
    assert_eq!(fs::read(&lock).unwrap(), previous);
    assert!(!pkg.join("target/release").exists());

    let partial = run(&pkg, &["prove", "--item", "main::main"]);
    assert!(partial.has_error("K0305"), "{}", partial.summary());
    assert_eq!(fs::read(&lock).unwrap(), previous);

    let source = pkg.join("src/main.mkt");
    let original = fs::read(&source).unwrap();
    fs::write(&source, "fn main() { assert false; }\n").unwrap();
    let failed = run(&pkg, &["build", "--release", "--unreviewed"]);
    assert!(failed.has_error("K0301"), "{}", failed.summary());
    assert_eq!(fs::read(&lock).unwrap(), previous);
    assert!(!pkg.join("target/release").exists());

    fs::write(source, original).unwrap();
    success(run(&pkg, &["prove"]));
    check_current_lock();
}

/// A package whose only obligation the native checker does not admit, with no proof
/// profile in its manifest.
fn admission_gap(dir: &Dir) -> PathBuf {
    let pkg = scaffold(dir);
    fs::write(
        pkg.join("src/main.mkt"),
        "spec fn count(n: int) -> int decreases n + 1 {\n\
           if n > 0 { 1 + count(n - 1) } else { 0 }\n\
         }\n\nfn main() {}\n",
    )
    .unwrap();
    edit(&pkg.join("Kamotsu.toml"), NATIVE, "");
    pkg
}

fn configure_lean(pkg: &Path) {
    edit(&pkg.join("Kamotsu.toml"), "[toolchain]\n", &format!("[toolchain]\n{LEAN}"));
}

#[test]
fn a_native_admission_gap_fails_without_a_configured_and_installed_lean() {
    let dir = Dir::new("compiler-admission-gap");
    let pkg = admission_gap(&dir);
    let native = kamotsu(&pkg, &["check"]);
    assert_eq!(native.code, 1, "{}", native.summary());
    assert!(native.has_error("K0207") && native.has_error("K0208"), "{}", native.summary());

    // An unlocked manifest with no preference must fail locally on this gap,
    // even on a maintainer machine that can run the independent Lean checker.
    assert!(!native.messages.iter().any(|m| m["message"].as_str().is_some_and(
        |s| s.contains("using the Lean profile")
    )), "{}", native.summary());
    configure_lean(&pkg);
    let missing = run(&pkg, &["check"]);
    assert_eq!(missing.code, 1, "{}", missing.summary());
    assert!(missing.has_error("K0207") && missing.has_error("K0208"), "{}", missing.summary());
}

#[test]
#[ignore = "requires the pinned Lean 4.30.0; run with `-- --ignored`"]
fn compilation_can_use_configured_lean_for_a_native_admission_gap() {
    common::require_lean();
    let dir = Dir::new("compiler-lean-fallback");
    let pkg = admission_gap(&dir);
    configure_lean(&pkg);
    // A hint for a removed obligation cannot prevent proof of the current source.
    fs::create_dir_all(pkg.join("proofs/main")).unwrap();
    fs::write(pkg.join("proofs/main/count.proof"), format!(
        "-- @goal main::count#d.spec_wf.99 sha256:{}\nfail\n", "0".repeat(64),
    )).unwrap();
    let checked = success(kamotsu(&pkg, &["check"]));
    assert!(checked.record("check").is_some());
    assert!(checked.messages.iter().any(|m| {
        m["kind"] == "status" && m["message"].as_str().is_some_and(|text| {
            text.contains("proof replay accepted all 1 obligations (saniwa/0.1)")
        })
    }), "{}", checked.summary());
    assert!(!pkg.join("Kamotsu.lock").exists());
}

#[test]
fn compiler_combines_replay_results_and_rejects_an_invalid_shift() {
    let dir = Dir::new("compiler-mixed-replay");
    let pkg = scaffold(&dir);
    // A package configured for Lean tries native replay first.
    edit(&pkg.join("Kamotsu.toml"), NATIVE, LEAN);
    let src = pkg.join("src/main.mkt");
    fs::write(&src, "spec fn rotr(x: u32, bits: u32) -> u32\n    requires 0 < bits < 32\n{ (x >> bits) | (x <<% (32u32 -% bits)) }\n\nfn main() {}\n").unwrap();
    let native = run(&pkg, &["check"]);
    let checked = success(kamotsu(&pkg, &["check"]));
    if native.code != 0 {
        assert!(checked.messages.iter().any(|m| m["message"].as_str().is_some_and(
            |s| s.contains("2 native, 1 Lean")
        )), "{}", checked.summary());
    }
    edit(&src, "0 < bits", "0 <= bits");
    let mutant = kamotsu(&pkg, &["check"]);
    assert_eq!(mutant.code, 1, "{}", mutant.summary());
    assert!(mutant.has_error("K0201") && mutant.has_error("K0208"), "{}", mutant.summary());
    assert!(!pkg.join("Kamotsu.lock").exists());
}
