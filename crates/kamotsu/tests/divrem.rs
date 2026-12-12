//! `examples/divrem` through the whole toolchain (acceptance package 5 of
//! `kotowari/06-bootstrap.md` §4) and its rejection fixture: with the `i32::MIN / -1` guard
//! dropped from `quot`, the obligations are regenerated, a `div_zero` obligation stays open
//! and no release is produced.
//!
//! The tests that need the pinned Lean or the native tools are ignored by default and fail
//! when they are asked to run without them (`-- --include-ignored` runs everything).
//! `KAMOTSU_JOBS` is passed through (default 2).

mod common;

use common::*;
use std::path::{Path, PathBuf};

fn divrem() -> PathBuf {
    repo().join("examples/divrem")
}

fn jobs() -> String {
    std::env::var("KAMOTSU_JOBS").unwrap_or_else(|_| "2".to_string())
}

fn run(pkg: &Path, args: &[&str]) -> Run {
    let jobs = jobs();
    kamotsu_env(pkg, args, &[("KAMOTSU_JOBS", jobs.as_str())])
}

fn read(p: &Path) -> Vec<u8> {
    std::fs::read(p).unwrap_or_else(|e| panic!("{}: {e}", p.display()))
}

fn release_files(pkg: &Path) -> (Vec<u8>, Vec<u8>) {
    let rel = pkg.join("target/release");
    (read(&rel.join("divrem")), read(&rel.join("divrem.ofuda")))
}

/// The goals that the committed proof scripts close (the baseline portfolio closes the rest).
const SCRIPTED: [&str; 4] = [
    "divrem::rem#s11.div_zero.1",
    "divrem::rem#s13.postcondition.1",
    "divrem::truncation#d.lemma.2",
    "divrem::truncation#d.lemma.3",
];

const OUTPUT: &[u8] = b"-3\n-1\n-3\n1\nundefined\nundefined\nundefined\n";

/// The tests that prove with the kernel of the committed lock, and the one that also
/// builds the executable, are reported as ignored or as failed on a host without what
/// they need, and never as passed.
#[test]
fn qualifications_never_pass_without_their_tools() {
    assert_lean_and_native_qualifications(&["divrem_check_test_build_release_and_verify"]);
    assert_lean_qualifications(&["dropping_the_min_by_minus_one_guard_leaves_div_zero_open"]);
}

/// What every host checks of the package: these commands need neither the kernel nor a
/// native tool.
fn check_fmt_lint_and_test(pkg: &Path) {
    let r = run(pkg, &["check"]);
    assert_eq!(r.code, 0, "check: {}", r.summary());
    let r = run(pkg, &["fmt", "--check"]);
    assert_eq!(r.code, 0, "fmt --check: {}", r.summary());
    let r = run(pkg, &["lint"]);
    assert_eq!(r.code, 0, "lint: {}", r.summary());
    let r = run(pkg, &["test"]);
    assert_eq!(r.code, 0, "test: {}", r.summary());
    assert_eq!(r.messages.iter().filter(|m| m["kind"] == "test").count(), 2);
    assert_eq!(r.messages.iter().filter(|m| m["kind"] == "example").count(), 7);
}

#[test]
fn divrem_check_fmt_lint_and_test() {
    let d = Dir::new("divrem-portable");
    copy_package(&divrem(), d.path());
    check_fmt_lint_and_test(d.path());
}

#[test]
#[ignore = "requires the pinned Lean 4.30.0 and the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn divrem_check_test_build_release_and_verify() {
    require_lean_and_native_tools();
    let d = Dir::new("divrem");
    let pkg = d.path();
    copy_package(&divrem(), pkg);

    check_fmt_lint_and_test(pkg);
    let r = run(pkg, &["test", "--native"]);
    assert_eq!(r.code, 0, "test --native: {}", r.summary());
    assert!(!r.has_error("K0505") && !r.messages.iter().any(|m| m["code"] == "K0506"), "{}", r.summary());

    // The interpreter and the checked build agree on main.
    let out = run(pkg, &["run"]);
    assert_eq!(out.code, 0, "run: {}", out.summary());
    assert_eq!(out.stdout, OUTPUT);
    let r = run(pkg, &["build"]);
    assert_eq!(r.code, 0, "build: {}", r.summary());
    let native = std::process::Command::new(pkg.join("target/debug/divrem")).output().unwrap();
    assert_eq!(native.status.code(), Some(0));
    assert_eq!(native.stdout, OUTPUT);

    // Release, then independent verification with the built-in strict policy.
    let r = run(pkg, &["build", "--release", "--unreviewed"]);
    assert_eq!(r.code, 0, "build --release: {}", r.summary());
    let rel = pkg.join("target/release");
    assert!(rel.join("divrem").is_file() && rel.join("divrem.ofuda").is_file() && rel.join("divrem.evidence").is_dir());
    let released = std::process::Command::new(rel.join("divrem")).output().unwrap();
    assert_eq!(released.stdout, OUTPUT);
    let ofuda = ofuda::read_ofuda(&read(&rel.join("divrem.ofuda"))).expect("the Ofuda decodes strictly");
    assert_eq!(ofuda.summary.total, 42);
    assert_eq!(ofuda.summary.proved, 42);
    assert!(ofuda.assumptions.is_empty());
    assert_eq!(ofuda.stage.as_str(), "S0");
    assert!(ofuda.codegen.reproducible);
    let wording: String = r.messages.iter().filter(|m| m["kind"] == "status").map(|m| m["message"].as_str().unwrap_or("").to_lowercase()).collect::<Vec<_>>().join("\n");
    assert!(wording.contains("native code generated (trusted back end, stage s0)"), "{wording}");
    assert!(!wording.contains("validated") && !wording.contains("verified"), "release output claims more than happened:\n{wording}");

    // The lock written by the release records the committed scripts for exactly the scripted
    // goals and the baseline portfolio for every other one.
    let lock = ofuda::Lock::parse(&std::fs::read_to_string(pkg.join("Kamotsu.lock")).unwrap(), makoto_base::FileId(0)).unwrap();
    for rec in &ofuda.obligations {
        let id = rec.id.as_str();
        let proof = lock.get(id).unwrap_or_else(|| panic!("{id} is not in the lock")).proof.clone();
        if SCRIPTED.contains(&id) {
            assert!(matches!(proof, Some(ofuda::ProofRef::Script(_))), "{id}: {proof:?}");
        } else {
            assert!(matches!(proof, Some(ofuda::ProofRef::Portfolio(_))), "{id}: {proof:?}");
        }
    }

    let v = run(pkg, &["verify", "--unreviewed", "target/release/divrem.ofuda", "target/release/divrem"]);
    assert_eq!(v.code, 0, "verify: {}", v.summary());
    assert_eq!(v.record("verify").expect("a verify record")["outcome"], "accepted");

    // Reproducibility: a second, locked release of the unchanged package gives byte-identical
    // Core, goal list and executable, and is accepted again.
    let (exe1, ofuda1) = release_files(pkg);
    let r = run(pkg, &["build", "--release", "--unreviewed", "--locked"]);
    assert_eq!(r.code, 0, "second release (--locked): {}", r.summary());
    let (exe2, ofuda2) = release_files(pkg);
    assert_eq!(exe1, exe2, "the executable differs between two release builds");
    let (o1, o2) = (ofuda::read_ofuda(&ofuda1).unwrap(), ofuda::read_ofuda(&ofuda2).unwrap());
    assert_eq!(o1.core, o2.core);
    let goals = |o: &ofuda::Ofuda| o.obligations.iter().map(|x| (x.id.to_string(), x.goal)).collect::<Vec<_>>();
    assert_eq!(goals(&o1), goals(&o2));
    let v = run(pkg, &["verify", "--unreviewed", "target/release/divrem.ofuda", "target/release/divrem"]);
    assert_eq!(v.code, 0, "verify after the locked release: {}", v.summary());
    assert_eq!(v.record("verify").expect("a verify record")["outcome"], "accepted");
}

#[test]
#[ignore = "requires the pinned Lean 4.30.0; run with `-- --ignored`"]
fn dropping_the_min_by_minus_one_guard_leaves_div_zero_open() {
    require_lean();
    let d = Dir::new("divrem-guard");
    let pkg = d.path();
    copy_package(&divrem(), pkg);

    // The rejection fixture of ch. 06 §4 #5: `quot` no longer refuses `i32::MIN / -1`.
    edit(&pkg.join("src/divrem.mkt"), "    if x == i32::MIN && y == -1 {\n        return None;\n    }\n", "");
    let r = run(pkg, &["build", "--release", "--unreviewed"]);
    assert_eq!(r.code, 1, "{}", r.summary());
    assert!(r.has_error("K0301"), "{}", r.summary());
    let open: Vec<String> = r.messages_of("K0201");
    let ids: Vec<&str> = open.iter().map(|m| m.split('`').nth(1).unwrap_or("")).collect();
    // The refusal: `x / y` is no longer guarded against `i32::MIN / -1`.
    assert!(ids.contains(&"divrem::quot#s4.div_zero.1"), "{open:?}");
    // The only other goal that may be open is the postcondition at the `Some` return. It is
    // valid relative to the range fact the open `div_zero` obligation licenses (which excludes
    // `i32::MIN / -1`), but the baseline portfolio does not find that case split (observed
    // open on 2026-12-01).
    assert!(ids.iter().all(|id| ["divrem::quot#s4.div_zero.1", "divrem::quot#s6.postcondition.1"].contains(id)), "{open:?}");
    // No release was produced.
    assert!(!pkg.join("target/release").exists());
    assert!(!pkg.join("target/releases").read_dir().map(|mut x| x.next().is_some()).unwrap_or(false));
    assert!(!pkg.join("target/kamotsu/staging").read_dir().map(|mut x| x.next().is_some()).unwrap_or(false));
}
