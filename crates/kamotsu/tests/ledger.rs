//! `examples/ledger` through the whole toolchain (acceptance package 7 of
//! `kotowari/06-bootstrap.md` §4) and its rejection fixture: with the credit changed to
//! `amount + 1`, the obligations are regenerated, the credit and conservation postconditions
//! stay open and no release is produced; on the package's own inputs, which do not make the
//! mutant overflow, the interpreter refuses it at the postcondition.
//!
//! The tests that need the pinned Lean or the native tools are ignored by default and fail
//! when they are asked to run without them (`-- --include-ignored` runs everything).
//! `KAMOTSU_JOBS` is passed through (default 2).

mod common;

use common::*;
use std::path::{Path, PathBuf};

fn ledger() -> PathBuf {
    repo().join("examples/ledger")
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
    (read(&rel.join("ledger")), read(&rel.join("ledger.ofuda")))
}

/// The goals that the committed proof scripts close (the baseline portfolio closes the rest).
const SCRIPTED: [&str; 4] = [
    "ledger::@example1#d.example.3",
    "ledger::sum_update#d.lemma.1",
    "ledger::sum_update#s2.assert.1",
    "ledger::sum_update#s4.assert.1",
];

const OUTPUT: &[u8] = b"true\n70\n50\n30\nfalse\n";

/// The tests that prove with the kernel of the committed lock, and the one that also
/// builds the executable, are reported as ignored or as failed on a host without what
/// they need, and never as passed.
#[test]
fn qualifications_never_pass_without_their_tools() {
    assert_lean_and_native_qualifications(&["ledger_check_test_build_release_and_verify"]);
    assert_lean_qualifications(&["crediting_one_unit_too_many_leaves_the_postconditions_open"]);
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
    assert_eq!(r.messages.iter().filter(|m| m["kind"] == "example").count(), 3);
}

#[test]
fn ledger_check_fmt_lint_and_test() {
    let d = Dir::new("ledger-portable");
    copy_package(&ledger(), d.path());
    check_fmt_lint_and_test(d.path());
}

#[test]
#[ignore = "requires the pinned Lean 4.30.0 and the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn ledger_check_test_build_release_and_verify() {
    require_lean_and_native_tools();
    let d = Dir::new("ledger");
    let pkg = d.path();
    copy_package(&ledger(), pkg);

    check_fmt_lint_and_test(pkg);
    let r = run(pkg, &["test", "--native"]);
    assert_eq!(r.code, 0, "test --native: {}", r.summary());
    assert!(!r.has_error("K0505") && !r.messages.iter().any(|m| m["code"] == "K0506"), "{}", r.summary());

    // The interpreter and the checked build agree on main (exit status 0: the first transfer
    // succeeds).
    let out = run(pkg, &["run"]);
    assert_eq!(out.code, 0, "run: {}", out.summary());
    assert_eq!(out.stdout, OUTPUT);
    let r = run(pkg, &["build"]);
    assert_eq!(r.code, 0, "build: {}", r.summary());
    let native = std::process::Command::new(pkg.join("target/debug/ledger")).output().unwrap();
    assert_eq!(native.status.code(), Some(0));
    assert_eq!(native.stdout, OUTPUT);

    // Release, then independent verification with the built-in strict policy.
    let r = run(pkg, &["build", "--release", "--unreviewed"]);
    assert_eq!(r.code, 0, "build --release: {}", r.summary());
    let rel = pkg.join("target/release");
    assert!(rel.join("ledger").is_file() && rel.join("ledger.ofuda").is_file() && rel.join("ledger.evidence").is_dir());
    let released = std::process::Command::new(rel.join("ledger")).output().unwrap();
    assert_eq!(released.status.code(), Some(0));
    assert_eq!(released.stdout, OUTPUT);
    let ofuda = ofuda::read_ofuda(&read(&rel.join("ledger.ofuda"))).expect("the Ofuda decodes strictly");
    assert_eq!(ofuda.summary.total, 77);
    assert_eq!(ofuda.summary.proved, 77);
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

    let v = run(pkg, &["verify", "--unreviewed", "target/release/ledger.ofuda", "target/release/ledger"]);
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
    let v = run(pkg, &["verify", "--unreviewed", "target/release/ledger.ofuda", "target/release/ledger"]);
    assert_eq!(v.code, 0, "verify after the locked release: {}", v.summary());
    assert_eq!(v.record("verify").expect("a verify record")["outcome"], "accepted");
}

/// The rejection fixture of ch. 06 §4 #7: the credit is `amount + 1`.
fn credit_one_too_many(name: &str) -> Dir {
    let d = Dir::new(name);
    copy_package(&ledger(), d.path());
    edit(&d.path().join("src/ledger.mkt"), "    ledger[to] += amount;\n", "    ledger[to] += amount + 1;\n");
    d
}

#[test]
fn crediting_one_unit_too_many_is_refused_by_the_compiler_and_caught_by_the_interpreter() {
    let d = credit_one_too_many("ledger-credit-interpreter");
    let pkg = d.path();

    // The compiler refuses the mutant before the interpreter can execute the tests or examples.
    let r = kamotsu_without_lean(pkg, &["test"]);
    assert_eq!(r.code, 1, "{}", r.summary());
    assert!(r.has_error("K0208"), "{}", r.summary());
    assert!(r.record("test").is_none() && r.record("example").is_none());

    // Exercise the interpreter component's contract checking independently.
    let package = kamotsu::load(pkg).unwrap_or_else(|e| panic!("{:?}", e.diagnostics));
    let interp = makoto_interp::Interpreter::new(package.program()).unwrap();
    let both = ["ledger::transfer#s24.postcondition.2", "ledger::transfer#s24.postcondition.6"];
    let violations = |run: &makoto_interp::Run| run.violations.iter().map(|v| v.id.to_string()).collect::<Vec<_>>();
    let tests = interp.run_tests(&mut std::io::sink()).unwrap();
    let failed: Vec<_> = tests.tests.iter().filter(|test| !test.passed()).collect();
    assert_eq!(failed.len(), 1);
    assert_eq!(failed[0].name.to_string(), "main::transfer_leaves_other_slots");
    assert_eq!(violations(&failed[0].run), both);
    let examples = interp.run_examples(&mut std::io::sink()).unwrap();
    let failed: Vec<_> = examples.examples.iter().filter(|example| !example.passed()).collect();
    assert_eq!(failed.len(), 2);
    assert!(failed.iter().all(|example| violations(example.run.as_ref().unwrap()) == both));
}

#[test]
#[ignore = "requires the pinned Lean 4.30.0; run with `-- --ignored`"]
fn crediting_one_unit_too_many_leaves_the_postconditions_open() {
    require_lean();
    let d = credit_one_too_many("ledger-credit");
    let pkg = d.path();

    // Statically, with the obligations regenerated: the credit and conservation clauses are
    // open at the successful return. (The two additions of the mutant can also overflow on
    // other inputs, so their `overflow` obligations are open too.)
    let r = run(pkg, &["build", "--release", "--unreviewed"]);
    assert_eq!(r.code, 1, "{}", r.summary());
    assert!(r.has_error("K0301"), "{}", r.summary());
    let open: Vec<String> = r.messages_of("K0201");
    let mut ids: Vec<&str> = open.iter().map(|m| m.split('`').nth(1).unwrap_or("")).collect();
    ids.sort();
    assert_eq!(
        ids,
        vec![
            "ledger::transfer#s19.overflow.1",
            "ledger::transfer#s20.overflow.1",
            "ledger::transfer#s24.postcondition.2",
            "ledger::transfer#s24.postcondition.6",
        ],
        "{open:?}"
    );
    // No release was produced.
    assert!(!pkg.join("target/release").exists());
    assert!(!pkg.join("target/releases").read_dir().map(|mut x| x.next().is_some()).unwrap_or(false));
    assert!(!pkg.join("target/kamotsu/staging").read_dir().map(|mut x| x.next().is_some()).unwrap_or(false));
}
