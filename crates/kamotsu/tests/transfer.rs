//! `examples/transfer` through the whole toolchain (acceptance package 2 of
//! `kotowari/06-bootstrap.md` §4), its two rejection fixtures, reproducibility (§5 item 4),
//! and the atomicity of a release (`kotowari/05-toolchain.md` §2).
//!
//! The tests that need the pinned Lean or the native tools are ignored by default and fail
//! when they are asked to run without them (`-- --include-ignored` runs everything).

mod common;

use common::*;
use std::path::Path;

fn read(p: &Path) -> Vec<u8> {
    std::fs::read(p).unwrap_or_else(|e| panic!("{}: {e}", p.display()))
}

fn release_files(pkg: &Path) -> (Vec<u8>, Vec<u8>) {
    let rel = pkg.join("target/release");
    (read(&rel.join("transfer")), read(&rel.join("transfer.ofuda")))
}

/// The tests that release the package are reported as ignored or as failed on a host
/// without Lean or without the native tools, and never as passed.
#[test]
fn release_qualifications_never_pass_without_lean_and_the_native_tools() {
    assert_lean_and_native_qualifications(&[
        "transfer_check_test_build_release_and_verify",
        "the_stock_producer_is_deterministic",
        "a_debit_before_the_failure_return_is_refused_and_keeps_the_earlier_release",
    ]);
}

/// What every host checks of the package: these commands need neither the kernel nor a
/// native tool.
fn check_fmt_lint_and_test(pkg: &Path) {
    let r = kamotsu(pkg, &["check"]);
    assert_eq!(r.code, 0, "check: {}", r.summary());
    let r = kamotsu(pkg, &["fmt", "--check"]);
    assert_eq!(r.code, 0, "fmt --check: {}", r.summary());
    let r = kamotsu(pkg, &["lint"]);
    assert_eq!(r.code, 0, "lint: {}", r.summary());
    let r = kamotsu(pkg, &["test"]);
    assert_eq!(r.code, 0, "test: {}", r.summary());
    assert_eq!(r.messages.iter().filter(|m| m["kind"] == "test").count(), 2);
    assert_eq!(r.messages.iter().filter(|m| m["kind"] == "example").count(), 4);
}

#[test]
fn transfer_check_fmt_lint_and_test() {
    let d = Dir::new("transfer-portable");
    copy_package(&transfer(), d.path());
    check_fmt_lint_and_test(d.path());
}

#[test]
#[ignore = "requires the pinned Lean 4.30.0 and the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn transfer_check_test_build_release_and_verify() {
    require_lean_and_native_tools();
    let d = Dir::new("transfer");
    let pkg = d.path();
    copy_package(&transfer(), pkg);

    check_fmt_lint_and_test(pkg);
    let r = kamotsu(pkg, &["test", "--native"]);
    assert_eq!(r.code, 0, "test --native: {}", r.summary());
    assert!(!r.has_error("K0505") && !r.messages.iter().any(|m| m["code"] == "K0506"), "{}", r.summary());
    // One native record per test and example, each run natively and agreeing.
    for (kind, n) in [("test", 2), ("example", 4)] {
        let native: Vec<_> = r.messages.iter().filter(|m| m["kind"] == kind && m["mode"] == "native").collect();
        assert_eq!(native.len(), n, "{}", r.summary());
        assert!(native.iter().all(|m| m["passed"] == true && m["skipped"] == false), "{}", r.summary());
    }

    // The interpreter and the checked build agree on main.
    let run = kamotsu(pkg, &["run"]);
    assert_eq!(run.code, 0, "run: {}", run.summary());
    assert_eq!(run.stdout, b"true 70 50\nfalse 70 50\nfalse 70 18446744073709551614\n");
    let r = kamotsu(pkg, &["build"]);
    assert_eq!(r.code, 0, "build: {}", r.summary());
    let native = std::process::Command::new(pkg.join("target/debug/transfer")).output().unwrap();
    assert_eq!(native.status.code(), Some(0));
    assert_eq!(native.stdout, run.stdout);

    // Release, then independent verification with the built-in strict policy.
    let r = kamotsu(pkg, &["build", "--release", "--unreviewed"]);
    assert_eq!(r.code, 0, "build --release: {}", r.summary());
    let rel = pkg.join("target/release");
    assert!(rel.join("transfer").is_file() && rel.join("transfer.ofuda").is_file() && rel.join("transfer.evidence").is_dir());
    let released = std::process::Command::new(rel.join("transfer")).output().unwrap();
    assert_eq!(released.stdout, run.stdout);
    let ofuda = ofuda::read_ofuda(&read(&rel.join("transfer.ofuda"))).expect("the Ofuda decodes strictly");
    assert_eq!(ofuda.summary.total, ofuda.summary.proved);
    assert!(ofuda.summary.total >= 20);
    assert!(ofuda.assumptions.is_empty());
    assert_eq!(ofuda.stage.as_str(), "S0");
    assert!(ofuda.codegen.reproducible);
    let wording: String = r.messages.iter().filter(|m| m["kind"] == "status").map(|m| m["message"].as_str().unwrap_or("").to_lowercase()).collect::<Vec<_>>().join("\n");
    assert!(wording.contains("native code generated (trusted back end, stage s0)"), "{wording}");
    assert!(!wording.contains("validated") && !wording.contains("verified"), "release output claims more than happened:\n{wording}");

    let v = kamotsu(pkg, &["verify", "--unreviewed", "target/release/transfer.ofuda", "target/release/transfer"]);
    assert_eq!(v.code, 0, "verify: {}", v.summary());
    let rec = v.record("verify").expect("a verify record");
    assert_eq!(rec["outcome"], "accepted");

    // Explain and audit work on the verified package.
    let id = ofuda.obligations[0].id.as_str().to_string();
    let e = kamotsu(pkg, &["explain", &id]);
    assert_eq!(e.code, 0, "explain: {}", e.summary());
    assert!(e.record("explain").unwrap()["status"].as_str().unwrap().contains("records a proof"));
    let a = kamotsu(pkg, &["audit"]);
    assert_eq!(a.code, 0, "audit: {}", a.summary());

    // Reproducibility (a): an unchanged package rebuilt, under --locked, gives byte-identical
    // Core, goal list and executable.
    let (exe1, ofuda1) = release_files(pkg);
    let r = kamotsu(pkg, &["build", "--release", "--unreviewed", "--locked"]);
    assert_eq!(r.code, 0, "second release (--locked): {}", r.summary());
    let (exe2, ofuda2) = release_files(pkg);
    assert_eq!(exe1, exe2, "the executable differs between two release builds");
    let (o1, o2) = (ofuda::read_ofuda(&ofuda1).unwrap(), ofuda::read_ofuda(&ofuda2).unwrap());
    assert_eq!(o1.core, o2.core);
    let goals = |o: &ofuda::Ofuda| o.obligations.iter().map(|x| (x.id.to_string(), x.goal)).collect::<Vec<_>>();
    assert_eq!(goals(&o1), goals(&o2));
}

#[test]
#[ignore = "requires the pinned Lean 4.30.0 and the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn the_stock_producer_is_deterministic() {
    require_lean_and_native_tools();
    // Reproducibility (b): with no evidence cache, two productions give byte-identical
    // evidence and therefore a byte-identical Ofuda.
    let (a, b) = (Dir::new("det-a"), Dir::new("det-b"));
    copy_package(&transfer(), a.path());
    copy_package(&transfer(), b.path());
    let off = [("KAMOTSU_EVIDENCE_CACHE", "off")];
    let (ra, rb) = std::thread::scope(|s| {
        let ta = s.spawn(|| kamotsu_env(a.path(), &["build", "--release", "--unreviewed"], &off));
        let tb = s.spawn(|| kamotsu_env(b.path(), &["build", "--release", "--unreviewed"], &off));
        (ta.join().unwrap(), tb.join().unwrap())
    });
    assert_eq!(ra.code, 0, "{}", ra.summary());
    assert_eq!(rb.code, 0, "{}", rb.summary());
    let (exe_a, ofuda_a) = release_files(a.path());
    let (exe_b, ofuda_b) = release_files(b.path());
    assert_eq!(exe_a, exe_b);
    assert_eq!(ofuda_a, ofuda_b, "two stock productions gave different Ofudas");
    let o = ofuda::read_ofuda(&ofuda_a).unwrap();
    for rec in &o.obligations {
        let name = rec.evidence.unwrap().to_hex();
        assert_eq!(read(&a.path().join("target/release/transfer.evidence").join(&name)), read(&b.path().join("target/release/transfer.evidence").join(&name)));
    }
}

#[test]
#[ignore = "requires the pinned Lean 4.30.0 and the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn a_debit_before_the_failure_return_is_refused_and_keeps_the_earlier_release() {
    require_lean_and_native_tools();
    let d = Dir::new("debit-first");
    let pkg = d.path();
    copy_package(&transfer(), pkg);
    let good = kamotsu(pkg, &["build", "--release", "--unreviewed"]);
    assert_eq!(good.code, 0, "{}", good.summary());
    let before = release_files(pkg);
    let releases = || std::fs::read_dir(pkg.join("target/releases")).unwrap().count();
    let n = releases();

    // The rejection fixture of ch. 06 §4 #2: debit before the failure return.
    edit(
        &pkg.join("src/bank.mkt"),
        "    if to > u64::MAX - amount {\n        return false;\n    }\n    from -= amount;\n",
        "    from -= amount;\n    if to > u64::MAX - amount {\n        return false;\n    }\n",
    );
    let r = kamotsu(pkg, &["build", "--release", "--unreviewed"]);
    assert_eq!(r.code, 1, "{}", r.summary());
    assert!(r.has_error("K0301"), "{}", r.summary());
    let open = r.messages_of("K0201");
    assert!(open.iter().any(|m| m.contains("bank::transfer#") && m.contains(".postcondition.")), "{open:?}");
    assert!(open.iter().all(|m| m.contains(".postcondition.")), "only postconditions may be open: {open:?}");
    // Nothing new was published and the earlier release is intact.
    assert_eq!(release_files(pkg), before);
    assert_eq!(releases(), n);
    assert!(!pkg.join("target/kamotsu/staging").read_dir().map(|mut x| x.next().is_some()).unwrap_or(false));
}

#[test]
fn passing_the_same_balance_twice_is_a_loan_error() {
    let d = Dir::new("same-balance");
    let pkg = d.path();
    copy_package(&transfer(), pkg);
    edit(&pkg.join("src/main.mkt"), "let ok = transfer(&mut a, &mut b, 30);", "let ok = transfer(&mut a, &mut a, 30);");
    let r = kamotsu(pkg, &["check"]);
    assert_eq!(r.code, 1, "{}", r.summary());
    // Shimenawa: two exclusive loans of one root in one argument list.
    assert_eq!(r.errors(), vec!["E0652".to_string()], "{}", r.summary());
    let r = kamotsu(pkg, &["build", "--release", "--unreviewed"]);
    assert_eq!(r.code, 1);
    assert!(!pkg.join("target/release").exists());
}
