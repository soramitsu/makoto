//! `examples/codec` through the whole toolchain (acceptance package 3 of
//! `kotowari/06-bootstrap.md` §4: a little-endian `u16` in `[u8; 2]`, the codec and its caller
//! in separate modules) and its rejection fixture (the byte positions swapped in the decoder
//! only → the `postcondition` obligation of `decode` open).
//!
//! Two obligations are discharged by committed proof scripts (`proofs/codec/*.proof`), the
//! rest by the baseline portfolio.
//!
//! The tests that need the pinned Lean or the native tools are ignored by default and fail
//! when they are asked to run without them (`-- --include-ignored` runs everything).
//! `KAMOTSU_JOBS`, when set in the environment of the test, is passed on to `kamotsu`.

mod common;

use common::*;
use std::path::{Path, PathBuf};

const NAME: &str = "codec";

/// The obligations proved by committed scripts rather than by the portfolio.
const SCRIPTED: [&str; 2] = ["codec::encode_decode#d.lemma.1", "codec::decode#s8.postcondition.1"];

fn package() -> PathBuf {
    repo().join("examples").join(NAME)
}

fn k(pkg: &Path, args: &[&str]) -> Run {
    match std::env::var("KAMOTSU_JOBS") {
        Ok(jobs) => kamotsu_env(pkg, args, &[("KAMOTSU_JOBS", jobs.as_str())]),
        Err(_) => kamotsu(pkg, args),
    }
}

fn read(p: &Path) -> Vec<u8> {
    std::fs::read(p).unwrap_or_else(|e| panic!("{}: {e}", p.display()))
}

fn release_files(pkg: &Path) -> (Vec<u8>, Vec<u8>) {
    let rel = pkg.join("target/release");
    (read(&rel.join(NAME)), read(&rel.join(format!("{NAME}.ofuda"))))
}

fn lock(path: &Path) -> ofuda::Lock {
    ofuda::Lock::parse(&std::fs::read_to_string(path).unwrap(), makoto_base::FileId(0)).unwrap()
}

/// The ids of the obligations a refused release reports open (`K0201`).
fn open_ids(r: &Run) -> Vec<String> {
    r.messages
        .iter()
        .filter(|m| m["kind"] == "diagnostic" && m["code"] == "K0201")
        .map(|m| {
            let text = m["message"].as_str().unwrap_or("");
            text.split('`').nth(1).unwrap_or(text).to_string()
        })
        .collect()
}

/// Axioms the kernel admits without a ledger entry; anything else (a native-evaluation
/// axiom in particular) must not appear in a release.
const STANDARD_AXIOMS: [&str; 3] = ["propext", "Quot.sound", "Classical.choice"];

/// The tests that prove with the kernel of the committed lock, and the one that also
/// builds the executable, are reported as ignored or as failed on a host without what
/// they need, and never as passed.
#[test]
fn qualifications_never_pass_without_their_tools() {
    assert_lean_and_native_qualifications(&["codec_check_test_build_release_and_verify"]);
    assert_lean_qualifications(&["a_decoder_with_swapped_bytes_is_refused_for_its_postcondition"]);
}

/// What every host checks of the package: these commands need neither the kernel nor a
/// native tool.
fn check_fmt_lint_and_test(pkg: &Path) {
    let r = k(pkg, &["check"]);
    assert_eq!(r.code, 0, "check: {}", r.summary());
    let r = k(pkg, &["fmt", "--check"]);
    assert_eq!(r.code, 0, "fmt --check: {}", r.summary());
    let r = k(pkg, &["lint"]);
    assert_eq!(r.code, 0, "lint: {}", r.summary());
    let r = k(pkg, &["test"]);
    assert_eq!(r.code, 0, "test: {}", r.summary());
    assert_eq!(r.messages.iter().filter(|m| m["kind"] == "test").count(), 2);
    assert_eq!(r.messages.iter().filter(|m| m["kind"] == "example").count(), 6);
}

#[test]
fn codec_check_fmt_lint_and_test() {
    let d = Dir::new(&format!("{NAME}-portable"));
    copy_package(&package(), d.path());
    check_fmt_lint_and_test(d.path());
}

#[test]
#[ignore = "requires the pinned Lean 4.30.0 and the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn codec_check_test_build_release_and_verify() {
    require_lean_and_native_tools();
    let d = Dir::new(NAME);
    let pkg = d.path();
    copy_package(&package(), pkg);

    check_fmt_lint_and_test(pkg);
    let r = k(pkg, &["test", "--native"]);
    assert_eq!(r.code, 0, "test --native: {}", r.summary());
    assert!(!r.has_error("K0505") && !r.messages.iter().any(|m| m["code"] == "K0506"), "{}", r.summary());
    assert_eq!(r.messages.iter().filter(|m| m["kind"] == "test" && m["mode"] == "native").count(), 2, "{}", r.summary());
    // Native examples are reported in status lines only (no `example` record in native mode);
    // every test and example ran natively and agreed.
    let native = r.messages.iter().filter(|m| m["kind"] == "status" && m["component"] == "Native").filter_map(|m| m["message"].as_str()).find(|s| s.contains("agree with the interpreter")).unwrap_or("");
    assert!(native.starts_with("8 agree with the interpreter, 0 disagree, 0 not run natively"), "{native}");

    // The interpreter and the checked build agree on main: the caller's round trip of 0xBEEF
    // and the two bytes of 0x1234.
    let run = k(pkg, &["run"]);
    assert_eq!(run.code, 0, "run: {}", run.summary());
    assert_eq!(run.stdout, b"48879\n52 18\n");
    let r = k(pkg, &["build"]);
    assert_eq!(r.code, 0, "build: {}", r.summary());
    let native = std::process::Command::new(pkg.join("target/debug").join(NAME)).output().unwrap();
    assert_eq!(native.status.code(), Some(0));
    assert_eq!(native.stdout, run.stdout);

    // Release, then independent verification with the built-in strict policy.
    let r = k(pkg, &["build", "--release", "--unreviewed"]);
    assert_eq!(r.code, 0, "build --release: {}", r.summary());
    let rel = pkg.join("target/release");
    assert!(rel.join(NAME).is_file() && rel.join(format!("{NAME}.ofuda")).is_file() && rel.join(format!("{NAME}.evidence")).is_dir());
    let released = std::process::Command::new(rel.join(NAME)).output().unwrap();
    assert_eq!(released.status.code(), Some(0));
    assert_eq!(released.stdout, run.stdout);
    let ofuda = ofuda::read_ofuda(&read(&rel.join(format!("{NAME}.ofuda")))).expect("the Ofuda decodes strictly");
    assert_eq!(ofuda.summary.total, 52);
    assert_eq!(ofuda.summary.total, ofuda.summary.proved);
    assert!(ofuda.assumptions.is_empty());
    assert_eq!(ofuda.stage.as_str(), "S0");
    assert!(ofuda.codegen.reproducible);
    for o in &ofuda.obligations {
        assert!(o.axioms.iter().all(|a| STANDARD_AXIOMS.contains(&a.as_str())), "{}: {:?}", o.id.as_str(), o.axioms);
    }
    // Both round-trip lemmas and the caller's postcondition are among the proved obligations.
    for id in ["codec::decode_encode#d.lemma.1", "codec::encode_decode#d.lemma.1", "wire::round_trip#s5.postcondition.1"] {
        assert!(ofuda.obligations.iter().any(|o| o.id.as_str() == id), "{id}");
    }
    let wording: String = r.messages.iter().filter(|m| m["kind"] == "status").map(|m| m["message"].as_str().unwrap_or("").to_lowercase()).collect::<Vec<_>>().join("\n");
    assert!(wording.contains("native code generated (trusted back end, stage s0)"), "{wording}");
    assert!(!wording.contains("validated") && !wording.contains("verified"), "release output claims more than happened:\n{wording}");

    // The committed lock is the one the release regenerates from these sources; it records
    // the two scripted obligations by their script digests and every other one as proved by
    // the portfolio.
    let regenerated = lock(&pkg.join("Kamotsu.lock"));
    assert_eq!(regenerated.entries(), lock(&package().join("Kamotsu.lock")).entries(), "examples/{NAME}/Kamotsu.lock is not current");
    for e in regenerated.entries() {
        let scripted = SCRIPTED.contains(&e.id.as_str());
        match &e.proof {
            Some(ofuda::ProofRef::Script(_)) => assert!(scripted, "{} is proved by a script", e.id.as_str()),
            Some(ofuda::ProofRef::Portfolio(_)) => assert!(!scripted, "{} is proved by the portfolio", e.id.as_str()),
            None => panic!("{} has no proof in the lock", e.id.as_str()),
        }
    }

    let v = k(pkg, &["verify", "--unreviewed", &format!("target/release/{NAME}.ofuda"), &format!("target/release/{NAME}")]);
    assert_eq!(v.code, 0, "verify: {}", v.summary());
    assert_eq!(v.record("verify").expect("a verify record")["outcome"], "accepted");

    // Reproducibility: an unchanged package rebuilt under --locked gives byte-identical Core,
    // goal list and executable, and verifies again.
    let (exe1, ofuda1) = release_files(pkg);
    let r = k(pkg, &["build", "--release", "--unreviewed", "--locked"]);
    assert_eq!(r.code, 0, "second release (--locked): {}", r.summary());
    let (exe2, ofuda2) = release_files(pkg);
    assert_eq!(exe1, exe2, "the executable differs between two release builds");
    let (o1, o2) = (ofuda::read_ofuda(&ofuda1).unwrap(), ofuda::read_ofuda(&ofuda2).unwrap());
    assert_eq!(o1.core, o2.core);
    let goals = |o: &ofuda::Ofuda| o.obligations.iter().map(|x| (x.id.to_string(), x.goal)).collect::<Vec<_>>();
    assert_eq!(goals(&o1), goals(&o2));
    let v = k(pkg, &["verify", "--unreviewed", &format!("target/release/{NAME}.ofuda"), &format!("target/release/{NAME}")]);
    assert_eq!(v.code, 0, "verify after --locked: {}", v.summary());
    assert_eq!(v.record("verify").expect("a verify record")["outcome"], "accepted");
}

#[test]
#[ignore = "requires the pinned Lean 4.30.0; run with `-- --ignored`"]
fn a_decoder_with_swapped_bytes_is_refused_for_its_postcondition() {
    require_lean();
    let d = Dir::new("codec-swapped");
    let pkg = d.path();
    copy_package(&package(), pkg);
    let committed = lock(&pkg.join("Kamotsu.lock"));
    const OPEN: &str = "codec::decode#s8.postcondition.1";

    // The rejection fixture of ch. 06 §4 #3: the decoder reads the bytes big-endian; the
    // encoder, the models and the caller are unchanged.
    edit(&pkg.join("src/codec.mkt"), "(b[0] as u16) | ((b[1] as u16) << 8)", "(b[1] as u16) | ((b[0] as u16) << 8)");
    let r = kamotsu_without_lean(pkg, &["check"]);
    assert_eq!(r.code, 1, "compiler must refuse the mutant: {}", r.summary());
    assert!(r.has_error("K0201"), "{}", r.summary());
    let r = k(pkg, &["build", "--release", "--unreviewed"]);
    assert_eq!(r.code, 1, "{}", r.summary());
    assert!(r.has_error("K0301"), "{}", r.summary());
    assert_eq!(open_ids(&r), vec![OPEN.to_string()], "{}", r.summary());
    assert!(r.messages_of("K0201")[0].contains("(postcondition)"), "{:?}", r.messages_of("K0201"));
    // The committed script for that postcondition was written for the original goal: it is
    // reported stale, retried against the regenerated goal, and not accepted.
    assert!(r.messages.iter().any(|m| m["code"] == "K0204" && m["message"].as_str().unwrap_or("").contains(OPEN)), "{}", r.summary());

    // Obligations were regenerated and the lock rewritten: the open obligation's goal is not
    // the committed one, and the lock records no proof for it.
    let rewritten = lock(&pkg.join("Kamotsu.lock"));
    let entry = rewritten.get(OPEN).expect("the open obligation is in the rewritten lock");
    assert_eq!(entry.proof, None);
    assert_ne!(Some(entry.goal), committed.get(OPEN).map(|e| e.goal), "the goal was not regenerated");

    // No release was produced, and the release did not rewrite the script.
    assert!(!pkg.join("target/release").exists());
    assert!(!pkg.join("target/releases").read_dir().map(|mut x| x.next().is_some()).unwrap_or(false));
    assert_eq!(read(&pkg.join("proofs/codec/decode.proof")), read(&package().join("proofs/codec/decode.proof")));
}
