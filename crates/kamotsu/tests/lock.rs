//! What `kamotsu prove` and `build --release` record in `Kamotsu.lock`
//! (`kotowari/05-toolchain.md` §4) and how they exit:
//!
//! * `prove --item` with no lock on disk writes the complete lock (every obligation; the ones
//!   not attempted recorded as not yet proved), never a lock that lists only that item;
//! * a producer stopped by the host watchdog is *inconclusive* (ch. 04 §1.2, §7): reported as
//!   such, never recorded in the lock as a failed proof, and — when it is the only reason —
//!   `prove` and a refused release exit with status 3 (infrastructure or inconclusive).
//!
//! The watchdog is shortened through Saniwa's test-only hook `SANIWA_TEST_WATCHDOG_MS`.
//! The tests that run the Lean producer need the pinned Lean: they are ignored by default and
//! fail when they are asked to run without it (`-- --include-ignored` runs everything).

mod common;

use common::*;
use serde_json::Value;
use std::path::{Path, PathBuf};

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/soundness").join(name)
}

fn package(name: &str) -> Dir {
    let d = Dir::new(name);
    copy_package(&fixture(name), d.path());
    d
}

fn lock(pkg: &Path) -> ofuda::Lock {
    ofuda::Lock::parse(&std::fs::read_to_string(pkg.join("Kamotsu.lock")).expect("a lock"), makoto_base::FileId(0)).expect("a canonical lock")
}

/// `(id, proof)` of every lock entry, in lock order.
fn entries(l: &ofuda::Lock) -> Vec<(String, Option<String>)> {
    l.entries().iter().map(|e| (e.id.as_str().to_string(), e.proof.as_ref().map(ToString::to_string))).collect()
}

/// The ids and goal digests of the package's obligations, from the pipeline library.
fn goals(pkg: &Path) -> Vec<(String, makoto_base::Digest)> {
    let p = kamotsu::load(pkg).unwrap_or_else(|e| panic!("load: {:?}", e.diagnostics.iter().map(|x| &x.message).collect::<Vec<_>>()));
    let g = kamotsu::prove::generate(&p).unwrap_or_else(|d| panic!("generate: {:?}", d.iter().map(|x| &x.message).collect::<Vec<_>>()));
    g.bundle.goal_names.iter().map(|x| (x.id.clone(), x.digest)).collect()
}

fn records<'a>(r: &'a Run, kind: &str) -> Vec<&'a Value> {
    r.messages.iter().filter(|m| m["kind"] == kind).collect()
}

const PORTFOLIO: &str = "portfolio/ukehi_auto/1";

/// The tests that run the Lean producer are reported as ignored or as failed on a host
/// without Lean, and never as passed.
#[test]
fn lean_qualifications_never_pass_without_lean() {
    assert_lean_qualifications(&[
        "ordinary_compilation_reports_only_the_remaining_inconclusive_goal",
        "a_producer_stopped_by_the_watchdog_is_inconclusive_and_not_recorded_as_a_failure",
        "an_inconclusive_obligation_next_to_a_failed_one_is_a_refusal",
    ]);
}

#[test]
fn prove_item_without_a_lock_writes_the_complete_lock() {
    // Two items: `main::use_lie` (its `unreachable` is provable from `lie`'s summary) and
    // `main::lie` (its `ensures false` stays open).
    let d = package("lie_justifies_unreachable");
    let pkg = d.path();
    assert!(!pkg.join("Kamotsu.lock").exists());
    let ids: Vec<String> = goals(pkg).into_iter().map(|(i, _)| i).collect();
    assert_eq!(ids, ["main::lie#s0.postcondition.1", "main::use_lie#s1.unreachable.1"]);

    let r = kamotsu(pkg, &["prove", "--item", "main::use_lie"]);
    assert_eq!(r.code, 0, "{}", r.summary());
    let obligations = records(&r, "obligation");
    assert_eq!(obligations.len(), 1, "only the item is attempted and reported: {}", r.summary());
    assert_eq!(obligations[0]["id"], "main::use_lie#s1.unreachable.1");
    assert!(
        records(&r, "status").iter().any(|m| m["message"].as_str().unwrap_or("").starts_with("there was no Kamotsu.lock: wrote the complete lock")),
        "the command says what it wrote: {}",
        r.summary()
    );
    // The complete lock: every obligation, the one not attempted recorded as not yet proved —
    // what a full `prove` that proved only this item would write.
    let l = lock(pkg);
    assert_eq!(
        entries(&l),
        vec![("main::lie#s0.postcondition.1".to_string(), None), ("main::use_lie#s1.unreachable.1".to_string(), Some("portfolio/linear-elimination/3".into()))]
    );
    for (id, goal) in goals(pkg) {
        assert_eq!(l.get(&id).unwrap().goal, goal, "{id}");
    }

    // With the lock on disk, `--item` rewrites only that item's entries.
    let r = kamotsu(pkg, &["prove", "--item", "main::lie"]);
    assert_eq!(r.code, 1, "`lie`'s postcondition is false: {}", r.summary());
    assert_eq!(entries(&lock(pkg)), entries(&l));
}

/// A proof script that loops forever.
const LOOP_FOREVER: &str = "run_tac do\n  while true do\n    pure ()\n";
const SHORT_WATCHDOG: (&str, &str) = ("SANIWA_TEST_WATCHDOG_MS", "15000");

fn write_script(pkg: &Path, item: &str, id: &str, goal: &makoto_base::Digest, script: &str) {
    let dir = pkg.join("proofs/main");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join(format!("{item}.proof")), format!("-- @goal {id} {goal}\n{script}")).unwrap();
}

#[test]
#[ignore = "requires the pinned Lean 4.30.0; run with `-- --ignored`"]
fn ordinary_compilation_reports_only_the_remaining_inconclusive_goal() {
    require_lean();
    let d = package("join_excludes_returning_arm");
    let pkg = d.path();
    std::fs::write(pkg.join("src/main.mkt"),
        "fn finished() { assert true; }\nfn waiting() { assert true; }\nfn main() {}\n").unwrap();

    // Warm the first proof and restrict this package to the Lean kernel. Its
    // success must still be replayed when a different producer times out.
    let initial = kamotsu(pkg, &["prove", "--lean-proofs"]);
    assert_eq!(initial.code, 0, "{}", initial.summary());
    let kernel = lock(pkg).toolchain.kernel.build;
    std::fs::write(pkg.join("Kotowari.toml"), format!("[policy]\nkernels = [\"{kernel}\"]\n")).unwrap();
    let (id, goal) = goals(pkg).into_iter().find(|(id, _)| id.starts_with("main::waiting#")).unwrap();
    write_script(pkg, "waiting", &id, &goal, LOOP_FOREVER);

    let checked = kamotsu_env(pkg, &["check"], &[SHORT_WATCHDOG]);
    assert_eq!(checked.code, 3, "{}", checked.summary());
    let open = checked.messages_of("K0201");
    assert_eq!(open.len(), 1, "{}", checked.summary());
    assert!(open[0].contains(&id) && open[0].contains("[W0012]"), "{open:?}");
    assert!(checked.has_error("K0208"));
}

#[test]
#[ignore = "requires the pinned Lean 4.30.0; run with `-- --ignored`"]
fn a_producer_stopped_by_the_watchdog_is_inconclusive_and_not_recorded_as_a_failure() {
    require_lean();
    // One obligation, proved by the portfolio.
    let d = package("join_excludes_returning_arm");
    let pkg = d.path();
    let r = kamotsu(pkg, &["prove", "--lean-proofs"]);
    assert_eq!(r.code, 0, "{}", r.summary());
    let before = std::fs::read(pkg.join("Kamotsu.lock")).unwrap();
    let (id, goal) = goals(pkg).remove(0);
    assert_eq!(entries(&lock(pkg)), vec![(id.clone(), Some(PORTFOLIO.to_string()))]);

    // A committed script for it that never finishes: the watchdog stops the producer.
    write_script(pkg, "early", &id, &goal, LOOP_FOREVER);
    let r = kamotsu_env(pkg, &["prove"], &[SHORT_WATCHDOG, ("KAMOTSU_EVIDENCE_CACHE", "off")]);
    assert_eq!(r.code, 3, "inconclusive is the only reason: exit status 3\n{}", r.summary());
    let rec = records(&r, "obligation");
    assert_eq!(rec.len(), 1, "{}", r.summary());
    assert_eq!((&rec[0]["id"], &rec[0]["status"], &rec[0]["reason"]), (&Value::from(id.as_str()), &Value::from("open"), &Value::from("inconclusive")), "{}", r.summary());
    let open = r.messages_of("K0201");
    assert_eq!(open.len(), 1, "{}", r.summary());
    assert!(open[0].contains("reason: inconclusive") && open[0].contains("[W0012]") && open[0].contains("host watchdog"), "{open:?}");
    assert!(!r.messages.iter().any(|m| m["kind"] == "status" && m["message"].as_str().unwrap_or("").contains("no_evidence")), "{}", r.summary());
    // Not recorded as a failed proof: the lock is exactly as before.
    assert_eq!(std::fs::read(pkg.join("Kamotsu.lock")).unwrap(), before, "an inconclusive attempt changed the lock");

    // The release is refused, for that reason only: exit status 3, nothing published, and
    // the lock it rewrites still records the earlier proof.
    let r = kamotsu_env(pkg, &["build", "--release", "--unreviewed"], &[SHORT_WATCHDOG, ("KAMOTSU_EVIDENCE_CACHE", "off")]);
    assert_eq!(r.code, 3, "{}", r.summary());
    assert!(r.has_error("K0301"), "{}", r.summary());
    assert!(r.messages_of("K0301").iter().any(|m| m.contains("inconclusive")), "{}", r.summary());
    assert!(!pkg.join("target/release").exists(), "a refused release must publish nothing");
    assert_eq!(std::fs::read(pkg.join("Kamotsu.lock")).unwrap(), before);
}

#[test]
#[ignore = "requires the pinned Lean 4.30.0; run with `-- --ignored`"]
fn an_inconclusive_obligation_next_to_a_failed_one_is_a_refusal() {
    require_lean();
    // `main::lie#s0.postcondition.1` is false (no evidence); `main::use_lie`'s obligation gets
    // a script that never finishes (inconclusive). Something was decided: exit status 1.
    // The watchdog keeps its full 120 s here: a shortened one would also apply to the
    // portfolio's (failing) attempt at `lie`, which must end as `no_evidence` on its own.
    let d = package("lie_justifies_unreachable");
    let pkg = d.path();
    let (id, goal) = goals(pkg).remove(1);
    assert_eq!(id, "main::use_lie#s1.unreachable.1");
    write_script(pkg, "use_lie", &id, &goal, LOOP_FOREVER);
    let r = kamotsu_env(pkg, &["prove", "--lean-proofs"], &[("KAMOTSU_EVIDENCE_CACHE", "off")]);
    assert_eq!(r.code, 1, "{}", r.summary());
    let reasons: Vec<(String, String)> = records(&r, "obligation").iter().map(|m| (m["id"].as_str().unwrap_or("").to_string(), m["reason"].as_str().unwrap_or("").to_string())).collect();
    assert_eq!(
        reasons,
        vec![("main::lie#s0.postcondition.1".to_string(), "no_evidence".to_string()), (id.clone(), "inconclusive".to_string())],
        "{}",
        r.summary()
    );
    // No lock existed: both are recorded as not yet proved.
    assert_eq!(entries(&lock(pkg)), vec![("main::lie#s0.postcondition.1".to_string(), None), (id, None)]);
}
