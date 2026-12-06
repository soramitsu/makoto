//! Committed proof scripts through `kamotsu prove` (appendix A2 §7, ch. 04 §5): a script
//! is used instead of the portfolio and recorded in the lock by its digest; a stale script is
//! retried against the regenerated goal and its header rewritten when accepted; a script that
//! needs a native-evaluation decision procedure is refused by the producer and its obligation
//! stays open.

mod common;

use common::*;

/// The test runs committed scripts in the Lean producer: it is reported as ignored or as
/// failed on a host without Lean, and never as passed.
#[test]
fn the_qualification_never_passes_without_lean() {
    assert_lean_qualifications(&["scripts_stale_scripts_and_a_native_decision_procedure"]);
}

#[test]
#[ignore = "requires the pinned Lean 4.30.0; run with `-- --ignored`"]
fn scripts_stale_scripts_and_a_native_decision_procedure() {
    require_lean();
    let d = Dir::new("scripts");
    let pkg = d.path();
    copy_package(&transfer(), pkg);
    let loaded = kamotsu::load(pkg).unwrap();
    let g = kamotsu::prove::generate(&loaded).unwrap();
    let digest_of = |id: &str| g.bundle.goal(id).unwrap().digest;
    let (stale_id, native_id) = ("bank::transfer#s3.overflow.1", "bank::@example1#d.example.1");
    let wrong = makoto_base::digest(makoto_base::DigestKind::Goal, b"an older goal");
    std::fs::create_dir_all(pkg.join("proofs/bank")).unwrap();
    let script_file = pkg.join("proofs/bank/transfer.proof");
    std::fs::write(&script_file, format!("-- written for an earlier version of the goal\n\n-- @goal {stale_id} {wrong}\nukehi_auto\n")).unwrap();
    std::fs::write(pkg.join("proofs/bank/@example1.proof"), format!("-- @goal {native_id} {}\nnative_decide\n", digest_of(native_id))).unwrap();

    let r = kamotsu(pkg, &["prove"]);
    assert_eq!(r.code, 1, "{}", r.summary());
    // The stale script was reported, retried and accepted; its header now records the
    // regenerated goal digest.
    assert!(r.messages.iter().any(|m| m["code"] == "K0204" && m["message"].as_str().unwrap_or("").contains(stale_id)), "{}", r.summary());
    let text = std::fs::read_to_string(&script_file).unwrap();
    assert!(text.contains(&format!("-- @goal {stale_id} {}", digest_of(stale_id))), "{text}");
    // The native decision procedure is refused by the producer: only that obligation is open.
    let open = r.messages_of("K0201");
    assert_eq!(open.len(), 1, "{open:?}");
    assert!(open[0].contains(native_id), "{open:?}");
    // The lock records the script by its digest, and no proof for the open obligation.
    let lock = ofuda::Lock::parse(&std::fs::read_to_string(pkg.join("Kamotsu.lock")).unwrap(), makoto_base::FileId(0)).unwrap();
    let entry = lock.get(stale_id).unwrap();
    assert_eq!(entry.proof, Some(ofuda::ProofRef::Script(ukehi::script_digest("ukehi_auto"))));
    assert_eq!(lock.get(native_id).unwrap().proof, None);
    assert!(matches!(lock.get("main::main#s8.overflow.1").unwrap().proof, Some(ofuda::ProofRef::Portfolio(_))));

    // An orphan entry (an id that is not an obligation of its item) is an error.
    std::fs::write(pkg.join("proofs/bank/@example1.proof"), format!("-- @goal bank::@example1#d.example.9 {}\nukehi_auto\n", digest_of(native_id))).unwrap();
    let r = kamotsu(pkg, &["prove"]);
    assert_eq!(r.code, 1);
    assert!(r.has_error("U0104"), "{}", r.summary());
}
