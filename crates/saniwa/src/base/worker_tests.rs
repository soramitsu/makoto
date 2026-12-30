//! Exercise Rust orchestration and file lifetimes with two local protocol fixtures.
//! The workers copy input bytes and return fixed messages. They cannot check Lean
//! proofs. The separate live tests exercise actual elaboration and kernel replay.
use super::*;
use crate::{check, check_many, produce_many, Evidence};
use std::os::unix::fs::symlink;

const IDS: [&str; 2] = ["main::test#s1.assert.1", "main::test#s2.assert.1"];

fn worker(path: &Path, body: &str) {
    fs::write(path.with_extension("body"), body).unwrap();
}

fn fixture(root: &Path) -> Toolchain {
    let tc = Toolchain::protocol_fixture(root);
    // A child spawned by a parallel test can briefly inherit a writer until
    // exec. On Linux that can make executing a freshly written script fail
    // with ETXTBSY. Only the shell's input changes between protocol cases.
    let launcher = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/worker.sh");
    for path in [tc.frontend(), tc.replay()] {
        symlink(&launcher, path).unwrap();
    }
    worker(
        tc.frontend(),
        r#"test -s "$5"
        printf '%s' "$4" > "$6"
        printf 'sidecar' > "$6.private""#,
    );
    worker(
        tc.replay(),
        r#"test "$1" = audit-base
        test "$5" = 2
        test -s "$6"
        printf '%s\n' '{"verdict":"accepted","axioms":[]}'"#,
    );
    tc
}

fn build_pair(tc: &Toolchain, ids: &[&str], keep: Keep) -> Result<Base, Diagnostic> {
    let defs = format!("{DEFS_HEADER}\nend\nend MakotoPkg\n");
    let text = format!("{GOALS_HEADER}\ndef G1 : Prop :=\n  True\n\ndef G2 : Prop :=\n  False\n\nend MakotoPkg.Goals\n");
    let ids: Vec<_> = ids.iter().map(|s| s.to_string()).collect();
    build(
        tc.clone(),
        &tc.root().join("work"),
        &defs,
        GeneratedGoals {
            text: &text,
            ids: &ids,
        },
        keep,
    )
}

pub(crate) fn export_fixture(root: &Path) -> (Base, [&'static str; 2], Vec<u8>) {
    let base = build_pair(&fixture(root), &IDS, Keep::Nothing).unwrap();
    let bytes = evidence(&base, IDS[0]).encode().unwrap();
    (base, IDS, bytes)
}

fn evidence(base: &Base, id: &str) -> Evidence {
    let mut e = Evidence::decode(include_bytes!("../../tests/wire/true-intro.json")).unwrap();
    e.base = base.digest();
    e.goal.id = id.into();
    e.goal.digest = base.goal_digest(id).unwrap();
    e
}

#[test]
fn admission_and_worker_failures_leave_no_receipt() {
    let tmp = Scratch::new(&std::env::temp_dir()).unwrap();
    let tc = fixture(tmp.path());
    for bad in [&IDS[..1], &[IDS[0], IDS[0]], &[IDS[0], "invalid"]] {
        let d = build_pair(&tc, bad, Keep::Receipt).unwrap_err();
        assert!(d.message.contains("one distinct regenerated obligation"));
    }
    worker(
        tc.replay(),
        r#"echo '{"verdict":"rejected","reason":"wrong declarations"}'"#,
    );
    let rejected = build_pair(&tc, &IDS, Keep::Receipt).unwrap_err();
    assert!(
        rejected.message.contains("wrong declarations"),
        "{rejected:?}"
    );
    worker(tc.frontend(), "echo unexpected");
    let dirty = build_pair(&tc, &IDS, Keep::Receipt).unwrap_err();
    assert!(dirty.message.contains("MakotoPkg.Defs"), "{dirty:?}");
    assert!(!tmp.path().join("receipts").exists());
    assert_eq!(fs::read_dir(tmp.path().join("work")).unwrap().count(), 0);
}

#[test]
fn published_modules_are_independent_and_revocation_is_idempotent() {
    let tmp = Scratch::new(&std::env::temp_dir()).unwrap();
    let tc = fixture(tmp.path());
    let live = build_pair(&tc, &IDS, Keep::Nothing).unwrap();
    assert!(!live.seal().unwrap().exists());
    let base = build_pair(&tc, &IDS, Keep::Cache).unwrap();
    assert_eq!(live.digest(), base.digest());
    assert_eq!(base.goals().len(), 2);
    assert_ne!(base.goal_digest(IDS[0]), base.goal_digest(IDS[1]));
    let receipt = base.seal().unwrap();
    let manifest = fs::read(base.directory().join("base.json")).unwrap();
    assert_eq!(fs::read(&receipt).unwrap(), manifest);
    let cache = tmp.path().join("work").join(format!(
        "audited-{}-{}",
        tc.base_builder_digest().to_hex(),
        base.digest().to_hex()
    ));
    let name = "MakotoPkg/Goals.olean.private";
    fs::write(base.directory().join("base.json"), b"changed").unwrap();
    assert_eq!(fs::read(&receipt).unwrap(), manifest);
    for (bytes, reason) in [(b"short".as_slice(), "size"), (b"changed", "digest")] {
        fs::write(base.directory().join(name), bytes).unwrap();
        assert_eq!(fs::read(cache.join(name)).unwrap(), b"sidecar");
        let err = base.snapshot(&tmp.path().join(reason)).unwrap_err();
        assert!(err.message.contains(reason));
    }
    fs::write(tc.base_lib().join("additional.olean"), b"extra").unwrap();
    let error = live.snapshot(&tmp.path().join("imports")).unwrap_err();
    assert!(error.message.contains("support artifacts changed"));
    assert!(base.revoke().unwrap());
    assert!(!receipt.exists());
    assert!(!base.revoke().unwrap());
}

#[test]
fn incomplete_batch_retries_each_request_and_preserves_its_own_verdict() {
    let tmp = Scratch::new(&std::env::temp_dir()).unwrap();
    let tc = fixture(tmp.path());
    let base = build_pair(&tc, &IDS, Keep::Nothing).unwrap();
    let [a, b] = IDS.map(|id| evidence(&base, id));
    let bytes = [a.encode().unwrap(), b.encode().unwrap()];
    let jobs = [(IDS[0], bytes[0].as_slice()), (IDS[1], bytes[1].as_slice())];
    worker(
        tc.replay(),
        r#"test "$1" = batch
        test -s 0 && test -s 1
        test "$6" = 1 && test "$9" = 2
        echo '{"verdict":"rejected","reason":"first in batch"}'
        echo '{"verdict":"inconclusive","reason":"second in batch"}'"#,
    );
    let grouped = check_many(&base, &jobs);
    assert_eq!(grouped[0].to_json()["reason"], "first in batch");
    assert_eq!(grouped[1].to_json()["reason"], "second in batch");

    worker(
        tc.replay(),
        r#"if [ "$1" = batch ]; then
            echo '{"verdict":"rejected","reason":"partial"}'
            exit 0
        fi
        test -s "$3/MakotoPkg/Goals.olean"
        printf '{"verdict":"rejected","reason":"%s"}\n' "$6""#,
    );
    let retried = check_many(&base, &jobs);
    for (id, verdict) in IDS.iter().zip(retried) {
        assert_eq!(verdict.to_json()["reason"], *id);
    }
    let mixed = check_many(
        &base,
        &[jobs[0], (IDS[1], jobs[0].1), ("missing", jobs[1].1)],
    );
    assert_eq!(mixed[0].to_json()["reason"], IDS[0]);
    assert!(matches!(mixed[1], Verdict::Rejected { .. }));
    assert_ne!(mixed[1].to_json()["reason"], IDS[1]);
    assert_eq!(mixed[2].to_json()["code"], "W0004");
    assert_eq!(check(&base, IDS[0], &a), mixed[0]);
    assert_eq!(check(&base, IDS[1], &a), mixed[1]);
}

#[test]
fn changed_producer_library_stops_grouped_and_individual_production() {
    let tmp = Scratch::new(&std::env::temp_dir()).unwrap();
    let tc = fixture(tmp.path());
    let base = build_pair(&tc, &IDS, Keep::Nothing).unwrap();
    fs::write(tc.proof_lib().join("extra"), b"changed").unwrap();
    let results = produce_many(
        &base,
        &[
            (IDS[0], "ukehi_auto"),
            (IDS[1], "ukehi_auto"),
            (IDS[0], "custom"),
        ],
    );
    assert_eq!(results.len(), 3);
    for result in results {
        let error = result.as_ref().err().unwrap().diagnostic();
        assert_eq!(error.code, "W0003");
        assert!(error.message.contains("proof library artifacts changed"));
    }
}
