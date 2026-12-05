//! An independent checkout may skip proof search only after replaying the cached bytes.

mod common;

use common::{copy_package, kamotsu_env, transfer, Dir, Run};
use std::fs;
use std::path::Path;
use std::time::{Duration, SystemTime};

fn expect_work(run: &Run, searches: u64, replays: u64, hits: u64) {
    assert_eq!(run.code, 0, "{}", run.summary());
    let stats = run
        .record("witness-cache")
        .expect("native witness counters");
    assert_eq!(stats["searches"], searches, "{stats}");
    assert_eq!(stats["replays"], replays, "{stats}");
    assert_eq!(stats["cache_hits"], hits, "{stats}");
    assert_eq!(run.record("release").unwrap()["obligations"], 28);
}

/// The qualification below builds a binary release. Without the native tools it must be
/// reported as ignored or as failed, and never as passed.
#[test]
fn the_qualification_never_passes_without_the_native_tools() {
    common::assert_native_qualifications(&["a_second_transfer_checkout_replays_all_28_without_search"]);
}

#[test]
#[ignore = "requires the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn a_second_transfer_checkout_replays_all_28_without_search() {
    common::require_native_tools();
    let temp = Dir::new("shared-transfer");
    let cold = temp.path().join("first");
    let warm = temp.path().join("second");
    for root in [&cold, &warm] {
        fs::create_dir(root).unwrap();
        copy_package(&transfer(), root);
    }
    let warm_source = warm.join("src/main.mkt");
    let timestamp = SystemTime::UNIX_EPOCH + Duration::from_secs(1_500_000_000);
    fs::File::open(&warm_source)
        .unwrap()
        .set_modified(timestamp)
        .unwrap();
    let store = temp.path().join("cache");
    let hidden_lean = temp.path().join("no-lean");
    let invoke = |root: &Path, args: &[&str]| {
        kamotsu_env(
            root,
            args,
            &[
                ("KAMOTSU_EVIDENCE_CACHE", store.to_str().unwrap()),
                ("KAMOTSU_WITNESS_CACHE_BYTES", "268435456"),
                ("ELAN_HOME", hidden_lean.to_str().unwrap()),
            ],
        )
    };
    let release = ["build", "--release", "--native-proofs"];
    expect_work(&invoke(&cold, &release), 28, 28, 0);
    assert!(!warm.join("target").exists());
    expect_work(&invoke(&warm, &release), 0, 28, 28);
    for path in [
        "Kamotsu.lock",
        "target/release/transfer",
        "target/release/transfer.ofuda",
    ] {
        assert_eq!(
            fs::read(cold.join(path)).unwrap(),
            fs::read(warm.join(path)).unwrap(),
            "{path}"
        );
    }
    let verify = [
        "verify",
        "target/release/transfer.ofuda",
        "target/release/transfer",
    ];
    let verified = invoke(&warm, &verify);
    assert_eq!(verified.code, 0, "{}", verified.summary());
    assert!(verified.record("witness-cache").is_none());

    // A bad candidate incurs one more replay and a fresh search for just that goal.
    let keys = store.join("witnesses/v1");
    let candidate = fs::read_dir(keys)
        .unwrap()
        .filter_map(|entry| entry.ok().map(|e| e.path().join("evidence")))
        .find(|path| path.is_file())
        .expect("populated cache");
    fs::write(&candidate, b"invalid witness").unwrap();
    let repaired = invoke(&warm, &["build", "--release", "--locked"]);
    expect_work(&repaired, 1, 29, 27);
    assert_eq!(repaired.record("witness-cache").unwrap()["rejected"], 1);

    // A verifier uses exactly the supplied bundle even when a good cached copy exists.
    let object = fs::read_dir(warm.join("target/release/transfer.evidence"))
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .path();
    fs::write(object, b"corrupt bundled witness").unwrap();
    let refused = invoke(&warm, &verify);
    assert_eq!(refused.code, 1, "{}", refused.summary());
    assert!(refused.record("witness-cache").is_none());
}
