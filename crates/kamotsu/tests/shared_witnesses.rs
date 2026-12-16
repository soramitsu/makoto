//! An independent checkout may skip proof search only after replaying the cached bytes.

mod common;

use common::{copy_package, kamotsu_env, transfer, Dir, Run};
use std::fs;
use std::path::Path;
use std::time::{Duration, SystemTime};

#[test]
fn edits_reuse_only_current_statements_with_their_reachable_definitions() {
    let tmp = Dir::new("witness-declarations");
    let root = tmp.path().join("word");
    let cache = tmp.path().join("cache");
    fs::create_dir_all(root.join("src")).unwrap();
    fs::write(
        root.join("Kamotsu.toml"),
        r#"[package]
name = "word"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.1.0"
[library]
modules = ["word"]
"#,
    )
    .unwrap();
    let write = |body: &str, name: &str| {
        fs::write(
            root.join("src/word.mkt"),
            format!("pub fn value() -> u8 {{ 12 }}\npub fn {name}() -> u8 {{ 9 }}\n"),
        )
        .unwrap();
        fs::write(
            root.join("src/word.spec.mkt"),
            format!(
                "spec fn offset(n: int) -> int {{ {body} }}\n\
             spec fn mark(n: int) -> int {{ offset(n) }}\n\
             pub fn value() -> u8 ensures result == mark(10);\n\
             pub fn {name}() -> u8 ensures result == 9;\n\
             example value() == 12;\nexample value() != 11;\n\
             example {name}() == 9;\nexample {name}() != 8;\n"
            ),
        )
        .unwrap();
    };
    let invoke = |args: &[&str]| {
        kamotsu_env(
            &root,
            args,
            &[
                ("KAMOTSU_EVIDENCE_CACHE", cache.to_str().unwrap()),
                ("KAMOTSU_WITNESS_CACHE_BYTES", "268435456"),
            ],
        )
    };
    let release = ["build", "--release", "--unreviewed", "--native-proofs"];
    let prove = |searches: u64| {
        let run = invoke(&release);
        assert_eq!(run.code, 0, "{}", run.summary());
        let stats = run.record("witness-cache").unwrap();
        assert_eq!(stats["searches"], searches, "{stats}");
        assert_eq!(stats["cache_hits"], 10 - searches, "{stats}");
        assert_eq!(stats["replays"], 10, "{stats}");
    };
    write("n + 2", "other");
    prove(8); // Two pairs of identical statements within one cold build.
    write("n + 1 + 1", "other");
    prove(2); // Only the two distinct statements reaching offset via mark.
    write("n + 1 + 1", "renamed");
    prove(0); // The obligation IDs and base have changed.
    let verify = invoke(&[
        "verify",
        "--unreviewed",
        "target/release/word.ofuda",
        "target/release/word",
    ]);
    assert_eq!(verify.code, 0, "{}", verify.summary());
    assert!(verify.record("witness-cache").is_none());
    let certificate = root.join("target/release/word.ofuda");
    let rebound = fs::read(&certificate).unwrap();
    fs::remove_dir_all(&cache).unwrap();
    fs::remove_dir_all(root.join("target")).unwrap();
    prove(8);
    assert_eq!(fs::read(&certificate).unwrap(), rebound);
    write("n + 1 + 2", "renamed");
    let false_claim = invoke(&release);
    assert_eq!(false_claim.code, 1, "{}", false_claim.summary());
    assert!(
        false_claim.summary().contains("K0201"),
        "{}",
        false_claim.summary()
    );
}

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
    let release = ["build", "--release", "--unreviewed", "--native-proofs"];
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
        "verify", "--unreviewed",
        "target/release/transfer.ofuda",
        "target/release/transfer",
    ];
    let verified = invoke(&warm, &verify);
    assert_eq!(verified.code, 0, "{}", verified.summary());
    assert!(verified.record("witness-cache").is_none());

    // A bad candidate incurs one more replay and a fresh search for just that goal.
    let keys = store.join("witnesses/v2");
    let candidate = fs::read_dir(keys)
        .unwrap()
        .filter_map(|entry| entry.ok().map(|e| e.path().join("evidence")))
        .find(|path| path.is_file())
        .expect("populated cache");
    fs::write(&candidate, b"invalid witness").unwrap();
    let repaired = invoke(&warm, &["build", "--release", "--unreviewed", "--locked"]);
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
