//! Exercise the recorded reasons through actual builds and the public command line.
mod common;

use common::{kamotsu_env, Dir};
use makoto_base::{digest, DigestKind};
use serde_json::Value;
use std::fs;
use std::path::Path;

fn invoke(root: &Path, store: &Path, args: &[&str]) -> common::Run {
    let absent = root.join("absent-lean");
    kamotsu_env(
        root,
        args,
        &[
            ("ELAN_HOME", absent.to_str().unwrap()),
            ("KAMOTSU_EVIDENCE_CACHE", store.to_str().unwrap()),
        ],
    )
}

fn why(root: &Path, store: &Path, step: &str) -> Value {
    let result = invoke(root, store, &["why", "--rebuild", step]);
    assert_eq!(result.code, 0, "{}", result.summary());
    result.record("rebuild").unwrap().clone()
}

#[test]
fn rebuild_uses_recorded_bytes_and_distinguishes_cache_loss_from_replay() {
    let tmp = Dir::new("rebuild-history");
    let root = tmp.path().join("word");
    let store = tmp.path().join("cache");
    fs::create_dir_all(root.join("src")).unwrap();
    fs::write(root.join("Kamotsu.toml"), "[package]\nname = \"word\"\nversion = \"0.1.0\"\nedition = \"2027\"\n[toolchain]\nmakoto = \"0.1.0\"\nproof_profile = \"makoto-linear/2\"\n[library]\nmodules = [\"word\"]\n").unwrap();
    let source = root.join("src/word.mkt");
    let initial = "pub fn value() -> u8 { 12 }\n";
    fs::write(&source, initial).unwrap();
    fs::write(root.join("src/word.spec.mkt"), "pub fn value() -> u8 ensures result == 12;\nexample value() == 12;\nexample value() != 11;\n").unwrap();
    assert_eq!(
        invoke(&root, &store, &["why", "--rebuild", "replay"]).code,
        1
    );
    assert_eq!(
        invoke(&root, &store, &["why", "--rebuild", "mystery"]).code,
        2
    );
    assert!(!root.join("target").exists());

    let build = || {
        let result = invoke(&root, &store, &["build", "--release"]);
        assert_eq!(result.code, 0, "{}", result.summary());
    };
    build();
    let cold = why(&root, &store, "replay");
    let goals = cold["native_proof_work"]["searches"].as_u64().unwrap();
    assert!(goals > 0);
    assert_eq!(cold["required_replay"], true);
    let old_time = source.metadata().unwrap().modified().unwrap();
    let handle = fs::File::options().write(true).open(&source).unwrap();
    handle
        .set_modified(old_time + std::time::Duration::from_secs(60))
        .unwrap();
    build();
    let warm = why(&root, &store, "replay");
    assert_eq!(warm["changes"], serde_json::json!([]));
    assert_eq!(warm["native_proof_work"]["hits"], goals);
    assert_eq!(warm["native_proof_work"]["searches"], 0);
    assert_eq!(warm["native_proof_work"]["replays"], goals);
    assert_eq!(warm["required_replay"], true);
    assert_eq!(why(&root, &store, "search")["step_status"], "skipped");

    // Content changes with the old mtime must be explained. Querying history before
    // another build still explains the completed warm release.
    let original_mtime = source.metadata().unwrap().modified().unwrap();
    let edited = format!("{initial}\n");
    fs::write(&source, &edited).unwrap();
    handle.set_modified(original_mtime).unwrap();
    assert_eq!(
        why(&root, &store, "check")["changes"],
        serde_json::json!([])
    );
    build();
    let changed = why(&root, &store, "replay");
    let change = changed["changes"]
        .as_array()
        .unwrap()
        .iter()
        .find(|x| x["input"] == "src/word.mkt")
        .unwrap();
    assert_eq!(
        change["old"],
        digest(DigestKind::Source, initial.as_bytes()).to_string()
    );
    assert_eq!(
        change["new"],
        digest(DigestKind::Source, edited.as_bytes()).to_string()
    );
    assert_eq!(change["first_affected_step"], "check");
    assert_eq!(changed["first_affected_step"], "check");

    fs::remove_dir_all(&store).unwrap();
    build();
    let lost = why(&root, &store, "search");
    assert_eq!(lost["changes"], serde_json::json!([]));
    assert_eq!(
        lost["native_proof_work"]["evicted"]
            .as_array()
            .unwrap()
            .len() as u64,
        goals
    );
    assert_eq!(lost["native_proof_work"]["searches"], goals);

    fs::write(&source, "this line cannot compile\n").unwrap();
    assert_eq!(invoke(&root, &store, &["build", "--release"]).code, 1);
    let failed = why(&root, &store, "check");
    assert_eq!(failed["exit_code"], 1);
    assert_eq!(failed["step_status"], "failed");
    assert!(failed["changes"]
        .as_array()
        .unwrap()
        .iter()
        .any(|c| c["input"] == "src/word.mkt"));
    let unreached = why(&root, &store, "replay");
    assert_eq!(unreached["step_status"], "not-run");
    assert_eq!(unreached["required_replay"], false);
    fs::write(&source, edited).unwrap();
    build();
    assert_eq!(
        why(&root, &store, "check")["changes"],
        serde_json::json!([])
    );
}
