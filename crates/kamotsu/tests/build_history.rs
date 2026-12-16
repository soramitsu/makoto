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
        let result = invoke(&root, &store, &["build", "--release", "--unreviewed"]);
        assert_eq!(result.code, 0, "{}", result.summary());
    };
    build();
    let cold = why(&root, &store, "replay");
    // The two examples share a statement. Count replay per obligation and
    // search or eviction per distinct key, including within a cold build.
    let searches = cold["native_proof_work"]["searches"].as_u64().unwrap();
    let goals = cold["native_proof_work"]["replays"].as_u64().unwrap();
    assert_eq!((searches, goals), (4, 5));
    assert_eq!(cold["native_proof_work"]["hits"], 1);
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
        searches
    );
    assert_eq!(lost["native_proof_work"]["searches"], searches);
    assert_eq!(lost["native_proof_work"]["replays"], goals);

    fs::write(&source, "this line cannot compile\n").unwrap();
    assert_eq!(invoke(&root, &store, &["build", "--release", "--unreviewed"]).code, 1);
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

/// The permission bits of every entry of the generation `target/release` selects.
fn generation_modes(root: &Path) -> (String, std::collections::BTreeMap<String, u32>) {
    use std::os::unix::fs::PermissionsExt;
    let generation = fs::canonicalize(root.join("target/release")).unwrap();
    let mut modes = std::collections::BTreeMap::new();
    let mut pending = vec![generation.clone()];
    while let Some(path) = pending.pop() {
        let meta = fs::symlink_metadata(&path).unwrap();
        if meta.is_dir() {
            pending.extend(fs::read_dir(&path).unwrap().map(|entry| entry.unwrap().path()));
        }
        let relative = path.strip_prefix(&generation).unwrap().to_str().unwrap().to_owned();
        modes.insert(relative, meta.permissions().mode() & 0o7777);
    }
    (generation.file_name().unwrap().to_str().unwrap().to_owned(), modes)
}

#[test]
fn a_release_generation_has_the_same_modes_under_every_umask() {
    let tmp = Dir::new("release-umask");
    let store = tmp.path().join("cache");
    let mut published = Vec::new();
    for umask in ["022", "077", "027"] {
        let root = tmp.path().join(umask).join("word");
        fs::create_dir_all(root.join("src")).unwrap();
        fs::write(root.join("Kamotsu.toml"), "[package]\nname = \"word\"\nversion = \"0.1.0\"\nedition = \"2027\"\n[toolchain]\nmakoto = \"0.1.0\"\nproof_profile = \"makoto-linear/2\"\n[library]\nmodules = [\"word\"]\n").unwrap();
        fs::write(root.join("src/word.mkt"), "pub fn value() -> u8 { 12 }\n").unwrap();
        fs::write(root.join("src/word.spec.mkt"), "pub fn value() -> u8 ensures result == 12;\nexample value() == 12;\nexample value() != 11;\n").unwrap();
        // The shell sets the mask of the process that stages and publishes the release.
        let run = std::process::Command::new("/bin/sh")
            .arg("-c")
            .arg(format!("umask {umask} && exec \"$0\" \"$@\""))
            .arg(env!("CARGO_BIN_EXE_kamotsu"))
            .args(["--message-format", "json", "--package"])
            .arg(&root)
            .args(["build", "--release", "--unreviewed"])
            .current_dir(&root)
            .env("ELAN_HOME", root.join("absent-lean"))
            .env("KAMOTSU_EVIDENCE_CACHE", &store)
            .env("KAMOTSU_JOBS", "3")
            .output()
            .unwrap();
        assert!(run.status.success(), "umask {umask}: {}", String::from_utf8_lossy(&run.stdout));
        // The mask did reach the process: what it writes outside a generation follows it.
        use std::os::unix::fs::PermissionsExt;
        let lock = fs::metadata(root.join("Kamotsu.lock")).unwrap().permissions().mode() & 0o777;
        assert_eq!(lock, 0o666 & !u32::from_str_radix(umask, 8).unwrap(), "umask {umask}");
        published.push(generation_modes(&root));
    }
    let (name, modes) = &published[0];
    assert!(modes.len() > 3, "{modes:?}");
    for (path, mode) in modes {
        let directory = path.is_empty() || path.ends_with(".evidence") || modes.keys().any(|other| other.starts_with(&format!("{path}/")));
        assert_eq!(*mode, if directory { 0o755 } else { 0o644 }, "{path}");
    }
    for (other, found) in &published[1..] {
        assert_eq!((other, found), (name, modes));
    }
}
