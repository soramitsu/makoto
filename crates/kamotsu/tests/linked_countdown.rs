//! A minimal 0.2 analogue of kvstore's undo history. The recursive definition
//! and the caller's assertions must pass independently of one another.
mod common;

use common::{kamotsu_env, release_directory, Dir, Run};
use makoto_base::{digest, to_canonical, Digest, DigestKind};
use serde_json::{json, Value};
use std::{fs, path::Path};

const SPEC: &str = r#"pub struct Node {
    tail: Option<Box<Node>>,
    depth: u64,
} invariant |n| match n.tail {
    Some(r) => r.depth < n.depth,
    None => true,
}

pub spec fn depth_of(u: Option<Box<Node>>) -> int {
    match u {
        Some(n) => n.depth + 1,
        None => 0,
    }
}

pub spec fn replay(m: int, u: Option<Box<Node>>) -> int
    decreases depth_of(u)
{
    match u {
        None => m,
        Some(n) => replay(m, n.tail),
    }
}
"#;

const CHECK: &str = r#"fn check(u: Option<Box<Node>>) {
    match u {
        Some(n) => {
            assert depth_of(n.tail) < depth_of(Some(n));
        }
        None => {
            assert depth_of(None) == 0;
        }
    }
    assert replay(7, None) == 7;
}
"#;

const TERMINATION: &str = "history::replay#d.termination.1";
const STEP: &str = "history::check#s1.assert.1";
const EMPTY: &str = "history::check#s3.assert.1";
const REPLAY: &str = "history::check#s4.assert.1";
const BUILD: &[&str] = &["build", "--release", "--unreviewed", "--native-proofs"];

fn verify(pkg: &Path) -> Run {
    let artifact = release_directory(pkg).join("history");
    let ofuda = artifact.with_extension("ofuda");
    run(pkg, &["verify", "--unreviewed", ofuda.to_str().unwrap(), artifact.to_str().unwrap()])
}

fn package(spec: &str, check: &str) -> Dir {
    let dir = Dir::new("linked-countdown");
    let pkg = dir.path();
    fs::write(
        pkg.join("Kamotsu.toml"),
        r#"[package]
name = "history"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[library]
modules = ["history"]
"#,
    )
    .unwrap();
    fs::create_dir(pkg.join("src")).unwrap();
    if !spec.is_empty() {
        fs::write(pkg.join("src/history.spec.mkt"), spec).unwrap();
    }
    fs::write(pkg.join("src/history.mkt"), check).unwrap();
    dir
}

fn run(pkg: &Path, args: &[&str]) -> Run {
    let missing = pkg.join("absent-tools");
    let path = missing.to_str().unwrap();
    kamotsu_env(
        pkg,
        args,
        &[
            ("PATH", path),
            ("ELAN_HOME", path),
            ("KAMOTSU_EVIDENCE_CACHE", "off"),
            ("KAMOTSU_JOBS", "1"),
        ],
    )
}

#[test]
fn strict_links_release_and_replay_with_the_original_termination_evidence() {
    let dir = release(SPEC, CHECK, 4);
    let pkg = dir.path();
    let receipt = release_directory(pkg).join("history.ofuda");
    let ofuda: Value = serde_json::from_slice(&fs::read(receipt).unwrap()).unwrap();
    for id in [TERMINATION, STEP, EMPTY, REPLAY] {
        assert!(ofuda["obligations"]
            .as_array()
            .unwrap()
            .iter()
            .any(|g| g["id"] == id));
    }
    reject_zero_weights(pkg, TERMINATION, "makoto-linear/4", "thin");
}

fn release(spec: &str, source: &str, count: usize) -> Dir {
    let dir = package(spec, source);
    let pkg = dir.path();
    let build = run(pkg, BUILD);
    assert_eq!(build.code, 0, "{}", build.summary());
    let verify = verify(pkg);
    assert_eq!(verify.code, 0, "{}", verify.summary());
    assert_eq!(verify.record("verify").unwrap()["outcome"], "accepted");

    let snapshot = |root: &Path| {
        let generation = release_directory(root);
        [generation.join("history.ofuda"), generation.join("history"), root.join("Kamotsu.lock")]
            .map(|file| fs::read(file).unwrap())
    };
    let before = snapshot(pkg);
    let ofuda: Value = serde_json::from_slice(&before[0]).unwrap();
    assert_eq!(ofuda["toolchain"]["saniwa_profile"], "makoto-linear/4");
    assert_eq!(ofuda["assumptions"], json!([]));
    let goals = ofuda["obligations"].as_array().unwrap();
    assert_eq!(goals.len(), count);
    for goal in goals {
        assert_eq!(goal["status"], "proved");
        assert_eq!(goal["axioms"], json!([]));
    }
    // Rebuild from just the same sources and the lock, with no previous generation.
    let clean = package(spec, source);
    fs::write(clean.path().join("Kamotsu.lock"), &before[2]).unwrap();
    let locked = run(
        clean.path(),
        &["build", "--release", "--unreviewed", "--locked"],
    );
    assert_eq!(locked.code, 0, "{}", locked.summary());
    assert_eq!(before, snapshot(clean.path()));
    let rebuilt = release_directory(clean.path()).join("history.evidence");
    let bundle = release_directory(pkg).join("history.evidence");
    for goal in goals {
        let key: Digest = goal["evidence"].as_str().unwrap().parse().unwrap();
        assert_eq!(
            fs::read(bundle.join(key.to_hex())).unwrap(),
            fs::read(rebuilt.join(key.to_hex())).unwrap()
        );
    }
    dir
}

fn reject_zero_weights(pkg: &Path, id: &str, profile: &str, translation: &str) {
    let path = release_directory(pkg).join("history.ofuda");
    let receipt = fs::read(&path).unwrap();
    let mut ofuda: Value = serde_json::from_slice(&receipt).unwrap();
    let goal = ofuda["obligations"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|g| g["id"] == id)
        .unwrap();
    let key: Digest = goal["evidence"].as_str().unwrap().parse().unwrap();
    let bundle = path.with_extension("evidence");
    let original = bundle.join(key.to_hex());
    let bytes = fs::read(&original).unwrap();

    // Retain the branch dimensions and recompute both evidence references.
    // Only proof replay can detect that the weights prove no contradiction.
    let mut witness: Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(witness["id"], id);
    assert_eq!(witness["profile"], profile);
    assert_eq!(witness["translation"], translation);
    for branch in witness["weights"].as_array_mut().unwrap() {
        branch.as_array_mut().unwrap().fill(json!(0));
    }
    let forged = to_canonical(&witness).unwrap().into_bytes();
    let changed = digest(DigestKind::Evidence, &forged);
    assert_ne!(changed, key);
    fs::remove_file(&original).unwrap();
    fs::write(bundle.join(changed.to_hex()), forged).unwrap();
    goal["evidence"] = json!(changed.to_string());
    fs::write(&path, to_canonical(&ofuda).unwrap()).unwrap();
    let rejected = verify(pkg);
    assert_eq!(rejected.code, 1, "{}", rejected.summary());
    assert!(
        rejected.messages_of("K0402").iter().any(|m| m.contains(id)),
        "{}",
        rejected.summary()
    );
    fs::remove_file(bundle.join(changed.to_hex())).unwrap();
    fs::write(original, bytes).unwrap();
    fs::write(path, receipt).unwrap();
}

const MAP: &str = include_str!("fixtures/linked_map.mkt");

#[test]
fn linked_map_steps_rebuild_and_replay_each_witness() {
    let dir = release("", MAP, 7);
    for (name, profile) in [
        ("step", "makoto-linear/4-fold-step/1"),
        ("rollback_insert", "makoto-linear/4-map-cancel/1"),
        ("rollback_delete", "makoto-linear/4-map-cancel/1"),
    ] {
        let id = format!("history::{name}#d.lemma.1");
        reject_zero_weights(dir.path(), &id, profile, "direct");
    }
}

const UPDATES: &str = include_str!("fixtures/collection_updates.mkt");

#[test]
fn collection_updates_rebuild_and_reject_rehashed_zero_weights() {
    let dir = release("", UPDATES, 6);
    for name in ["commute", "overwrite", "absent"] {
        let id = format!("history::{name}#d.lemma.1");
        reject_zero_weights(dir.path(), &id, "makoto-linear/4-map-updates/1", "direct");
    }
    reject_zero_weights(
        dir.path(),
        "history::right#d.lemma.1",
        "makoto-linear/4-record-concat/1",
        "contextual",
    );
}

fn reject_lemma(source: &str, name: &str) {
    let dir = package("", source);
    let rejected = run(dir.path(), BUILD);
    assert_eq!(rejected.code, 1, "{}", rejected.summary());
    assert!(rejected.has_error("K0301"), "{}", rejected.summary());
    let open = rejected.messages_of("K0201");
    assert_eq!(open.len(), 1, "{}", rejected.summary());
    assert!(
        open[0].contains(&format!("history::{name}#d.lemma.1")),
        "{}",
        rejected.summary()
    );
    assert!(!dir.path().join("target/release").exists());
}

#[test]
fn collection_updates_require_the_exact_keys_and_index() {
    for (from, to, name) in [
        ("k != q", "k == q", "commute"),
        ("!m.contains_key(k)", "m.contains_key(k)", "absent"),
        ("== ys[j]", "== ys[0]", "right"),
    ] {
        reject_lemma(&UPDATES.replacen(from, to, 1), name);
    }
}

#[test]
fn linked_map_requires_the_actual_key_and_the_absence_premise() {
    for (from, to, name) in [
        ("== fold(apply(m, n.key", "== fold(apply(m, n.other", "step"),
        (
            "None => !m.contains_key(k)",
            "None => true",
            "rollback_insert",
        ),
    ] {
        reject_lemma(&MAP.replacen(from, to, 1), name);
    }
}

#[test]
fn a_non_decreasing_edge_or_measure_stops_definition_admission() {
    for (from, to) in [
        ("replay(m, n.tail)", "replay(m, u)"),
        ("r.depth < n.depth", "r.depth <= n.depth"),
        ("n.depth + 1", "n.depth + 0"),
    ] {
        let dir = package(&SPEC.replace(from, to), CHECK);
        let rejected = run(dir.path(), BUILD);
        assert_eq!(rejected.code, 1, "{to}: {}", rejected.summary());
        assert!(
            rejected
                .messages_of("K0207")
                .iter()
                .any(|m| m.contains("history::replay")),
            "{to}: {}",
            rejected.summary()
        );
        assert!(!dir.path().join("target/release").exists());
    }
}

#[test]
fn admitting_the_countdown_does_not_prove_a_false_step_or_base_case() {
    for (from, to, id) in [
        (" < depth_of", " >= depth_of", STEP),
        ("== 0", "== 1", EMPTY),
        ("== 7", "== 8", REPLAY),
    ] {
        let dir = package(SPEC, &CHECK.replace(from, to));
        let rejected = run(dir.path(), BUILD);
        assert_eq!(rejected.code, 1, "{}", rejected.summary());
        assert!(rejected.has_error("K0301"), "{}", rejected.summary());
        let open = rejected.messages_of("K0201");
        assert_eq!(open.len(), 1, "{}", rejected.summary());
        assert!(open[0].contains(id), "{}", rejected.summary());
        assert!(!dir.path().join("target/release").exists());
    }
}
