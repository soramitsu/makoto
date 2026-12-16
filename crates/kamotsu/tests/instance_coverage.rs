//! The per-template coverage report counts each concrete Core function once.
mod common;

use common::{kamotsu_without_lean, Dir};
use std::fs;

#[test]
fn coverage_counts_specializations_and_warns_only_above_32() {
    let tmp = Dir::new("generic-coverage");
    let root = tmp.path();
    fs::create_dir(root.join("src")).unwrap();
    fs::write(
        root.join("Kamotsu.toml"),
        "[package]\nname='instances'\nversion='0.1.0'\nedition='2027'\n[toolchain]\nmakoto='0.2.0'\n",
    )
    .unwrap();
    for n in [32, 33] {
        let mut source = String::from(
            "fn size<const N: usize>() -> usize ensures result == N { N }\n\
             fn empty<T>() {}\n\
             fn main() { empty::<u8>(); empty::<u8>(); empty::<Option<u8>>();\n",
        );
        for i in 0..n {
            source.push_str(&format!("let x{i} = size::<{i}>();\n"));
        }
        source.push_str("let duplicate = size::<0>(); }\n");
        fs::write(root.join("src/main.mkt"), source).unwrap();
        let run = kamotsu_without_lean(root, &["proof-coverage", "--report", "report.json"]);
        assert_eq!(run.code, 0, "{}", run.summary());
        let report = run.record("proof-coverage").unwrap();
        let file: serde_json::Value =
            serde_json::from_slice(&fs::read(root.join("report.json")).unwrap()).unwrap();
        let groups = report["generic_items"].as_array().unwrap();
        assert_eq!(report["generic_items"], file["generic_items"]);
        assert_eq!(groups.len(), 2);
        assert_eq!(groups[0]["item"], "main::empty");
        assert_eq!(groups[0]["instance_count"], 2);
        assert_eq!(groups[0]["searches"], 0);
        assert_eq!(groups[1]["item"], "main::size");
        assert_eq!(groups[1]["instance_count"], n);
        assert_eq!(groups[1]["searches"], n);
        assert_eq!(groups[1]["replays"], n);
        assert_eq!(groups[1]["replayed"], n);
        assert_eq!(groups[1]["open"], 0);
        assert!(groups[1]["elapsed_us"].is_u64());
        let warnings: Vec<_> = run
            .messages
            .iter()
            .filter(|m| m["code"] == "W0921")
            .collect();
        assert_eq!(warnings.len(), usize::from(n > 32));
        if let Some(w) = warnings.first() {
            assert_eq!(w["severity"], "warning");
            assert!(w["message"].as_str().unwrap().contains("main::size"));
        }
        assert!(!root.join("Kamotsu.lock").exists());
    }

    // A failed search need not have produced any bytes to replay.
    fs::write(
        root.join("src/main.mkt"),
        "fn status<const N: usize>() { assert N > 0; }\n\
         fn main() { status::<0>(); status::<1>(); }\n",
    )
    .unwrap();
    let run = kamotsu_without_lean(root, &["proof-coverage"]);
    assert_eq!(run.code, 0, "{}", run.summary());
    let report = run.record("proof-coverage").unwrap();
    let status = &report["generic_items"][0];
    assert_eq!(status["item"], "main::status");
    assert_eq!(status["searches"], 2);
    assert_eq!(status["replays"], 1);
    assert_eq!(status["replayed"], 1);
    assert_eq!(status["open"], 1);
    assert_eq!(report["open"], 1);
}

#[test]
fn coverage_lists_generic_proof_steps_and_model_definitions() {
    let tmp = Dir::new("generic-proof-coverage");
    let root = tmp.path();
    fs::create_dir(root.join("src")).unwrap();
    fs::write(
        root.join("Kamotsu.toml"),
        "[package]\nname='instances'\nversion='0.1.0'\nedition='2027'\n[toolchain]\nmakoto='0.2.0'\n",
    ).unwrap();
    fs::write(
        root.join("src/main.mkt"),
        "spec fn model<T>(x: T) -> T { x }\n\
         lemma identity<T>(x: T) ensures model(x) == x {}\n\
         fn main() { proof { identity(4u8); identity(5u8); identity(3u64); } }\n",
    )
    .unwrap();
    let run = kamotsu_without_lean(root, &["proof-coverage"]);
    assert_eq!(run.code, 0, "{}", run.summary());
    let report = run.record("proof-coverage").unwrap();
    let groups = report["generic_items"].as_array().unwrap();
    assert_eq!(groups.len(), 2);
    assert_eq!(groups[0]["item"], "main::identity");
    assert_eq!(groups[1]["item"], "main::model");
    for group in groups {
        assert_eq!(group["instance_count"], 2);
        let name = group["item"].as_str().unwrap();
        let goals = report["obligations"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|o| o["id"].as_str().unwrap().starts_with(&format!("{name}<")))
            .count();
        assert_eq!(group["searches"], goals);
    }
}
