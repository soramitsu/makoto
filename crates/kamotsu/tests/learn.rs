//! Exercise the learner as an untrusted source producer, then use the ordinary
//! checker and interpreter on the published library without its fit report.

mod common;
#[path = "learn/semantic_state.rs"]
mod semantic_state;

use common::{copy_package, edit, kamotsu_without_lean as kamotsu, repo, Dir, Run};
use serde_json::Value;
use std::fs;
use std::path::{Path, PathBuf};

fn learn(pkg: &Path, args: &[&str], out: &Path) -> Run {
    let mut command = vec!["learn"];
    command.extend_from_slice(args);
    command.extend(["--out", out.to_str().unwrap()]);
    kamotsu(pkg, &command)
}

fn success(run: Run) {
    assert_eq!(run.code, 0, "{}\n{}", run.summary(), run.stderr);
}

fn report(pkg: &Path, item: &str, candidate: &str) -> Value {
    let info: Value = serde_json::from_slice(&fs::read(pkg.join("learn.json")).unwrap()).unwrap();
    assert_eq!(info["schema"], "makoto.learn.v1");
    assert_eq!(info["item"], item);
    assert_eq!(info["as"], candidate);
    assert!(info["proof"]["obligations"].as_u64().unwrap() > 0);
    info
}

fn same_file(a: &Path, b: &Path, file: &str) {
    assert_eq!(
        fs::read(a.join(file)).unwrap(),
        fs::read(b.join(file)).unwrap(),
        "{file}"
    );
}
