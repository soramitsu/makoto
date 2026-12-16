//! A 0.1 library's names must survive linking under a 0.2 root, including
//! recursive specifications like Norito's payload::capacity.
mod common;

use common::{kamotsu_without_lean, Dir};
use std::{fs, path::Path};

fn library(root: &Path, name: &str, version: &str, module: &str, dependency: Option<&str>) {
    let path = root.join(name);
    fs::create_dir_all(path.join("src")).unwrap();
    let dependencies = dependency.map_or_else(String::new, |lib| {
        format!("[dependencies]\n{lib} = {{ path = \"../{lib}\" }}\n")
    });
    fs::write(
        path.join("Kamotsu.toml"),
        format!(
            r#"[package]
name = "{name}"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "{version}"
[library]
modules = ["{module}"]
{dependencies}"#
        ),
    )
    .unwrap();
}

fn packages() -> Dir {
    let dir = Dir::new("linked-operations");
    let root = dir.path();
    library(root, "legacy", "0.1.0", "payload", None);
    fs::write(
        root.join("legacy/src/payload.spec.mkt"),
        r#"pub spec fn capacity(radix: int, n: int) -> int
    requires n >= 0
    decreases n
{
    if n == 0 { radix } else { 1 + capacity(radix, n - 1) }
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("legacy/src/payload.mkt"),
        r#"fn vec_capacity(x: u8) -> u8 { x }
fn check(x: u8) -> u8 {
    assert capacity(7, 0) == 7;
    vec_capacity(x)
}
"#,
    )
    .unwrap();
    library(root, "bridge", "0.1.0", "forward", Some("legacy"));
    fs::write(
        root.join("bridge/src/forward.spec.mkt"),
        "use payload::capacity;\npub spec fn observed() -> int { capacity(7, 0) }\n",
    )
    .unwrap();
    fs::write(root.join("bridge/src/forward.mkt"), "").unwrap();
    library(root, "service", "0.2.0", "caller", Some("bridge"));
    dir
}

#[test]
fn linked_operations_replay_in_both_profiles() {
    let dir = packages();
    fs::write(
        dir.path().join("service/src/caller.mkt"),
        r#"fn check(v: &Vec<u8>) {
    assert payload::capacity(7, 0) == 7;
    assert forward::observed() == 7;
    assert capacity(v) >= v@.len();
}
"#,
    )
    .unwrap();
    for (name, profile) in [
        ("bridge", "makoto-linear/3"),
        ("service", "makoto-linear/4"),
    ] {
        let root = dir.path().join(name);
        let build = kamotsu_without_lean(&root, &["build", "--release", "--unreviewed"]);
        assert_eq!(build.code, 0, "{}", build.summary());
        let artifact = format!("target/release/{name}");
        let ofuda = format!("{artifact}.ofuda");
        let verify = kamotsu_without_lean(&root, &["verify", "--unreviewed", &ofuda, &artifact]);
        assert_eq!(verify.code, 0, "{}", verify.summary());
        let receipt: serde_json::Value =
            serde_json::from_slice(&fs::read(root.join(ofuda)).unwrap()).unwrap();
        assert_eq!(receipt["toolchain"]["saniwa_profile"], profile);
        assert!(receipt["obligations"]
            .as_array()
            .unwrap()
            .iter()
            .any(|goal| {
                goal["id"] == "payload::capacity#d.termination.1" && goal["status"] == "proved"
            }));
    }
}

#[test]
fn services_modules_cannot_redefine_or_import_reserved_operations() {
    let dir = packages();
    let service = dir.path().join("service");
    for source in [
        "spec fn capacity(x: int) -> int { x }",
        "use payload::capacity;",
        "fn vec_capacity(x: u8) -> u8 { x }",
    ] {
        fs::write(service.join("src/caller.mkt"), source).unwrap();
        let run = kamotsu_without_lean(&service, &["check"]);
        assert!(run.has_error("E0331"), "{source}: {}", run.summary());
    }
}
