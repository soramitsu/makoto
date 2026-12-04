//! Qualify a relocated Norito source bundle against the compiler's path-package loader.

mod common;

use common::{kamotsu, kamotsu_env, repo, Dir, Run};
use serde_json::{json, Value};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn run(command: &mut Command) {
    let output = command
        .output()
        .unwrap_or_else(|e| panic!("{command:?}: {e}"));
    assert!(
        output.status.success(),
        "{command:?}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
}

fn archive(checkout: &Path, revision: &str, dest: &Path) {
    fs::create_dir_all(dest).unwrap();
    let tar = dest.with_extension("tar");
    run(Command::new("git")
        .env("GIT_ALLOW_PROTOCOL", "")
        .env("GIT_NO_LAZY_FETCH", "1")
        .arg("--no-replace-objects")
        .arg("-C")
        .arg(checkout)
        .args(["archive", "--format=tar", "--output"])
        .arg(&tar)
        .arg(revision));
    run(Command::new("tar").arg("-xf").arg(&tar).arg("-C").arg(dest));
    fs::remove_file(tar).unwrap();
}

fn record(result: Run, kind: &str) -> Value {
    assert_eq!(result.code, 0, "{}\n{}", result.summary(), result.stderr);
    result
        .record(kind)
        .unwrap_or_else(|| panic!("missing {kind}: {}", result.summary()))
        .clone()
}

#[test]
#[ignore = "requires local Git checkouts of the three libraries pinned for Norito"]
fn pinned_norito_bundle_matches_independent_git_archives_without_git_on_path() {
    let catalog = std::env::var_os("KAMOTSU_TEST_CATALOG")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo().join("libraries/sources.toml"))
        .canonicalize()
        .unwrap();
    let pins: toml::Value = fs::read_to_string(&catalog).unwrap().parse().unwrap();
    let temp = Dir::new("norito-source-bundle");
    let archives = temp.path().join("archives");
    let names = ["norito", "sha2", "simdutf8"];
    for name in names {
        let pin = &pins["libraries"][name];
        archive(
            &catalog.parent().unwrap().join(name),
            pin["revision"].as_str().unwrap(),
            &archives.join(name),
        );
    }
    let (core, files, tree) = {
        let package = kamotsu::load(&archives.join("norito"))
            .unwrap_or_else(|e| panic!("archived Norito failed to compile: {:?}", e.diagnostics));
        (
            package.program().digest().unwrap(),
            package.inventory.files.len(),
            package.inventory.tree,
        )
    };
    fs::remove_dir_all(&archives).unwrap();

    let control = temp.path().join("control");
    fs::create_dir(&control).unwrap();
    let fetched = record(
        kamotsu(
            &control,
            &[
                "fetch",
                "--catalog",
                catalog.to_str().unwrap(),
                "--root",
                "norito",
            ],
        ),
        "fetch",
    );
    let lock = fetched["source_lock"].as_str().unwrap();
    let plan = record(kamotsu(&control, &["plan"]), "plan");
    assert_eq!(plan["root"], "norito");
    assert_eq!(plan["source_lock"], lock);
    let mut packages: Vec<_> = plan["packages"]
        .as_array()
        .unwrap()
        .iter()
        .map(|p| p["name"].as_str().unwrap())
        .collect();
    packages.sort_unstable();
    assert_eq!(packages, names);
    let mut edges: Vec<_> = plan["edges"]
        .as_array()
        .unwrap()
        .iter()
        .map(|e| (e["from"].as_str().unwrap(), e["to"].as_str().unwrap()))
        .collect();
    edges.sort_unstable();
    assert_eq!(edges, [("norito", "sha2"), ("norito", "simdutf8")]);

    let original = control.join("export");
    let export = record(
        kamotsu(&control, &["bundle", "export", original.to_str().unwrap()]),
        "source-bundle",
    );
    assert_eq!(export["source_lock"], lock);
    let relocated = temp.path().join("relocated-bundle");
    fs::rename(original, &relocated).unwrap();
    fs::remove_dir_all(control).unwrap();
    let empty = temp.path().join("empty");
    fs::create_dir(&empty).unwrap();
    let check = record(
        kamotsu_env(
            &empty,
            &[
                "bundle",
                "verify",
                relocated.to_str().unwrap(),
                "--expect-source-lock",
                lock,
            ],
            &[("PATH", empty.to_str().unwrap())],
        ),
        "source-bundle-check",
    );
    assert_eq!(check["root"], "norito");
    assert_eq!(check["source_lock"], lock);
    assert_eq!(check["packages"], names.len());
    assert_eq!(check["core"], json!(core));
    assert_eq!(check["files"], files);
    assert_eq!(check["linked_tree"], json!(tree));
    eprintln!("Pinned Norito {}: {} packages, {} edges, {files} linked files, tree {tree}, Core {core}, source lock {lock}", pins["libraries"]["norito"]["revision"].as_str().unwrap(), packages.len(), edges.len());

    let mapping = relocated.join("Kamotsu.sources.lock");
    let original = fs::read_to_string(&mapping).unwrap();
    let swapped = original
        .replace("\"../sha2\"", "\"../swap\"")
        .replace("\"../simdutf8\"", "\"../sha2\"")
        .replace("\"../swap\"", "\"../simdutf8\"");
    assert_ne!(original, swapped);
    fs::write(mapping, swapped).unwrap();
    let refused = kamotsu_env(
        &empty,
        &["bundle", "verify", relocated.to_str().unwrap()],
        &[("PATH", empty.to_str().unwrap())],
    );
    assert_eq!(refused.code, 1, "{}", refused.summary());
    assert!(
        refused.summary().contains("edges for `norito` differ"),
        "{}",
        refused.summary()
    );
}
