//! `kamotsu test --bounds`: every direct registry range of the root is checked and tested at
//! its floor, alone and then jointly, against the reviewed index of the active selection.
//! Each case keeps its lock under `target/kamotsu/bounds/v1/`; neither active lock changes.
//! The registries are local Git repositories beside the index file; nothing uses the network.
mod common;

use common::{kamotsu_without_lean as run, Dir, Run};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

const LOCK: &str = "Kamotsu.sources.lock";

fn manifest(name: &str, version: &str, library: Option<&str>, deps: &str) -> String {
    let library = library.map_or(String::new(), |m| format!("[library]\nmodules = ['{m}']\n"));
    format!(
        "[package]\nname = '{name}'\nversion = '{version}'\nedition = '2027'\n\
         [toolchain]\nmakoto = '0.1.0'\nproof_profile = 'makoto-linear/3'\n\
         {library}[dependencies]\n{deps}"
    )
}

fn dep(name: &str, range: &str) -> String {
    format!("{name} = {{registry = 'example', version = '{range}'}}\n")
}

fn path_dep(name: &str) -> String {
    format!("{name} = {{path = '../{name}'}}\n")
}

fn git(dir: &Path, args: &[&str]) -> String {
    let output = Command::new("git")
        .current_dir(dir)
        .args([
            "-c",
            "user.name=Fixture",
            "-c",
            "user.email=fixture@example.invalid",
            "-c",
            "core.hooksPath=/dev/null",
            "-c",
            "commit.gpgsign=false",
        ])
        .args(args)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "git {args:?}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap().trim_end().to_owned()
}

struct Record {
    name: String,
    version: String,
    revision: String,
    sha256: String,
    yanked: bool,
}

/// Local Git repositories, one per package, beside `index.toml`, where acquisition finds
/// them offline.
struct Registry {
    tmp: Dir,
    repos: PathBuf,
    index: PathBuf,
    records: Vec<Record>,
}

impl Registry {
    fn new(label: &str) -> Self {
        let tmp = Dir::new(label);
        let repos = tmp.path().join("registry");
        fs::create_dir(&repos).unwrap();
        Self { index: repos.join("index.toml"), tmp, repos, records: Vec::new() }
    }

    /// Commit `name@version` with its manifest and `files`, replacing its earlier `src/`.
    fn publish(&mut self, name: &str, version: &str, library: Option<&str>, deps: &str, files: &[(&str, &str)]) {
        let dir = self.repos.join(name);
        if dir.exists() {
            fs::remove_dir_all(dir.join("src")).unwrap();
        } else {
            fs::create_dir_all(&dir).unwrap();
            git(&dir, &["init", "--quiet", "--object-format=sha1"]);
            git(&dir, &["remote", "add", "origin", &format!("https://github.com/example/{name}.git")]);
        }
        fs::write(dir.join("Kamotsu.toml"), manifest(name, version, library, deps)).unwrap();
        fs::write(dir.join("README"), "tracked documentation\n").unwrap();
        for (path, text) in files {
            let file = dir.join(path);
            fs::create_dir_all(file.parent().unwrap()).unwrap();
            fs::write(file, text).unwrap();
        }
        git(&dir, &["add", "--all"]);
        git(&dir, &["commit", "--quiet", "-m", version]);
        let mut hash = Sha256::new();
        for line in git(&dir, &["ls-files", "--stage"]).lines() {
            let (metadata, path) = line.split_once('\t').unwrap();
            hash.update(metadata.split_once(' ').unwrap().0);
            hash.update(b" ");
            hash.update(path);
            hash.update(b"\0");
            hash.update(Sha256::digest(fs::read(dir.join(path)).unwrap()));
        }
        self.records.push(Record {
            name: name.into(),
            version: version.into(),
            sha256: format!("{:x}", hash.finalize()),
            revision: git(&dir, &["rev-parse", "HEAD"]),
            yanked: false,
        });
    }

    /// A library owning the module of its own name.
    fn library(&mut self, name: &str, version: &str, deps: &str, source: &str) {
        let file = format!("src/{name}.mkt");
        self.publish(name, version, Some(name), deps, &[(&file, source)]);
    }

    /// A library with public functions: the policy needs their contracts and examples in a
    /// spec file.
    fn sealed(&mut self, name: &str, version: &str, deps: &str, source: &str, spec: &str) {
        let (file, spec_file) = (format!("src/{name}.mkt"), format!("src/{name}.spec.mkt"));
        self.publish(name, version, Some(name), deps, &[(&file, source), (&spec_file, spec)]);
    }

    fn yank(&mut self, name: &str, version: &str) {
        let record = self.records.iter_mut().find(|r| r.name == name && r.version == version).unwrap();
        record.yanked = true;
    }

    /// Write the index and return its digest.
    fn digest(&self) -> String {
        let mut text = "format = 1\nregistry = 'example'\n".to_owned();
        for r in &self.records {
            text.push_str(&format!(
                "[[packages]]\nname = '{}'\nversion = '{}'\nurl = \"https://github.com/example/{}.git\"\n\
                 revision = \"{}\"\nsha256 = \"{}\"\nyanked = {}\n",
                r.name, r.version, r.name, r.revision, r.sha256, r.yanked
            ));
        }
        fs::write(&self.index, text).unwrap();
        let digest = run(self.tmp.path(), &["registry", "digest", self.index.to_str().unwrap()]);
        digest.record("registry-index").unwrap()["index_digest"].as_str().unwrap().to_owned()
    }

    fn index(&self) -> &str {
        self.index.to_str().unwrap()
    }

    /// An editable binary root with `deps` and `main`.
    fn editable(&self, dir: &str, deps: &str, main: &str) -> PathBuf {
        let root = self.tmp.path().join(dir);
        fs::create_dir_all(root.join("src")).unwrap();
        fs::write(root.join("Kamotsu.toml"), manifest("app", "1.0.0", None, deps)).unwrap();
        fs::write(root.join("src/main.mkt"), main).unwrap();
        root
    }

    /// The first fetch of an editable root (format 3).
    fn fetch(&self, root: &Path, digest: &str, extra: &[&str]) {
        let mut args = vec!["fetch", "--index", self.index(), "--expect-index", digest];
        args.extend_from_slice(extra);
        succeeds(run(root, &args));
    }

    /// A pinned control directory for registry root `app` (format 2).
    fn control(&self, dir: &str, digest: &str, extra: &[&str]) -> PathBuf {
        self.control_at(dir, digest, "^1", extra)
    }

    /// A pinned control directory for registry root `app` requested as `app@<range>`.
    fn control_at(&self, dir: &str, digest: &str, range: &str, extra: &[&str]) -> PathBuf {
        let control = self.tmp.path().join(dir);
        fs::create_dir_all(&control).unwrap();
        let mut args = vec!["fetch", "--root", "app", "--version", range, "--index", self.index(), "--expect-index", digest];
        args.extend_from_slice(extra);
        succeeds(run(&control, &args));
        control
    }

    fn bounds(&self, root: &Path, digest: &str, extra: &[&str]) -> Run {
        let mut args = vec!["test", "--bounds", "--index", self.index(), "--expect-index", digest];
        args.extend_from_slice(extra);
        run(root, &args)
    }
}

fn succeeds(result: Run) {
    assert_eq!(result.code, 0, "{}\n{}", result.summary(), result.stderr);
}

/// Both active locks, byte for byte.
fn active(root: &Path) -> (Option<Vec<u8>>, Option<Vec<u8>>) {
    (fs::read(root.join(LOCK)).ok(), fs::read(root.join("Kamotsu.lock")).ok())
}

/// The `bounds_case` records, labelled `one/<name>` or `joint`, in output order.
fn cases(result: &Run) -> Vec<(String, &Value)> {
    result
        .messages
        .iter()
        .filter(|m| m["kind"] == "bounds_case")
        .map(|m| {
            let label = match m["case"].as_str().unwrap() {
                "one" => format!("one/{}", m["package"].as_str().unwrap()),
                case => {
                    assert_eq!(case, "joint");
                    assert!(m["package"].is_null());
                    case.to_owned()
                }
            };
            (label, m)
        })
        .collect()
}

fn case<'a>(result: &'a Run, label: &str) -> &'a Value {
    cases(result)
        .into_iter()
        .find(|(l, _)| l == label)
        .unwrap_or_else(|| panic!("no case {label}: {}", result.summary()))
        .1
}

fn labels(result: &Run) -> Vec<String> {
    cases(result).into_iter().map(|(label, _)| label).collect()
}

/// The stage, the verdict and the reason of a case.
fn outcome(result: &Run, label: &str) -> (String, bool, String) {
    let record = case(result, label);
    (
        record["stage"].as_str().unwrap().to_owned(),
        record["passed"].as_bool().unwrap(),
        record["reason"].as_str().unwrap_or("").to_owned(),
    )
}

/// The selected versions recorded in a case's lock file, after checking the record's path,
/// digest and file name.
fn selected(result: &Run, label: &str) -> BTreeMap<String, String> {
    let record = case(result, label);
    let path = PathBuf::from(record["lock_path"].as_str().unwrap_or_else(|| panic!("{label} has no lock: {record}")));
    assert_eq!(path.file_name().unwrap(), LOCK);
    let directory = match label.strip_prefix("one/") {
        Some(name) => format!("one/{}", name.bytes().map(|b| format!("{b:02x}")).collect::<String>()),
        None => "joint".into(),
    };
    assert!(path.parent().unwrap().ends_with(&directory), "{}", path.display());
    let bytes = fs::read(&path).unwrap();
    // The record's digest is the source digest of exactly these bytes.
    let source = Sha256::new().chain_update(b"makoto.source.v1\0").chain_update(&bytes).finalize();
    assert_eq!(record["lock"], format!("sha256:{source:x}"), "{label}");
    let lock: toml::Table = toml::from_str(std::str::from_utf8(&bytes).unwrap()).unwrap();
    lock["registry"]["versions"]
        .as_table()
        .unwrap()
        .iter()
        .map(|(name, version)| (name.clone(), version.as_str().unwrap().to_owned()))
        .collect()
}

fn versions(pairs: &[(&str, &str)]) -> BTreeMap<String, String> {
    pairs.iter().map(|(n, v)| (n.to_string(), v.to_string())).collect()
}

fn summary(result: &Run) -> &Value {
    result.record("bounds").unwrap_or_else(|| panic!("no bounds record: {}", result.summary()))
}

mod norito_sha2_floor_matrix {
    use super::*;

    const SHA2_OLD: &str = "pub fn identity(x: u8) -> u8 { x }\n";
    const SHA2_OLD_SPEC: &str = "pub fn identity(x: u8) -> u8 ensures result == x;\n\
                                 example identity(1) == 1;\nexample identity(1) != 2;\n";
    const SHA2_NEW: &str = "pub fn identity(x: u8) -> u8 { x }\n\npub fn schema_hash(x: u8) -> u8 { x }\n";
    const SHA2_NEW_SPEC: &str = "pub fn identity(x: u8) -> u8 ensures result == x;\n\
                                 example identity(1) == 1;\nexample identity(1) != 2;\n\
                                 pub fn schema_hash(x: u8) -> u8 ensures result == x;\n\
                                 example schema_hash(3) == 3;\nexample schema_hash(3) != 4;\n";
    const MAIN: &str = "mod sha256;\nmod other;\n\nfn main() -> u8 {\n    sha256::schema_hash(other::value())\n}\n\n\
                        #[test]\nfn hashes_the_schema() {\n    let x = sha256::schema_hash(other::value());\n    assert x == x;\n}\n";

    fn registry(label: &str) -> Registry {
        let mut registry = Registry::new(label);
        let sha2 = |source, spec| [("src/sha256.mkt", source), ("src/sha256.spec.mkt", spec)];
        registry.publish("sha2", "1.0.0", Some("sha256"), "", &sha2(SHA2_OLD, SHA2_OLD_SPEC));
        registry.publish("sha2", "1.1.0", Some("sha256"), "", &sha2(SHA2_NEW, SHA2_NEW_SPEC));
        for (version, value) in [("1.0.0", 1), ("1.2.0", 2)] {
            let source = format!("pub fn value() -> u8 {{ {value} }}\n");
            let spec = format!(
                "pub fn value() -> u8 ensures result == {value};\nexample value() == {value};\nexample value() != 9;\n"
            );
            registry.sealed("other", version, "", &source, &spec);
        }
        registry
    }

    fn deps() -> String {
        dep("sha2", "^1.0") + &dep("other", "^1.0")
    }

    /// The matrix of §11.6: ordinary `test` passes at the newest releases; `one/other`
    /// passes; `one/sha2` and `joint` fail at check on the missing symbol.
    fn matrix(registry: &Registry, root: &Path, digest: &str, root_pin: &[(&str, &str)]) -> Run {
        let before = active(root);
        succeeds(run(root, &["test"]));
        let result = registry.bounds(root, digest, &[]);
        assert_eq!(result.code, 1, "{}", result.summary());
        assert_eq!(labels(&result), ["one/other", "one/sha2", "joint"]);
        let with_root = |pairs: &[(&str, &str)]| versions(&[pairs, root_pin].concat());
        assert_eq!(outcome(&result, "one/other"), ("done".into(), true, String::new()));
        assert_eq!(selected(&result, "one/other"), with_root(&[("sha2", "1.1.0"), ("other", "1.0.0")]));
        for (label, chosen) in [
            ("one/sha2", [("sha2", "1.0.0"), ("other", "1.2.0")]),
            ("joint", [("sha2", "1.0.0"), ("other", "1.0.0")]),
        ] {
            let (stage, passed, reason) = outcome(&result, label);
            assert_eq!((stage.as_str(), passed), ("check", false), "{label}: {reason}");
            assert!(reason.starts_with("E0330") && reason.contains("schema_hash"), "{label}: {reason}");
            assert_eq!(selected(&result, label), with_root(&chosen));
            assert!(
                result.messages_of("K0510").iter().any(|m| m.contains(&format!("bounds case {label} failed during check"))),
                "{}",
                result.summary()
            );
        }
        assert!(result.has_error("E0330"), "{}", result.summary());
        assert_eq!(case(&result, "one/sha2")["floors"], serde_json::json!({"sha2": "1.0.0"}));
        assert_eq!(case(&result, "joint")["floors"], serde_json::json!({"other": "1.0.0", "sha2": "1.0.0"}));
        let run_record = summary(&result);
        assert_eq!(run_record["root"], "app");
        assert_eq!(run_record["index"], digest);
        assert_eq!(run_record["cases"], 3);
        assert_eq!(run_record["passed"], false);
        assert_eq!(active(root), before, "an active lock changed");
        result
    }

    #[test]
    fn editable_root() {
        let registry = registry("bounds-norito-editable");
        let digest = registry.digest();
        let root = registry.editable("work/app", &deps(), MAIN);
        registry.fetch(&root, &digest, &[]);
        succeeds(run(&root, &["prove"]));
        assert!(root.join("Kamotsu.lock").is_file());
        let first = matrix(&registry, &root, &digest, &[]);

        // The closure identity, the run and every case lock survive relocating the root.
        let moved = registry.tmp.path().join("moved/app");
        common::copy_dir(&root, &moved);
        let again = registry.bounds(&moved, &digest, &[]);
        assert_eq!(again.code, 1, "{}", again.summary());
        for field in ["closure", "run"] {
            assert_eq!(summary(&again)[field], summary(&first)[field], "{field}");
        }
        for label in ["one/other", "one/sha2", "joint"] {
            assert_eq!(case(&again, label)["lock"], case(&first, label)["lock"]);
        }
        // An edited source is a new closure and a new run.
        fs::write(moved.join("src/main.mkt"), MAIN.replace("x == x", "x >= x")).unwrap();
        let edited = registry.bounds(&moved, &digest, &[]);
        assert_ne!(summary(&edited)["closure"], summary(&first)["closure"], "{}", edited.summary());
        assert_ne!(summary(&edited)["run"], summary(&first)["run"]);
    }

    #[test]
    fn pinned_root() {
        let mut registry = registry("bounds-norito-pinned");
        registry.publish("app", "1.0.0", None, &deps(), &[("src/main.mkt", MAIN)]);
        let digest = registry.digest();
        let control = registry.control("control", &digest, &[]);
        let result = matrix(&registry, &control, &digest, &[("app", "1.0.0")]);
        let active: toml::Table = toml::from_str(&fs::read_to_string(control.join(LOCK)).unwrap()).unwrap();
        for label in ["one/other", "one/sha2", "joint"] {
            let path = case(&result, label)["lock_path"].as_str().unwrap().to_owned();
            let lock: toml::Table = toml::from_str(&fs::read_to_string(path).unwrap()).unwrap();
            assert_eq!(lock["format"].as_integer(), Some(2));
            assert_eq!(lock["packages"]["app"], active["packages"]["app"], "{label}");
            assert_eq!(lock["registry"]["root_requirement"].as_str(), Some("^1"));
        }
    }
}

mod floor_forms_and_conflicts {
    use super::*;

    /// One direct dependency per row of the floor table, each published at its floor.
    const ROWS: &[(&str, &str, &[&str], Option<&str>)] = &[
        ("caret", "^1.2", &["1.2.0", "1.3.0"], Some("1.2.0")),
        ("tilde", "~1.4", &["1.4.0", "1.4.5"], Some("1.4.0")),
        ("exact", "=2.3", &["2.3.0"], Some("2.3.0")),
        ("least", ">=1.1", &["1.1.0", "3.0.0"], Some("1.1.0")),
        ("wild", "1.2.*", &["1.2.0", "1.2.7"], Some("1.2.0")),
        ("bare", "1", &["1.0.0", "1.9.0"], Some("1.0.0")),
        ("both", ">=1.2, <2", &["1.2.0", "1.5.0"], Some("1.2.0")),
        ("star", "*", &["1.0.0"], None),
        ("upper", "<2", &["1.0.0"], None),
        ("strict", ">1.0.0", &["1.0.0", "1.1.0"], None),
        ("apart", "^1.2, >1.5", &["1.6.0"], None),
    ];

    #[test]
    fn range_rows() {
        let mut registry = Registry::new("bounds-rows");
        let mut deps = String::new();
        for (name, range, releases, _) in ROWS {
            for version in *releases {
                registry.library(name, version, "", "");
            }
            deps.push_str(&dep(name, range));
        }
        let digest = registry.digest();
        let root = registry.editable("rows/app", &deps, "fn main() {}\n");
        registry.fetch(&root, &digest, &[]);
        let before = active(&root);
        let result = registry.bounds(&root, &digest, &[]);
        assert_eq!(result.code, 1, "{}", result.summary());
        let mut expected: Vec<String> = ROWS.iter().map(|(name, ..)| format!("one/{name}")).collect();
        expected.sort();
        expected.push("joint".into());
        assert_eq!(labels(&result), expected);
        for (name, range, _, floor) in ROWS {
            let label = format!("one/{name}");
            let record = case(&result, &label);
            assert_eq!(record["floors"][name], serde_json::json!(floor), "{label}");
            let (stage, passed, reason) = outcome(&result, &label);
            match floor {
                Some(version) => {
                    assert_eq!((stage.as_str(), passed), ("done", true), "{label}: {reason}");
                    assert_eq!(selected(&result, &label)[*name], *version);
                }
                None => {
                    let message = format!("{name} range {range} has no usable declared inclusive floor");
                    assert_eq!((stage.as_str(), passed, reason.as_str()), ("floor", false, message.as_str()));
                    assert!(record["lock"].is_null() && record["lock_path"].is_null());
                    assert!(result.messages_of("K0508").iter().any(|m| m.contains(&message)), "{}", result.summary());
                }
            }
        }
        let (stage, passed, reason) = outcome(&result, "joint");
        assert_eq!((stage.as_str(), passed), ("floor", false));
        assert!(reason.contains("apart range ^1.2, >1.5") && reason.contains("star range *"), "{reason}");
        assert_eq!(active(&root), before);
    }

    #[test]
    fn absent_and_yanked_floors() {
        let mut registry = Registry::new("bounds-missing-floors");
        registry.library("gone", "1.1.0", "", "");
        registry.library("pulled", "1.0.0", "", "");
        registry.library("pulled", "1.1.0", "", "");
        registry.yank("pulled", "1.0.0");
        registry.library("fine", "1.0.0", "", "");
        let digest = registry.digest();
        let root = registry.editable(
            "missing/app",
            &(dep("gone", "^1.0") + &dep("pulled", "^1.0") + &dep("fine", "^1.0")),
            "fn main() {}\n",
        );
        registry.fetch(&root, &digest, &[]);
        let before = active(&root);
        let result = registry.bounds(&root, &digest, &[]);
        assert_eq!(result.code, 1, "{}", result.summary());
        assert_eq!(outcome(&result, "one/fine"), ("done".into(), true, String::new()));
        assert_eq!(outcome(&result, "one/gone"), ("floor".into(), false, "floor gone@1.0.0 is not in the index".into()));
        assert_eq!(outcome(&result, "one/pulled"), ("floor".into(), false, "floor pulled@1.0.0 is yanked".into()));
        let (stage, _, reason) = outcome(&result, "joint");
        assert_eq!(stage, "floor");
        assert_eq!(reason, "floor gone@1.0.0 is not in the index; floor pulled@1.0.0 is yanked");
        assert!(result
            .messages_of("K0508")
            .iter()
            .any(|m| m.contains("pulled range ^1.0 has no usable declared inclusive floor") && m.contains("is yanked")));
        assert_eq!(active(&root), before);

        // The index must be the active selection's, and --expect-index must match it.
        registry.library("fine", "1.0.1", "", "");
        let extended = registry.digest();
        let stale = registry.bounds(&root, &extended, &[]);
        assert_eq!(stale.code, 1, "{}", stale.summary());
        assert!(stale.messages_of("K0003").iter().any(|m| m.contains("index digest differs")), "{}", stale.summary());
        assert!(stale.record("bounds").is_none());
        let unindexed = run(&root, &["test", "--bounds"]);
        assert_eq!(unindexed.code, 2, "{}", unindexed.summary());
        assert!(unindexed.has_error("K0001"));
        for refused in [
            vec!["test", "--bounds", "--native"],
            vec!["test", "--bounds", "--workspace"],
            vec!["test", "--bounds", "--replace", "fine=../elsewhere"],
            vec!["test", "--bounds", "--pin", "fine=1.0.0"],
        ] {
            let result = run(&root, &refused);
            assert_eq!(result.code, 2, "{refused:?}: {}", result.summary());
        }
        assert_eq!(active(&root), before);
    }

    #[test]
    fn conflicting_diamond_and_joint_only_conflict() {
        let mut registry = Registry::new("bounds-conflicts");
        registry.library("leaf", "1.0.0", "", "");
        registry.library("leaf", "2.0.0", "", "");
        // Diamond: left's floor needs leaf 1, every right needs leaf 2.
        registry.library("left", "1.0.0", &dep("leaf", "^1"), "");
        registry.library("left", "1.1.0", &dep("leaf", "^2"), "");
        registry.library("right", "1.0.0", &dep("leaf", "^2"), "");
        registry.library("right", "1.1.0", &dep("leaf", "^2"), "");
        // Joint only: each floor works with the other's newest release, not with its floor.
        registry.library("a", "1.0.0", &dep("leaf", "^1"), "");
        registry.library("a", "1.1.0", "", "");
        registry.library("b", "1.0.0", &dep("leaf", "^2"), "");
        registry.library("b", "1.1.0", "", "");
        let digest = registry.digest();

        let diamond = registry.editable("diamond/app", &(dep("left", "^1.0") + &dep("right", "^1.0")), "fn main() {}\n");
        registry.fetch(&diamond, &digest, &[]);
        let before = active(&diamond);
        let result = registry.bounds(&diamond, &digest, &[]);
        assert_eq!(result.code, 1, "{}", result.summary());
        let (stage, _, reason) = outcome(&result, "one/left");
        assert_eq!(stage, "resolve");
        assert!(reason.contains("leaf") && reason.contains("left@1.0.0"), "{reason}");
        assert!(case(&result, "one/left")["lock"].is_null());
        assert_eq!(outcome(&result, "one/right").1, true);
        assert_eq!(
            selected(&result, "one/right"),
            versions(&[("left", "1.1.0"), ("right", "1.0.0"), ("leaf", "2.0.0")])
        );
        assert_eq!(outcome(&result, "joint").0, "resolve");
        assert!(result.messages_of("K0509").iter().any(|m| m.contains("cannot resolve bounds case one/left")));
        assert_eq!(active(&diamond), before);

        let joint = registry.editable("joint/app", &(dep("a", "^1.0") + &dep("b", "^1.0")), "fn main() {}\n");
        registry.fetch(&joint, &digest, &[]);
        let result = registry.bounds(&joint, &digest, &[]);
        assert_eq!(result.code, 1, "{}", result.summary());
        assert_eq!(selected(&result, "one/a"), versions(&[("a", "1.0.0"), ("b", "1.1.0"), ("leaf", "1.0.0")]));
        assert_eq!(selected(&result, "one/b"), versions(&[("a", "1.1.0"), ("b", "1.0.0"), ("leaf", "2.0.0")]));
        assert!(outcome(&result, "one/a").1 && outcome(&result, "one/b").1);
        let (stage, passed, reason) = outcome(&result, "joint");
        assert_eq!((stage.as_str(), passed), ("resolve", false));
        assert!(reason.contains("a@1.0.0") && reason.contains("b@1.0.0"), "{reason}");
    }

    #[test]
    fn failed_proof_after_resolution_with_a_fixed_pinned_root() {
        let mut registry = Registry::new("bounds-proof");
        let source = "pub fn value() -> u8 { 12 }\n";
        let spec = |ensures| format!("pub fn value() -> u8 ensures {ensures};\nexample value() == 12;\nexample value() != 11;\n");
        registry.sealed("p", "1.0.0", "", source, &spec("result >= 12"));
        registry.sealed("p", "1.1.0", "", source, &spec("result == 12"));
        let main = "mod p;\nfn main() -> u8 { let v = p::value(); v + 200 }\n";
        registry.publish("app", "1.0.0", None, &dep("p", "^1.0"), &[("src/main.mkt", main)]);
        registry.publish("app", "1.1.0", None, &dep("p", "^1.1"), &[("src/main.mkt", main)]);
        let digest = registry.digest();
        let control = registry.control("control", &digest, &["--pin", "app=1.0.0"]);
        succeeds(run(&control, &["test"]));
        let before = active(&control);
        let result = registry.bounds(&control, &digest, &[]);
        assert_eq!(result.code, 1, "{}", result.summary());
        assert_eq!(labels(&result), ["one/p", "joint"]);
        for label in ["one/p", "joint"] {
            let (stage, passed, reason) = outcome(&result, label);
            assert_eq!((stage.as_str(), passed), ("check", false), "{label}: {reason}");
            assert_eq!(selected(&result, label), versions(&[("app", "1.0.0"), ("p", "1.0.0")]));
        }
        assert!(result.messages_of("K0510").iter().any(|m| m.contains("bounds case one/p failed during check")));
        // The selection resolved and compiled; the open arithmetic goal refused admission.
        assert!(result.has_error("K0201") && result.has_error("K0208"), "{}", result.summary());
        assert!(!result.has_error("E0330") && !result.has_error("K0509"));
        assert_eq!(active(&control), before);
    }

    #[test]
    fn empty_range_set_replays_the_active_selection() {
        let mut registry = Registry::new("bounds-empty");
        registry.library("leaf", "1.0.0", "", "");
        let digest = registry.digest();
        // An all-path editable root without a source lock records a null selection.
        let lone = registry.tmp.path().join("lone");
        for (name, deps, file, source) in [
            ("app", path_dep("util"), "main", "mod util;\nfn main() -> u8 { util::one() }\n#[test]\nfn one() { let x = util::one(); assert x == 1; }\n"),
            ("util", String::new(), "util", "pub fn one() -> u8 { 1 }\n"),
        ] {
            let dir = lone.join(name);
            fs::create_dir_all(dir.join("src")).unwrap();
            let library = (name == "util").then_some("util");
            fs::write(dir.join("Kamotsu.toml"), manifest(name, "1.0.0", library, &deps)).unwrap();
            fs::write(dir.join(format!("src/{file}.mkt")), source).unwrap();
        }
        let spec = "pub fn one() -> u8 ensures result == 1;\nexample one() == 1;\nexample one() != 2;\n";
        fs::write(lone.join("util/src/util.spec.mkt"), spec).unwrap();
        let app = lone.join("app");
        let result = run(&app, &["test", "--bounds"]);
        assert_eq!(result.code, 0, "{}", result.summary());
        assert_eq!(labels(&result), ["joint"]);
        let record = case(&result, "joint");
        assert!(record["lock"].is_null() && record["lock_path"].is_null(), "{record}");
        assert_eq!(record["floors"], serde_json::json!({}));
        assert_eq!(outcome(&result, "joint"), ("done".into(), true, String::new()));
        assert!(summary(&result)["index"].is_null());
        assert_eq!(result.messages.iter().filter(|m| m["kind"] == "test").count(), 1);
        let indexed = run(&app, &["test", "--bounds", "--index", registry.index()]);
        assert_eq!(indexed.code, 2, "{}", indexed.summary());
        assert!(indexed.messages_of("K0001").iter().any(|m| m.contains("takes no --index")));
        assert!(!app.join(LOCK).exists() && !app.join("Kamotsu.lock").exists());

        // A format 3 root whose ranges belong to a path member replays its own lock.
        let root = registry.tmp.path().join("member/app");
        let member = root.with_file_name("local");
        for (dir, name, deps) in [(&root, "app", path_dep("local")), (&member, "local", dep("leaf", "^1"))] {
            fs::create_dir_all(dir.join("src")).unwrap();
            let library = (name == "local").then_some("local");
            fs::write(dir.join("Kamotsu.toml"), manifest(name, "1.0.0", library, &deps)).unwrap();
            let file = if name == "app" { "main" } else { "local" };
            fs::write(dir.join(format!("src/{file}.mkt")), if name == "app" { "fn main() {}\n" } else { "" }).unwrap();
        }
        registry.fetch(&root, &digest, &[]);
        let before = active(&root);
        let result = run(&root, &["test", "--bounds"]);
        assert_eq!(result.code, 0, "{}", result.summary());
        let record = case(&result, "joint");
        let path = record["lock_path"].as_str().unwrap();
        assert_eq!(fs::read(path).unwrap(), before.0.clone().unwrap());
        assert_eq!(selected(&result, "joint"), versions(&[("leaf", "1.0.0")]));
        assert_eq!(active(&root), before);
    }

    #[test]
    fn path_only_bindings_and_case_files() {
        let mut registry = Registry::new("bounds-paths");
        registry.library("helper", "1.0.0", "", "");
        registry.library("helper", "1.1.0", "", "");
        registry.library("oldhelper", "1.0.0", "", "");
        registry.library("util", "1.0.0", &path_dep("oldhelper"), "");
        registry.library("util", "1.1.0", &path_dep("helper"), "");
        registry.library("other", "1.0.0", "", "");
        registry.library("other", "1.2.0", "", "");
        let digest = registry.digest();
        let root = registry.editable("paths/app", &(dep("util", "^1.0") + &dep("other", "^1.0")), "fn main() {}\n");
        registry.fetch(&root, &digest, &["--pin", "helper=1.0.0"]);
        let before = active(&root);

        // util's floor reaches oldhelper by path, which the starting lock never bound.
        let result = registry.bounds(&root, &digest, &[]);
        assert_eq!(result.code, 1, "{}", result.summary());
        for label in ["one/util", "joint"] {
            let (stage, _, reason) = outcome(&result, label);
            assert_eq!(stage, "resolve", "{label}");
            assert!(reason.contains("unranged path dependency oldhelper") && reason.contains("--pin oldhelper=VERSION"), "{reason}");
        }
        // Without a range or pin the path-only helper keeps its starting binding.
        assert_eq!(
            selected(&result, "one/other"),
            versions(&[("util", "1.1.0"), ("helper", "1.0.0"), ("other", "1.0.0")])
        );

        // Operator pins apply to every case; one a case does not reach imposes nothing.
        let pinned = registry.bounds(&root, &digest, &["--pin", "oldhelper=1.0.0", "--pin", "helper=1.1.0"]);
        assert_eq!(pinned.code, 0, "{}", pinned.summary());
        assert_ne!(summary(&pinned)["run"], summary(&result)["run"]);
        assert_eq!(
            selected(&pinned, "one/other"),
            versions(&[("util", "1.1.0"), ("helper", "1.1.0"), ("other", "1.0.0")])
        );
        assert_eq!(
            selected(&pinned, "one/util"),
            versions(&[("util", "1.0.0"), ("oldhelper", "1.0.0"), ("other", "1.2.0")])
        );
        assert_eq!(
            selected(&pinned, "joint"),
            versions(&[("util", "1.0.0"), ("oldhelper", "1.0.0"), ("other", "1.0.0")])
        );
        let conflict = registry.bounds(&root, &digest, &["--pin", "other=1.2.0"]);
        assert!(outcome(&conflict, "one/other").2.contains("--pin other=1.2.0 conflicts with floor other@1.0.0"));
        // An editable name is not a pin: the run refuses it before any case.
        let editable = registry.bounds(&root, &digest, &["--pin", "app=9.0.0"]);
        assert_eq!(editable.code, 1, "{}", editable.summary());
        assert!(
            editable.messages_of("K0003").iter().any(|m| m.contains(
                "operator --pin app=9.0.0: package `app` is editable in Kamotsu.sources.lock: its sources are read in place"
            )),
            "{}",
            editable.summary()
        );
        assert!(cases(&editable).is_empty() && editable.record("bounds").is_none());

        // A rerun reuses identical case files and refuses a changed one.
        let path = case(&pinned, "one/other")["lock_path"].as_str().unwrap().to_owned();
        let rerun = registry.bounds(&root, &digest, &["--pin", "oldhelper=1.0.0", "--pin", "helper=1.1.0"]);
        assert_eq!(rerun.code, 0, "{}", rerun.summary());
        let mut bytes = fs::read(&path).unwrap();
        bytes.extend_from_slice(b"\n");
        fs::write(&path, &bytes).unwrap();
        let changed = registry.bounds(&root, &digest, &["--pin", "oldhelper=1.0.0", "--pin", "helper=1.1.0"]);
        assert_eq!(changed.code, 1, "{}", changed.summary());
        let (stage, _, reason) = outcome(&changed, "one/other");
        assert_eq!(stage, "resolve");
        assert!(reason.contains("exists with different bytes"), "{reason}");
        assert!(changed.messages_of("K0509").iter().any(|m| m.contains("cannot resolve bounds case one/other")));
        assert_eq!(outcome(&changed, "joint").1, true);
        assert_eq!(fs::read(&path).unwrap(), bytes);
        assert_eq!(active(&root), before);
    }

    /// A pinned root `app` 1.0.0 with one range over `p`, published at 1.0.0 and 1.1.0.
    fn pinned_app(label: &str) -> (Registry, String) {
        let mut registry = Registry::new(label);
        registry.library("p", "1.0.0", "", "");
        registry.library("p", "1.1.0", "", "");
        registry.publish("app", "1.0.0", None, &dep("p", "^1.0"), &[("src/main.mkt", "fn main() {}\n")]);
        let digest = registry.digest();
        (registry, digest)
    }

    #[test]
    fn the_run_names_the_active_selection() {
        let (registry, digest) = pinned_app("bounds-run-identity");
        // Two selections of the same compiled closure that differ only in the root request.
        let caret = registry.control_at("caret", &digest, "^1", &[]);
        let exact = registry.control_at("exact", &digest, "=1.0.0", &[]);
        assert_ne!(fs::read(caret.join(LOCK)).unwrap(), fs::read(exact.join(LOCK)).unwrap());
        let runs: Vec<Run> = [&caret, &exact].map(|control| registry.bounds(control, &digest, &[])).into();
        for result in &runs {
            assert_eq!(result.code, 0, "{}", result.summary());
        }
        assert_eq!(summary(&runs[0])["closure"], summary(&runs[1])["closure"]);
        assert_ne!(summary(&runs[0])["run"], summary(&runs[1])["run"]);
    }

    #[test]
    fn a_pinned_case_uses_the_proof_lock_captured_with_the_closure() {
        use rustix::fs::{open, Mode, OFlags};
        use std::io::Write;

        let (registry, digest) = pinned_app("bounds-proof-lock");
        let control = registry.control("control", &digest, &[]);
        succeeds(run(&control, &["prove"]));
        let proof_lock = control.join("Kamotsu.lock");
        assert!(proof_lock.is_file());
        let first = registry.bounds(&control, &digest, &[]);
        assert_eq!(first.code, 0, "{}", first.summary());

        // The first case's lock becomes a FIFO, so the rerun (same run, same case file) stops
        // after freezing the closure and solving, until this test supplies the bytes.
        let path = PathBuf::from(case(&first, "one/p")["lock_path"].as_str().unwrap());
        let bytes = fs::read(&path).unwrap();
        fs::remove_file(&path).unwrap();
        let mkfifo = Command::new("mkfifo").arg(&path).status().unwrap();
        assert!(mkfifo.success());
        let rerun = std::thread::scope(|scope| {
            let running = scope.spawn(|| registry.bounds(&control, &digest, &[]));
            let fifo = loop {
                match open(&path, OFlags::WRONLY | OFlags::NONBLOCK | OFlags::CLOEXEC, Mode::empty()) {
                    Ok(fd) => break fs::File::from(fd),
                    Err(rustix::io::Errno::NXIO) => {
                        assert!(!running.is_finished(), "the rerun never opened {}", path.display());
                        std::thread::sleep(std::time::Duration::from_millis(20));
                    }
                    Err(e) => panic!("cannot open {}: {e}", path.display()),
                }
            };
            // Between the freeze and the reconstruction the proof lock stops being a file.
            fs::remove_file(&proof_lock).unwrap();
            fs::create_dir(&proof_lock).unwrap();
            (&fifo).write_all(&bytes).unwrap();
            drop(fifo);
            running.join().unwrap()
        });
        assert_eq!(rerun.code, 0, "{}", rerun.summary());
        assert_eq!(summary(&rerun)["run"], summary(&first)["run"]);
        for label in ["one/p", "joint"] {
            assert_eq!(outcome(&rerun, label), ("done".into(), true, String::new()), "{label}");
        }
    }
}
