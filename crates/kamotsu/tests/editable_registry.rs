//! An editable root owns one offline selection for its complete source graph.
mod common;

use common::{kamotsu_without_lean as run, Dir, Run};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::fs;
use std::os::unix::fs::{symlink, PermissionsExt};
use std::path::{Path, PathBuf};
use std::process::Command;

const LOCK: &str = "Kamotsu.sources.lock";
const LOCAL: &str = "local = {path = '../local'}\n";
const LEAF: &str = "leaf = {registry = 'example', version = '^1'}\n";

fn manifest(name: &str, version: &str, module: &str, deps: &str) -> String {
    format!(
        "[package]\nname = '{name}'\nversion = '{version}'\nedition = '2027'\n\
             [toolchain]\nmakoto = '0.1.0'\nproof_profile = 'makoto-linear/3'\n\
             [library]\nmodules = ['{module}']\n[dependencies]\n{deps}"
    )
}

fn editable(dir: &Path, name: &str, deps: &str) {
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::write(dir.join("Kamotsu.toml"), manifest(name, "1.0.0", name, deps)).unwrap();
    fs::write(dir.join(format!("src/{name}.mkt")), "").unwrap();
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

#[derive(Clone)]
struct Record {
    name: String,
    version: String,
    revision: String,
    sha256: String,
}

impl Record {
    fn fields(&self) -> String {
        format!(
            "url = \"https://github.com/example/{}.git\"\nrevision = \"{}\"\nsha256 = \"{}\"\n",
            self.name, self.revision, self.sha256
        )
    }
}

/// The index's tracked-file hash includes non-compiler files and the executable bit.
fn publish(repos: &Path, name: &str, version: &str, module: &str, deps: &str) -> Record {
    let dir = repos.join(name);
    if dir.exists() {
        fs::remove_dir_all(dir.join("src")).unwrap();
    } else {
        fs::create_dir_all(&dir).unwrap();
        git(&dir, &["init", "--quiet", "--object-format=sha1"]);
        git(
            &dir,
            &[
                "remote",
                "add",
                "origin",
                &format!("https://github.com/example/{name}.git"),
            ],
        );
    }
    fs::create_dir(dir.join("src")).unwrap();
    fs::write(dir.join("Kamotsu.toml"), manifest(name, version, module, deps)).unwrap();
    fs::write(dir.join(format!("src/{module}.mkt")), "").unwrap();
    fs::write(dir.join("README"), "tracked documentation\n").unwrap();
    commit(&dir, name, version)
}

/// Change the files of a published package and record the new commit under the same version.
fn amend(repos: &Path, name: &str, version: &str, edit: impl FnOnce(&Path)) -> Record {
    let dir = repos.join(name);
    edit(&dir);
    commit(&dir, name, version)
}

fn commit(dir: &Path, name: &str, version: &str) -> Record {
    git(dir, &["add", "--all"]);
    git(dir, &["commit", "--quiet", "-m", version]);
    let mut hash = Sha256::new();
    for line in git(dir, &["ls-files", "--stage"]).lines() {
        let (metadata, path) = line.split_once('\t').unwrap();
        hash.update(metadata.split_once(' ').unwrap().0);
        hash.update(b" ");
        hash.update(path);
        hash.update(b"\0");
        hash.update(Sha256::digest(fs::read(dir.join(path)).unwrap()));
    }
    Record {
        name: name.into(),
        version: version.into(),
        sha256: format!("{:x}", hash.finalize()),
        revision: git(dir, &["rev-parse", "HEAD"]),
    }
}

struct Fixture {
    tmp: Dir,
    repos: PathBuf,
    root: PathBuf,
    local: PathBuf,
    index: PathBuf,
}

impl Fixture {
    fn new(label: &str) -> Self {
        let tmp = Dir::new(label);
        let repos = tmp.path().join("registry");
        fs::create_dir(&repos).unwrap();
        let root = tmp.path().join("first/app");
        let local = root.with_file_name("local");
        editable(&root, "app", LOCAL);
        editable(&local, "local", LEAF);
        Self {
            index: repos.join("index.toml"),
            tmp,
            repos,
            root,
            local,
        }
    }

    fn index(&self, records: &[Record]) -> String {
        let mut text = "format = 1\nregistry = 'example'\n".to_owned();
        for r in records {
            text.push_str(&format!(
                "[[packages]]\nname = '{}'\nversion = '{}'\n{}",
                r.name,
                r.version,
                r.fields()
            ));
        }
        fs::write(&self.index, text).unwrap();
        ok(
            run(&self.root, &["registry", "digest", self.index.to_str().unwrap()]),
            "registry-index",
        )["index_digest"]
            .as_str()
            .unwrap()
            .to_owned()
    }

    fn fetch(&self, digest: &str, extra: &[&str]) -> Run {
        let mut args = vec![
            "fetch",
            "--index",
            self.index.to_str().unwrap(),
            "--expect-index",
            digest,
        ];
        args.extend_from_slice(extra);
        run(&self.root, &args)
    }

    fn selected(&self) -> Record {
        let leaf = publish(&self.repos, "leaf", "1.0.0", "leaf", "");
        let digest = self.index(std::slice::from_ref(&leaf));
        ok(self.fetch(&digest, &[]), "fetch");
        leaf
    }

    fn lock(&self) -> String {
        fs::read_to_string(self.root.join(LOCK)).unwrap()
    }
}

fn ok(result: Run, kind: &str) -> Value {
    assert_eq!(result.code, 0, "{}\n{}", result.summary(), result.stderr);
    result
        .record(kind)
        .unwrap_or_else(|| panic!("missing {kind}: {}", result.summary()))
        .clone()
}

fn succeeds(result: Run) {
    assert_eq!(result.code, 0, "{}\n{}", result.summary(), result.stderr);
}

fn refused(result: Run, expected: &[&str]) {
    let message = format!("{}\n{}", result.summary(), result.stderr);
    assert_ne!(result.code, 0, "{message}");
    for s in expected {
        assert!(message.contains(s), "missing {s:?} in {message}");
    }
    assert!(result.record("witness-cache").is_none(), "{message}");
}

fn human(dir: &Path, args: &[&str]) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_kamotsu"))
        .current_dir(dir)
        .args(args)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap()
}

fn plan(dir: &Path) -> Value {
    ok(run(dir, &["plan"]), "plan")
}

fn approval(plan: &Value) -> &str {
    plan["approvals"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["commands"].as_array().unwrap().contains(&json!("check")))
        .unwrap()["approval_digest"]
        .as_str()
        .unwrap()
}

#[test]
fn fetch_pins_the_editable_closures_requests_in_one_canonical_lock() {
    let f = Fixture::new("editable-order");
    let older = publish(&f.repos, "leaf", "1.0.0", "leaf", "");
    let leaf = publish(&f.repos, "leaf", "1.1.0", "leaf", "");
    let digest = f.index(&[older.clone(), leaf.clone()]);
    refused(
        run(&f.root, &["check"]),
        &[
            "local/Kamotsu.toml",
            "fetch --index",
            "--expect-index",
            f.root.to_str().unwrap(),
        ],
    );
    for extra in [
        vec!["--root", "app"],
        vec!["--version", "^1"],
        vec!["--root", "app", "--version", "^1"],
    ] {
        refused(f.fetch(&digest, &extra), &[extra[0]]);
        assert!(!f.root.join(LOCK).exists());
    }
    let fetched = ok(f.fetch(&digest, &[]), "fetch");
    let lock = f.lock();
    assert!(
        lock.contains(
            r#"[edges.local]
leaf = { registry = "example", version = "^1" }"#
        ),
        "{lock}"
    );
    let parsed: toml::Table = toml::from_str(&lock).unwrap();
    assert_eq!(parsed["format"].as_integer(), Some(3));
    assert_eq!(parsed["root"].as_str(), Some("app"));
    assert_eq!(
        parsed["editable"]
            .as_array()
            .unwrap()
            .iter()
            .map(|n| n.as_str().unwrap())
            .collect::<Vec<_>>(),
        ["app", "local"]
    );
    assert!(parsed["registry"].get("root_requirement").is_none());
    assert_eq!(parsed["edges"].as_table().unwrap().len(), 3);
    assert_eq!(parsed["packages"].as_table().unwrap().len(), 1);
    assert_eq!(fetched["registry"]["versions"], json!({"leaf": "1.1.0"}));

    fs::remove_file(f.root.join(LOCK)).unwrap();
    assert_eq!(digest, f.index(&[leaf.clone(), older]));
    ok(f.fetch(&digest, &[]), "fetch");
    assert_eq!(lock, f.lock());
    let shown = plan(&f.root);
    let text = human(&f.root, &["plan"]);
    for (name, directory, pinned) in [
        ("app", &f.root, false),
        ("local", &f.local, false),
        ("leaf", &f.repos, true),
    ] {
        let pkg = shown["packages"]
            .as_array()
            .unwrap()
            .iter()
            .find(|n| n["name"] == name)
            .unwrap();
        let why = ok(run(&f.root, &["why", name]), "why");
        let trace = human(&f.root, &["why", name]);
        for row in [pkg, &why] {
            if pinned {
                assert_eq!(row["pin"]["revision"], leaf.revision);
            } else {
                assert_eq!(row["pin"], Value::Null);
                assert_eq!(
                    Path::new(row["directory"].as_str().unwrap()),
                    directory.canonicalize().unwrap()
                );
            }
        }
        let locator = if pinned {
            leaf.revision.clone()
        } else {
            directory.canonicalize().unwrap().display().to_string()
        };
        assert!(
            trace.contains(&locator) && text.contains(&locator),
            "{trace}\n{text}"
        );
        assert_eq!(trace.contains("https://github.com/example/leaf.git"), pinned);
    }
    succeeds(run(&f.root, &["check"]));
    fs::write(f.root.join(LOCK), format!("{lock}\n")).unwrap();
    refused(run(&f.root, &["plan"]), &["canonical"]);
}

#[test]
fn plan_moves_with_sources_and_binds_edits_and_the_reviewed_snapshot() {
    let f = Fixture::new("editable-relocation");
    f.selected();
    let before = plan(&f.root);
    let lock = f.lock();
    fs::rename(&f.repos, f.tmp.path().join("hidden-origins")).unwrap();
    fs::rename(f.root.parent().unwrap(), f.tmp.path().join("moved")).unwrap();
    let root = f.tmp.path().join("moved/app");
    let moved = plan(&root);
    assert_eq!(moved["plan_digest"], before["plan_digest"]);
    assert_eq!(approval(&moved), approval(&before));
    assert_eq!(run(&root, &["check", "--expect-plan", approval(&before)]).code, 0);

    let source = root.with_file_name("local").join("src/local.mkt");
    fs::write(&source, "this is not Makoto\n").unwrap();
    assert_ne!(plan(&root)["plan_digest"], moved["plan_digest"]);
    assert_ne!(run(&root, &["check"]).code, 0);
    fs::write(&source, "").unwrap();

    let parsed: toml::Table = toml::from_str(&lock).unwrap();
    let index = parsed["registry"]["index_digest"].as_str().unwrap();
    let changed = format!("sha256:{}", "a".repeat(64));
    fs::write(root.join(LOCK), lock.replace(index, &changed)).unwrap();
    let new = plan(&root);
    assert_ne!(new["plan_digest"], moved["plan_digest"]);
    refused(
        run(&root, &["check", "--expect-plan", approval(&before)]),
        &["K0007"],
    );
}

#[test]
fn every_entry_point_checks_the_second_editable_manifests_decoded_requests() {
    let f = Fixture::new("editable-drift");
    f.selected();
    let lock = f.lock();
    let manifest = f.local.join("Kamotsu.toml");
    common::edit(
        &manifest,
        LEAF,
        "leaf = { version = \"^1\", registry = \"example\" } # reviewed\n",
    );
    succeeds(run(&f.root, &["check"]));
    common::edit(&manifest, "\"^1\"", "\"~1.0\"");
    let index = f.index.to_str().unwrap();
    for args in [
        vec!["plan"],
        vec!["why", "leaf"],
        vec!["check"],
        vec!["build"],
        vec!["test"],
        vec!["run"],
        vec!["prove"],
        vec!["generate"],
        vec!["generate", "--inputs-digest"],
        vec!["audit"],
        vec!["audit", "--index", index],
        vec!["lint"],
        vec!["explain", "anything"],
        vec!["proof-coverage"],
        vec!["fetch"],
        vec!["fetch", "--index", index],
    ] {
        refused(
            run(&f.root, &args),
            &[
                "local/Kamotsu.toml",
                "leaf",
                "^1",
                "~1.0",
                "update --index FILE --preview",
            ],
        );
    }
    let changed = fs::read_to_string(&manifest)
        .unwrap()
        .replace("leaf =", "new_leaf =");
    fs::write(&manifest, changed).unwrap();
    refused(
        run(&f.root, &["plan"]),
        &["leaf", "new_leaf", "^1", "~1.0", "update"],
    );
    assert_eq!(f.lock(), lock);
}

#[test]
fn fetch_replays_the_held_selection_and_checks_continuity_and_explicit_pins() {
    let f = Fixture::new("editable-replay");
    let leaf = f.selected();
    let lock = f.lock();
    let previous = f.repos.join("reviewed.toml");
    fs::copy(&f.index, &previous).unwrap();
    let next = publish(&f.repos, "leaf", "1.1.0", "leaf", "");
    let digest = f.index(&[leaf.clone(), next]);
    fs::remove_dir_all(f.root.join("objects").join(&leaf.sha256)).unwrap();
    ok(
        f.fetch(
            &digest,
            &[
                "--previous-index",
                previous.to_str().unwrap(),
                "--pin",
                "leaf=1.0.0",
            ],
        ),
        "fetch",
    );
    assert_eq!(f.lock(), lock);
    succeeds(run(&f.root, &["check"]));
    refused(f.fetch(&digest, &["--pin", "leaf=1.1.0"]), &["leaf", "1.1.0"]);
    refused(
        f.fetch(&digest, &["--previous-index", f.index.to_str().unwrap()]),
        &["expected sha256:", "found sha256:"],
    );
    assert_eq!(f.lock(), lock);
}

#[test]
fn loading_rehashes_every_tracked_file_and_its_git_mode() {
    let f = Fixture::new("editable-tracked");
    let leaf = f.selected();
    let readme = f.root.join("objects").join(&leaf.sha256).join("README");
    let bytes = fs::read(&readme).unwrap();
    fs::write(&readme, "different documentation\n").unwrap();
    refused(run(&f.root, &["plan"]), &["leaf", "SHA-256"]);
    fs::write(&readme, bytes).unwrap();
    fs::set_permissions(&readme, fs::Permissions::from_mode(0o755)).unwrap();
    refused(run(&f.root, &["check"]), &["leaf", "SHA-256"]);
}

#[test]
fn replay_compares_pinned_manifests_and_refuses_unreachable_names() {
    let f = Fixture::new("editable-forgery");
    let leaf = f.selected();
    let lock = f.lock();
    let forged = [
        (
            lock.replace("[edges.leaf]", "[edges.leaf]\nleaf = \"../leaf\""),
            "leaf",
        ),
        (lock.replace("leaf = \"1.0.0\"", "leaf = \"1.0.1\""), "1.0."),
        (
            lock.replace(
                "[edges.app]",
                &format!("[packages.zzz]\n{}\n[edges.app]", leaf.fields()),
            )
            .replace("[registry]", "[edges.zzz]\n\n[registry]")
            .replace("leaf = \"1.0.0\"", "leaf = \"1.0.0\"\nzzz = \"1.0.0\""),
            "unreachable",
        ),
        (
            lock.replace("\"local\"]", "\"local\", \"zzz\"]")
                .replace("[registry]", "[edges.zzz]\n\n[registry]"),
            "reachable",
        ),
    ];
    for (forgery, reason) in forged {
        assert_ne!(forgery, lock);
        fs::write(f.root.join(LOCK), &forgery).unwrap();
        let result = run(&f.root, &["plan"]);
        assert!(
            !result.summary().contains("not canonical"),
            "fixture must be canonical: {forgery:?}"
        );
        refused(result, &[reason]);
    }
}

#[test]
fn format_three_requires_complete_disjoint_node_and_version_tables() {
    let f = Fixture::new("editable-structure");
    f.selected();
    let lock = f.lock();
    let names = r#"editable = ["app", "local"]"#;
    for (from, to, expected) in [
        (names, "editable = []", "editable"),
        (names, r#"editable = ["local"]"#, "root"),
        (names, r#"editable = ["local", "app"]"#, "editable"),
        (names, r#"editable = ["app", "local", "local"]"#, "editable"),
        (names, r#"editable = ["app", "leaf", "local"]"#, "editable"),
        ("[edges.leaf]\n", "", "edge table"),
        ("leaf = \"1.0.0\"", "leaf = \"2.0.0\"", "^1"),
        ("leaf = \"1.0.0\"", "unknown = \"1.0.0\"", "version"),
        ("registry = \"example\"", "registry = \"other\"", "other"),
        (
            "[edges.leaf]",
            "[edges.leaf]\nlocal = \"../local\"",
            "leaf -> local",
        ),
        ("local = \"../local\"", "leaf = \"../leaf\"", "app -> leaf"),
    ] {
        assert!(lock.contains(from), "missing {from:?} in {lock}");
        fs::write(f.root.join(LOCK), lock.replace(from, to)).unwrap();
        refused(run(&f.root, &["plan"]), &[expected]);
    }
}

#[test]
fn editable_and_registry_names_and_registries_must_agree_on_all_routes() {
    let f = Fixture::new("editable-conflicts");
    let local = publish(&f.repos, "local", "1.0.0", "other", "");
    let parent = publish(
        &f.repos,
        "parent",
        "1.0.0",
        "parent",
        "local = {registry = 'example', version = '^1'}\n",
    );
    editable(
        &f.root,
        "app",
        &format!("{LOCAL}parent = {{registry = 'example', version = '*'}}\n"),
    );
    editable(&f.local, "local", "");
    let digest = f.index(&[parent, local]);
    refused(
        f.fetch(&digest, &[]),
        &[
            "app -> local",
            "app -> parent@1.0.0 -> local",
            "app/Kamotsu.toml",
            "parent/Kamotsu.toml",
            "dependencies.local",
            "../local",
            "^1",
        ],
    );
    assert!(!f.root.join(LOCK).exists());

    editable(&f.root, "app", &format!("{LOCAL}{LEAF}"));
    editable(&f.local, "local", "leaf = {registry = 'other', version = '~2'}\n");
    refused(
        f.fetch(&digest, &[]),
        &[
            "app -> leaf",
            "app -> local -> leaf",
            "app/Kamotsu.toml:",
            "local/Kamotsu.toml:",
            "dependencies.leaf",
            "example",
            "other",
            "^1",
            "~2",
        ],
    );
}

#[test]
fn a_path_only_graph_needs_no_source_lock_and_nested_locks_supply_no_selection() {
    let f = Fixture::new("editable-no-selection");
    let leaf = publish(&f.repos, "leaf", "1.0.0", "leaf", "");
    let digest = f.index(&[leaf]);
    let index = f.index.to_str().unwrap();
    ok(
        run(&f.local, &["fetch", "--index", index, "--expect-index", &digest]),
        "fetch",
    );
    refused(
        run(&f.root, &["plan"]),
        &[
            "local/Kamotsu.toml",
            f.root.to_str().unwrap(),
            "fetch --index",
            "--expect-index",
        ],
    );
    editable(&f.local, "local", "");
    succeeds(run(&f.root, &["check"]));
    refused(f.fetch(&digest, &[]), &["lock"]);
    assert!(!f.root.join(LOCK).exists());
}

#[test]
fn fixed_module_ownership_bypasses_only_an_authenticated_newest_candidate() {
    let f = Fixture::new("editable-candidates");
    let old = publish(&f.repos, "leaf", "1.0.0", "leaf", "");
    let newest = publish(&f.repos, "leaf", "1.1.0", "local", "");
    for (mut record, failure) in [(newest.clone(), "must be acquired"), (newest.clone(), "SHA-256")] {
        if failure == "SHA-256" {
            record.sha256 = "0".repeat(64);
        } else {
            record.revision = "0".repeat(40);
        }
        let digest = f.index(&[old.clone(), record]);
        refused(f.fetch(&digest, &[]), &["leaf@1.1.0", failure]);
        assert!(!f.root.join(LOCK).exists());
    }
    let digest = f.index(&[newest, old]);
    for binary in [false, true] {
        if binary {
            fs::remove_file(f.root.join(LOCK)).unwrap();
            fs::remove_file(f.root.join("src/app.mkt")).unwrap();
            fs::write(f.root.join("src/local.mkt"), "").unwrap();
            fs::write(f.root.join("src/main.mkt"), "mod local;\nfn main() {}\n").unwrap();
            fs::write(
                f.root.join("Kamotsu.toml"),
                manifest("app", "1.0.0", "app", LEAF).replace("[library]\nmodules = ['app']\n", ""),
            )
            .unwrap();
        }
        let result = ok(f.fetch(&digest, &[]), "fetch");
        assert_eq!(result["registry"]["versions"]["leaf"], "1.0.0");
        let bypass = &result["bypassed"][0];
        assert_eq!(bypass["name"], "leaf");
        assert_eq!(bypass["version"], "1.1.0");
        assert!(bypass["reason"].as_str().unwrap().contains("local"), "{bypass}");
    }
}

/// R14 applies to a strict package wherever it is compiled. A consumer cannot edit the
/// manifest of a pinned object, so the remedy it is given is a release of that package.
#[test]
fn a_finding_in_a_pinned_package_names_a_release_as_the_remedy() {
    let f = Fixture::new("pinned-strict");
    publish(&f.repos, "base", "1.0.0", "base", "");
    let base = amend(&f.repos, "base", "1.0.0", |dir| {
        fs::write(dir.join("src/base.mkt"), "pub struct S { pub v: u8 }\n").unwrap();
    });
    publish(&f.repos, "leaf", "1.0.0", "leaf", "base = {registry = 'example', version = '^1'}\n");
    let leaf = amend(&f.repos, "leaf", "1.0.0", |dir| {
        let manifest = fs::read_to_string(dir.join("Kamotsu.toml")).unwrap();
        let strict = manifest.replace("edition = '2027'\n", "edition = '2027'\nstrict_dependencies = true\n");
        assert_ne!(strict, manifest);
        fs::write(dir.join("Kamotsu.toml"), strict).unwrap();
        fs::write(dir.join("src/leaf.mkt"), "pub struct T { pub s: base::S }\n").unwrap();
    });
    let digest = f.index(&[base, leaf.clone()]);
    ok(f.fetch(&digest, &[]), "fetch");

    let result = run(&f.root, &["check"]);
    assert_eq!(result.code, 1, "{}", result.summary());
    assert_eq!(result.errors(), ["K0009"], "{}", result.summary());
    let finding = result.messages.iter().find(|m| m["code"] == "K0009").unwrap();
    assert_eq!(finding["location"]["file"], "dependencies/leaf/src/leaf.mkt");
    let message = finding["message"].as_str().unwrap();
    let pinned = format!("objects/{}/Kamotsu.toml", leaf.sha256);
    assert!(
        message.contains("declare `base` with `visibility = \"public\"` in [dependencies] of a release of `leaf`")
            && message.contains(&pinned)
            && message.contains("cannot be edited in place"),
        "{message}"
    );
    assert!(result.record("witness-cache").is_none(), "{}", result.summary());
}

#[test]
fn only_a_root_range_or_exact_pin_binds_a_registry_sibling_path() {
    let f = Fixture::new("editable-bindings");
    let parent = publish(&f.repos, "parent", "1.0.0", "parent", "leaf = {path='../leaf'}\n");
    let leaf = publish(&f.repos, "leaf", "1.0.0", "leaf", "");
    let parent_req = "parent = {registry='example', version='*'}\n";
    editable(&f.root, "app", &format!("{LOCAL}{parent_req}"));
    let digest = f.index(&[parent, leaf]);
    for deps in ["", LEAF] {
        editable(&f.local, "local", deps);
        refused(f.fetch(&digest, &[]), &["leaf", "parent", "--pin"]);
    }
    ok(f.fetch(&digest, &["--pin", "leaf=1.0.0"]), "fetch");
    succeeds(run(&f.root, &["check"]));
    fs::remove_file(f.root.join(LOCK)).unwrap();
    editable(&f.root, "app", &format!("{LOCAL}{parent_req}{LEAF}"));
    ok(f.fetch(&digest, &[]), "fetch");
    succeeds(run(&f.root, &["check"]));
}

#[test]
fn replacements_follow_their_own_declarations_and_match_every_incoming_request() {
    let f = Fixture::new("editable-replace");
    let parent_req = "parent = {registry = 'example', version = '~1.0.0'}\n";
    let second_req = "parent = {registry = 'example', version = '^1'}\n";
    let utility = f.local.with_file_name("utility");
    editable(&utility, "utility", "");
    editable(
        &f.root,
        "app",
        &format!("{LOCAL}{parent_req}utility = {{path='../utility'}}\n"),
    );
    editable(&f.local, "local", second_req);
    let parent = publish(&f.repos, "parent", "1.0.0", "parent", LEAF);
    let leaf = publish(&f.repos, "leaf", "1.0.0", "leaf", "");
    let digest = f.index(&[parent, leaf]);
    ok(f.fetch(&digest, &[]), "fetch");
    let lock = f.lock();
    let base = plan(&f.root);
    fs::rename(&f.repos, f.tmp.path().join("hidden")).unwrap();

    let alt = f.root.with_file_name("parent-fix");
    let leaf_fix = f.root.with_file_name("leaf-fix");
    editable(&alt, "parent", "");
    editable(&leaf_fix, "leaf", "");
    let replace = "parent=../parent-fix";
    let replaced = |deps: &str| {
        editable(&alt, "parent", deps);
        run(&f.root, &["plan", "--replace", replace])
    };
    let pruned = ok(replaced(""), "plan");
    assert_ne!(pruned["plan_digest"], base["plan_digest"]);
    assert!(!pruned["packages"]
        .as_array()
        .unwrap()
        .iter()
        .any(|p| p["name"] == "leaf"));
    assert_eq!(
        pruned["replacements"][0]["declarations"]
            .as_array()
            .unwrap()
            .len(),
        2
    );
    refused(
        run(
            &f.root,
            &["plan", "--replace", replace, "--replace", "leaf=../leaf-fix"],
        ),
        &["unused", "leaf"],
    );

    for deps in [
        LEAF,
        "leaf = {path = '../leaf'}\n",
        "utility = {path = '../utility'}\n",
    ] {
        ok(replaced(deps), "plan");
        succeeds(run(&f.root, &["check", "--replace", replace]));
    }
    editable(&alt, "parent", LEAF);
    let both = ok(
        run(
            &f.root,
            &["plan", "--replace", replace, "--replace", "leaf=../leaf-fix"],
        ),
        "plan",
    );
    assert_eq!(both["replacements"].as_array().unwrap().len(), 2);
    for (deps, field) in [
        ("leaf = {registry = 'other', version = '^1'}\n", "leaf"),
        ("leaf = {registry = 'example', version = '~1'}\n", "leaf"),
        ("unknown = {registry = 'example', version = '^1'}\n", "unknown"),
        ("leaf = {path = '../wrong'}\n", "leaf"),
        ("utility = {path = '../local'}\n", "utility"),
    ] {
        refused(replaced(deps), &["Kamotsu.toml", field]);
    }
    editable(&alt, "parent", "");
    common::edit(&alt.join("Kamotsu.toml"), "'1.0.0'", "'1.1.0'");
    refused(
        run(&f.root, &["plan", "--replace", replace]),
        &["parent", "~1.0.0", "1.1.0"],
    );
    for mut args in [
        vec!["build", "--release", "--unreviewed"],
        vec!["prove"],
        vec!["fetch"],
        vec!["update", "leaf", "--preview"],
        vec!["bundle", "export", "out"],
        vec!["plan", "--workspace"],
    ] {
        args.extend(["--replace", replace]);
        refused(run(&f.root, &args), &["--replace"]);
    }
    assert_eq!(f.lock(), lock);
}

#[test]
fn editable_roots_and_portable_bundles_have_distinct_boundaries() {
    let f = Fixture::new("editable-boundaries");
    f.selected();
    let bundle = f.root.with_file_name("portable");
    let bundle_path = bundle.to_str().unwrap();
    refused(run(&f.root, &["bundle", "export", bundle_path]), &["editable"]);
    assert!(!bundle.exists());
    // A general-purpose graph loader would accept this bundle and open ../local.
    common::copy_dir(&f.root, &bundle);
    succeeds(run(&bundle, &["check"]));
    refused(run(&f.root, &["bundle", "verify", bundle_path]), &["editable"]);
    succeeds(run(&f.root, &["build", "--release", "--unreviewed"]));
    refused(
        run(
            &f.root,
            &[
                "update",
                "leaf",
                "--catalog",
                f.index.to_str().unwrap(),
                "--preview",
            ],
        ),
        &["editable", "update", "--index"],
    );
    fs::remove_file(f.root.join("Kamotsu.toml")).unwrap();
    refused(run(&f.root, &["plan"]), &["Kamotsu.toml"]);
    editable(&f.root, "different", LOCAL);
    refused(run(&f.root, &["plan"]), &["app", "different"]);
}

#[test]
fn formats_one_and_two_keep_their_original_lock_bytes_and_digest() {
    let f = Fixture::new("editable-old-formats");
    let leaf = publish(&f.repos, "leaf", "1.0.0", "leaf", "");
    let digest = f.index(std::slice::from_ref(&leaf));
    let catalog = f.repos.join("catalog.toml");
    fs::write(&catalog, format!("[libraries.leaf]\n{}", leaf.fields())).unwrap();
    for format in [1, 2] {
        let pinned = f.tmp.path().join(format!("control-{format}"));
        fs::create_dir(&pinned).unwrap();
        let (args, selection) = if format == 1 {
            (
                vec!["fetch", "--catalog", catalog.to_str().unwrap(), "--root", "leaf"],
                String::new(),
            )
        } else {
            (vec!["fetch", "--index", f.index.to_str().unwrap(), "--expect-index", &digest, "--root", "leaf", "--version", "^1"],
             format!("\n[registry]\nname = \"example\"\nindex_digest = \"{digest}\"\nroot_requirement = \"^1\"\n\n[registry.versions]\nleaf = \"1.0.0\"\n"))
        };
        let frozen = format!(
            "format = {format}\nroot = \"leaf\"\n\n[packages.leaf]\n{}\n[edges.leaf]\n{selection}",
            leaf.fields()
        );
        let expected = makoto_base::digest(makoto_base::DigestKind::Source, frozen.as_bytes()).to_string();
        let result = ok(run(&pinned, &args), "fetch");
        assert_eq!(fs::read_to_string(pinned.join(LOCK)).unwrap(), frozen);
        assert_eq!(result["source_lock"], expected);
        assert_eq!(ok(run(&pinned, &["fetch"]), "fetch")["source_lock"], expected);
        fs::write(pinned.join("Kamotsu.toml"), manifest("leaf", "1.0.0", "leaf", "")).unwrap();
        refused(run(&pinned, &["plan"]), &["ambiguous", "Kamotsu.toml", LOCK]);
    }
}

#[test]
fn the_object_store_must_be_an_ordinary_directory_before_acquisition() {
    let f = Fixture::new("editable-ordinary-store");
    let leaf = publish(&f.repos, "leaf", "1.0.0", "leaf", "");
    let digest = f.index(&[leaf]);
    let outside = f.tmp.path().join("outside");
    fs::create_dir(&outside).unwrap();
    symlink(&outside, f.root.join("objects")).unwrap();
    refused(f.fetch(&digest, &[]), &["objects"]);
    assert_eq!(fs::read_dir(outside).unwrap().count(), 0);
    assert!(!f.root.join(LOCK).exists());
}

#[test]
fn reserved_control_paths_cannot_supply_editable_nodes_or_replacements() {
    let f = Fixture::new("editable-reserved-path");
    let leaf = f.selected();
    let object = f.root.join("objects").join(&leaf.sha256);
    symlink(&object, f.root.join("alias")).unwrap();
    refused(run(&f.root, &["plan", "--replace", "leaf=alias"]), &["objects"]);
    fs::remove_file(f.root.join(LOCK)).unwrap();
    editable(
        &f.root,
        "app",
        &format!("{LOCAL}leaf = {{path='src/../alias'}}\n"),
    );
    let digest = f.index(&[leaf]);
    refused(f.fetch(&digest, &[]), &["objects"]);
    assert!(!f.root.join(LOCK).exists());
}

const PROBE: &[u8] = include_bytes!("fixtures/generator/copy.wasm");

fn declare_generator(f: &Fixture, tool: &str, input: &str) {
    let bytes = fs::read(f.root.join(input)).unwrap();
    let mut hash = Sha256::new();
    hash.update(b"kamotsu.generator.inputs.v1\0");
    hash.update(input);
    hash.update([0]);
    hash.update(Sha256::digest(bytes));
    let recipe = format!("[generator]\ntool = '{tool}'\ntool_sha256 = '{:x}'\ninputs = ['{input}']\ninputs_sha256 = '{:x}'\noutputs = ['src/out.mkt']\n",
        Sha256::digest(fs::read(f.root.join(tool)).unwrap()), hash.finalize());
    fs::write(
        f.root.join("Kamotsu.toml"),
        format!("{}{recipe}", manifest("app", "1.0.0", "out", LOCAL)),
    )
    .unwrap();
}

#[test]
fn editable_generators_run_with_their_own_inputs_and_refuse_control_files() {
    let f = Fixture::new("editable-generator");
    let leaf = publish(&f.repos, "leaf", "1.0.0", "leaf", "");
    let digest = f.index(std::slice::from_ref(&leaf));
    fs::remove_dir_all(f.root.join("src")).unwrap();
    fs::write(f.root.join("copy.wasm"), PROBE).unwrap();
    fs::write(f.root.join("input.txt"), "// fresh generated source\n").unwrap();
    declare_generator(&f, "copy.wasm", "input.txt");
    let script = f.root.join("proofs/undeclared/thing.proof");
    fs::create_dir_all(script.parent().unwrap()).unwrap();
    fs::write(&script, "ukehi_auto\n").unwrap();
    refused(
        f.fetch(&digest, &[]),
        &["does not declare module `undeclared`", "proofs/undeclared/thing.proof"],
    );
    assert!(!f.root.join(LOCK).exists());
    fs::remove_file(script).unwrap();
    ok(f.fetch(&digest, &[]), "fetch");
    ok(run(&f.root, &["fetch"]), "fetch");
    assert!(!f.root.join("src").exists());
    refused(run(&f.root, &["plan"]), &["src"]);
    refused(run(&f.root, &["check"]), &["src"]);
    ok(run(&f.root, &["generate", "--inputs-digest"]), "generator-inputs");
    ok(run(&f.root, &["generate"]), "generator");
    assert_eq!(
        fs::read(f.root.join("src/out.mkt")).unwrap(),
        fs::read(f.root.join("input.txt")).unwrap()
    );
    succeeds(run(&f.root, &["check"]));

    let manifest = f.root.join("Kamotsu.toml");
    common::edit(&manifest, "['out']", "['out', 'absent']");
    for args in [vec!["plan"], vec!["check"], vec!["fetch"]] {
        refused(run(&f.root, &args), &["src/absent.mkt"]);
    }

    let file = format!("objects/{}/README", leaf.sha256);
    for input in [LOCK, file.as_str()] {
        declare_generator(&f, "copy.wasm", input);
        refused(run(&f.root, &["generate", "--inputs-digest"]), &[input]);
    }
    declare_generator(&f, &file, "input.txt");
    refused(run(&f.root, &["plan"]), &[&file]);
    symlink(f.root.join(LOCK), f.root.join("source.txt")).unwrap();
    declare_generator(&f, "copy.wasm", "source.txt");
    refused(run(&f.root, &["generate", "--inputs-digest"]), &["source.txt"]);
}

#[test]
fn a_binarys_declared_generator_output_owns_its_module_before_first_generation() {
    let f = Fixture::new("editable-generated-owner");
    let old = publish(&f.repos, "leaf", "1.0.0", "leaf", "");
    let new = publish(&f.repos, "leaf", "1.1.0", "out", "");
    let digest = f.index(&[old, new]);
    fs::remove_file(f.root.join("src/app.mkt")).unwrap();
    fs::write(f.root.join("src/main.mkt"), "mod out;\nfn main() {}\n").unwrap();
    fs::write(f.root.join("copy.wasm"), PROBE).unwrap();
    fs::write(f.root.join("input.txt"), "// generated module\n").unwrap();
    declare_generator(&f, "copy.wasm", "input.txt");
    common::edit(&f.root.join("Kamotsu.toml"), "[library]\nmodules = ['out']\n", "");
    let result = ok(f.fetch(&digest, &[]), "fetch");
    assert_eq!(result["registry"]["versions"]["leaf"], "1.0.0");
    assert_eq!(result["bypassed"][0]["version"], "1.1.0");
    assert!(result["bypassed"][0]["reason"].as_str().unwrap().contains("out"));
    ok(run(&f.root, &["generate"]), "generator");
    succeeds(run(&f.root, &["check"]));
}

#[test]
fn lean_qualifications_never_pass_without_their_prerequisite() {
    common::assert_lean_qualifications(&["prove_refreshes_only_the_editable_roots_script_headers"]);
}

#[test]
#[ignore = "requires the pinned Lean 4.30.0; run with `-- --ignored`"]
fn prove_refreshes_only_the_editable_roots_script_headers() {
    common::require_lean();
    let f = Fixture::new("editable-proof-headers");
    let transfer = common::transfer();
    fs::remove_file(f.root.join("src/app.mkt")).unwrap();
    common::copy_package(&transfer, &f.root);
    let root_manifest = f.root.join("Kamotsu.toml");
    let text = fs::read_to_string(&root_manifest).unwrap();
    fs::write(root_manifest, format!("{text}\n[dependencies]\n{LOCAL}")).unwrap();
    common::edit(
        &f.root.join("Kamotsu.toml"),
        "[toolchain]\n",
        "[toolchain]\nproof_profile = \"saniwa/0.1\"\n",
    );
    fs::remove_file(f.local.join("src/local.mkt")).unwrap();
    fs::write(f.local.join("Kamotsu.toml"), manifest("local", "1.0.0", "bank", LEAF)).unwrap();
    for file in ["bank.mkt", "bank.spec.mkt"] {
        fs::rename(f.root.join("src").join(file), f.local.join("src").join(file)).unwrap();
    }
    f.selected();

    let pkg = kamotsu::load(&f.root).unwrap();
    let goals = kamotsu::prove::generate(&pkg).unwrap();
    let original = kamotsu::prove::generate(&kamotsu::load(&transfer).unwrap()).unwrap();
    assert_eq!(goals.bundle.definitions_digest, original.bundle.definitions_digest);
    assert_eq!(goals.bundle.goal_digests(), original.bundle.goal_digests());

    let stale = makoto_base::digest(makoto_base::DigestKind::Goal, b"old proposition");
    let mut scripts = Vec::new();
    for (module, name, dir) in [("main", "main", &f.root), ("bank", "transfer", &f.local)] {
        let item = format!("{module}::{name}");
        let goal = goals.obligations.list.iter().find(|g| g.item == item).unwrap();
        let current = goals.bundle.goal(&goal.id).unwrap().digest;
        let script = ukehi::default_script(pkg.program(), goal);
        let header = |digest| format!("-- @goal {} {digest}\n{script}\n", goal.id);
        let path = dir.join(format!("proofs/{module}/{name}.proof"));
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(&path, header(stale)).unwrap();
        scripts.push((path, header(if dir == &f.root { current } else { stale })));
    }
    fs::create_dir_all(f.root.join("proofs/bank")).unwrap();
    let result = common::kamotsu(&f.root, &["prove"]);
    assert_eq!(result.code, 0, "{}", result.summary());
    assert_eq!(result.messages_of("K0204").len(), 2, "{}", result.summary());
    for (path, expected) in scripts {
        assert_eq!(fs::read_to_string(path).unwrap(), expected);
    }
    assert!(!f.root.join("proofs/bank/transfer.proof").exists());
}
