//! `update` reconciles an editable root's format 3 lock with the manifests on disk. It
//! moves the named packages and the pins that an editable declaration no longer admits,
//! holds every other reached pin, and stays in the lock's registry.
mod common;

use common::{kamotsu_without_lean as run, Dir, Run};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

const LOCK: &str = "Kamotsu.sources.lock";

fn manifest(name: &str, version: &str, module: &str, deps: &str) -> String {
    format!(
        "[package]\nname = '{name}'\nversion = '{version}'\nedition = '2027'\n\
             [toolchain]\nmakoto = '0.1.0'\nproof_profile = 'makoto-linear/3'\n\
             [library]\nmodules = ['{module}']\n[dependencies]\n{deps}"
    )
}

/// A registry request on line `11 + n` of a manifest written by [`editable`], where `n`
/// counts the requests before it.
fn range(name: &str, version: &str) -> String {
    format!("{name} = {{registry = 'example', version = '{version}'}}\n")
}

fn path(name: &str, dir: &str) -> String {
    format!("{name} = {{path = '{dir}'}}\n")
}

fn editable(dir: &Path, name: &str, deps: &str) {
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::write(
        dir.join("Kamotsu.toml"),
        manifest(name, "1.0.0", name, deps),
    )
    .unwrap();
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
    String::from_utf8(output.stdout)
        .unwrap()
        .trim_end()
        .to_owned()
}

#[derive(Clone)]
struct Record {
    name: String,
    version: String,
    revision: String,
    sha256: String,
    yanked: bool,
}

/// Commit a release to the package's Git checkout and return its index record.
fn publish(repos: &Path, name: &str, version: &str, deps: &str) -> Record {
    let dir = repos.join(name);
    if dir.exists() {
        fs::remove_dir_all(dir.join("src")).unwrap();
    } else {
        fs::create_dir_all(&dir).unwrap();
        git(&dir, &["init", "--quiet", "--object-format=sha1"]);
        let origin = format!("https://github.com/example/{name}.git");
        git(&dir, &["remote", "add", "origin", &origin]);
    }
    fs::create_dir(dir.join("src")).unwrap();
    fs::write(
        dir.join("Kamotsu.toml"),
        manifest(name, version, name, deps),
    )
    .unwrap();
    fs::write(dir.join(format!("src/{name}.mkt")), "").unwrap();
    fs::write(dir.join("README"), format!("{name} {version}\n")).unwrap();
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
    Record {
        name: name.into(),
        version: version.into(),
        sha256: format!("{:x}", hash.finalize()),
        revision: git(&dir, &["rev-parse", "HEAD"]),
        yanked: false,
    }
}

/// One registry of Git checkouts and its index file, shared by the projects of a test.
struct Registry {
    tmp: Dir,
    repos: PathBuf,
    index: PathBuf,
}

/// An editable root `app` with a second editable package `local` beside it.
struct Project {
    root: PathBuf,
    local: PathBuf,
}

impl Registry {
    fn new(label: &str) -> Self {
        let tmp = Dir::new(label);
        let repos = tmp.path().join("registry");
        fs::create_dir(&repos).unwrap();
        Self {
            index: repos.join("index.toml"),
            tmp,
            repos,
        }
    }

    fn publish(&self, name: &str, version: &str, deps: &str) -> Record {
        publish(&self.repos, name, version, deps)
    }

    /// Write the records in the given or the reverse order and return the digest.
    fn write(&self, records: &[Record], reverse: bool) -> String {
        let mut text = "format = 1\nregistry = 'example'\n".to_owned();
        let mut ordered = records.to_vec();
        if reverse {
            ordered.reverse();
        }
        for r in ordered {
            text.push_str(&format!(
                "[[packages]]\nname = '{}'\nversion = '{}'\nurl = \"https://github.com/example/{}.git\"\nrevision = \"{}\"\nsha256 = \"{}\"\n",
                r.name, r.version, r.name, r.revision, r.sha256
            ));
            if r.yanked {
                text.push_str("yanked = true\n");
            }
        }
        fs::write(&self.index, text).unwrap();
        self.digest(&self.index)
    }

    fn digest(&self, index: &Path) -> String {
        ok(
            run(
                &self.repos,
                &["registry", "digest", index.to_str().unwrap()],
            ),
            "registry-index",
        )["index_digest"]
            .as_str()
            .unwrap()
            .to_owned()
    }

    fn project(&self, label: &str, app: &str, local: &str) -> Project {
        let root = self.tmp.path().join(label).join("app");
        let local_dir = root.with_file_name("local");
        editable(&root, "app", app);
        editable(&local_dir, "local", local);
        Project {
            root,
            local: local_dir,
        }
    }
}

impl Project {
    fn fetch(&self, registry: &Registry, extra: &[&str]) -> Value {
        let digest = registry.digest(&registry.index);
        let mut args = vec![
            "fetch",
            "--index",
            registry.index.to_str().unwrap(),
            "--expect-index",
            &digest,
        ];
        args.extend_from_slice(extra);
        ok(run(&self.root, &args), "fetch")
    }

    /// `update NAMES... --index INDEX --expect-index DIGEST EXTRA...`
    fn update(&self, registry: &Registry, names: &[&str], extra: &[&str]) -> Run {
        let digest = registry.digest(&registry.index);
        let mut args = vec!["update"];
        args.extend_from_slice(names);
        args.extend([
            "--index",
            registry.index.to_str().unwrap(),
            "--expect-index",
            &digest,
        ]);
        args.extend_from_slice(extra);
        run(&self.root, &args)
    }

    fn preview(&self, registry: &Registry, names: &[&str], extra: &[&str]) -> Value {
        let extra = [&["--preview"][..], extra].concat();
        ok(self.update(registry, names, &extra), "update")
    }

    /// Preview, then apply the reviewed digest with the same arguments.
    fn reconcile(&self, registry: &Registry, names: &[&str], extra: &[&str]) -> Value {
        let preview = self.preview(registry, names, extra);
        let id = preview["proposal_digest"].as_str().unwrap();
        let apply = [&["--apply", id][..], extra].concat();
        let applied = ok(self.update(registry, names, &apply), "update");
        assert_eq!(applied["applied"], true);
        assert_eq!(applied["proposal_digest"], preview["proposal_digest"]);
        preview
    }

    fn lock(&self) -> String {
        fs::read_to_string(self.root.join(LOCK)).unwrap()
    }

    fn manifest(&self) -> PathBuf {
        self.root.join("Kamotsu.toml")
    }

    fn human(&self, args: &[&str]) -> String {
        let output = Command::new(env!("CARGO_BIN_EXE_kamotsu"))
            .current_dir(&self.root)
            .env("KAMOTSU_EVIDENCE_CACHE", "off")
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

/// A refusal that names every expected fragment and produces no proposal.
fn refused(result: Run, expected: &[&str]) -> String {
    let message = format!("{}\n{}", result.summary(), result.stderr);
    assert_ne!(result.code, 0, "{message}");
    assert!(result.record("update").is_none(), "{message}");
    for s in expected {
        assert!(message.contains(s), "missing {s:?} in {message}");
    }
    message
}

fn request(version: &str) -> Value {
    json!({"registry":"example", "version":version})
}

/// The names in the object store.
fn objects(project: &Project) -> Vec<String> {
    let mut names: Vec<_> = fs::read_dir(project.root.join("objects"))
        .unwrap()
        .map(|e| e.unwrap().file_name().into_string().unwrap())
        .collect();
    names.sort();
    names
}

#[test]
fn a_root_range_that_excludes_a_held_pin_moves_only_that_pin() {
    let registry = Registry::new("editable-update-forced");
    let first = vec![
        registry.publish("a", "1.0.0", ""),
        registry.publish("c", "1.0.0", ""),
    ];
    // The held release of c stays even though the supplied index yanks it.
    let mut all = first.clone();
    all[1].yanked = true;
    all.extend([
        registry.publish("a", "2.0.0", ""),
        registry.publish("c", "1.1.0", ""),
    ]);
    let mut proposals = Vec::new();
    for reverse in [false, true] {
        registry.write(&first, reverse);
        let project = registry.project(
            &format!("order-{reverse}"),
            &format!("{}{}", range("a", "^1"), path("local", "../local")),
            &range("c", "^1"),
        );
        let fetched = project.fetch(&registry, &[]);
        let starting = project.lock();
        registry.write(&all, reverse);
        common::edit(&project.manifest(), "'^1'", "'^2'");
        let index = registry.index.to_str().unwrap();
        for args in [
            vec!["plan"],
            vec!["check"],
            vec!["why", "c"],
            vec!["fetch"],
            vec!["fetch", "--index", index],
        ] {
            refused(
                run(&project.root, &args),
                &[
                    "app/Kamotsu.toml",
                    "^1",
                    "^2",
                    "update --index FILE --preview",
                ],
            );
        }
        let review = project.preview(&registry, &[], &[]);
        assert_eq!(review["packages"], json!([]));
        assert_eq!(review["targets"], json!([]));
        let forced = review["forced"].as_array().unwrap();
        assert_eq!(forced.len(), 1, "{review}");
        assert_eq!(forced[0]["package"], "a");
        assert_eq!(forced[0]["outcome"], "moved");
        assert_eq!(forced[0]["old"]["version"], "1.0.0");
        assert_eq!(forced[0]["new"]["version"], "2.0.0");
        assert_eq!(forced[0]["old"]["pin"], fetched["packages"]["a"]);
        let cause = json!({
            "package":"app", "manifest":"Kamotsu.toml", "line":11, "column":1,
            "old":request("^1"), "new":request("^2"),
        });
        assert_eq!(forced[0]["causes"], json!([cause]));
        assert_eq!(
            review["declarations"],
            json!({"requests":[{
                "package":"app", "manifest":"Kamotsu.toml", "dependency":"a",
                "line":11, "column":1, "old":request("^1"), "new":request("^2"),
            }], "added":[], "removed":[]})
        );
        assert_eq!(
            review["versions"],
            json!([{"package":"a","old":"1.0.0","new":"2.0.0"}])
        );
        assert!(!review["pins"]
            .as_array()
            .unwrap()
            .iter()
            .any(|p| p["package"] == "c"));
        assert_eq!(review["transitions"], json!([]));
        for side in ["old", "proposed"] {
            let findings = &review["registry_findings"][side];
            assert_eq!(findings.as_array().unwrap().len(), 1, "{review}");
            assert_eq!(findings[0]["package"], "c");
            assert_eq!(findings[0]["yanked"], true);
        }
        let editable: Vec<_> = review["editable"]
            .as_array()
            .unwrap()
            .iter()
            .map(|p| (p["package"].clone(), p["manifest"].clone()))
            .collect();
        assert_eq!(
            editable,
            [
                (json!("app"), json!("Kamotsu.toml")),
                (json!("local"), json!("../local/Kamotsu.toml"))
            ]
        );
        for package in review["editable"].as_array().unwrap() {
            assert_eq!(package["capabilities"], json!([]));
            assert!(package["policy"].as_str().unwrap().starts_with("sha256:"));
        }
        let text = project.human(&[
            "update",
            "--index",
            index,
            "--expect-index",
            &registry.digest(&registry.index),
            "--preview",
        ]);
        for expected in [
            "Preview update for app",
            "Declaration app Kamotsu.toml:11:1 [dependencies.a]  version \"^1\" from registry \"example\" → version \"^2\" from registry \"example\"",
            "Forced a  moved 1.0.0 → 2.0.0",
            "  by app Kamotsu.toml:11:1 [dependencies.a]  version \"^1\" from registry \"example\" → version \"^2\" from registry \"example\"",
            "Editable local ../local/Kamotsu.toml  capabilities []  policy sha256:",
        ] {
            assert!(text.contains(expected), "{expected}: {text}");
        }
        // An operator pin cannot release the held c.
        refused(
            project.update(&registry, &[], &["--preview", "--pin", "c=1.1.0"]),
            &["c is held at 1.0.0 by the starting lock; changing it requires naming c in the update"],
        );
        assert_eq!(project.lock(), starting);
        let applied = project.reconcile(&registry, &[], &[]);
        assert_eq!(applied, review);
        let replay = ok(run(&project.root, &["fetch"]), "fetch");
        assert_eq!(
            replay["registry"]["versions"],
            json!({"a":"2.0.0", "c":"1.0.0"})
        );
        assert_eq!(replay["packages"]["c"], fetched["packages"]["c"]);
        succeeds(run(&project.root, &["check"]));
        proposals.push(review);
    }
    assert_eq!(proposals[0], proposals[1]);
}

#[test]
fn a_forced_release_needing_another_held_pin_is_refused_until_that_pin_is_named() {
    let registry = Registry::new("editable-update-transitive");
    let first = vec![
        registry.publish("a", "1.0.0", &range("c", "^1")),
        registry.publish("c", "1.0.0", ""),
    ];
    let mut all = first.clone();
    all.extend([
        registry.publish("a", "2.0.0", &range("c", "^2")),
        registry.publish("c", "2.0.0", ""),
    ]);
    let mut proposals = Vec::new();
    for reverse in [false, true] {
        registry.write(&first, reverse);
        let project = registry.project(
            &format!("order-{reverse}"),
            &format!("{}{}", range("a", "^1"), path("local", "../local")),
            "",
        );
        project.fetch(&registry, &[]);
        let starting = project.lock();
        registry.write(&all, reverse);
        common::edit(&project.manifest(), "'^1'", "'^2'");
        for mode in [
            &["--preview"][..],
            &["--apply", &format!("sha256:{}", "0".repeat(64))],
        ] {
            refused(
                project.update(&registry, &[], mode),
                &[
                    "c is held at 1.0.0 by the starting lock; changing it requires naming c in the update",
                    "app -> a@2.0.0: a/Kamotsu.toml [dependencies.c] requires version \\\"^2\\\"",
                ],
            );
            assert_eq!(project.lock(), starting);
        }
        let review = project.preview(&registry, &["c"], &[]);
        assert_eq!(review["packages"], json!(["c"]));
        assert_eq!(review["forced"][0]["package"], "a");
        assert_eq!(review["forced"][0]["new"]["version"], "2.0.0");
        assert_eq!(review["targets"][0]["package"], "c");
        assert_eq!(review["targets"][0]["outcome"], "moved");
        assert_eq!(review["targets"][0]["new"]["version"], "2.0.0");
        let text = project.human(&[
            "update",
            "c",
            "--index",
            registry.index.to_str().unwrap(),
            "--expect-index",
            &registry.digest(&registry.index),
            "--preview",
        ]);
        let forced = text.find("Forced a  moved 1.0.0 → 2.0.0").expect(&text);
        let target = text.find("Target c  moved 1.0.0 → 2.0.0").expect(&text);
        assert!(forced < target, "{text}");
        assert!(text.contains("Preview update of c for app"), "{text}");
        project.reconcile(&registry, &["c"], &[]);
        let replay = ok(run(&project.root, &["fetch"]), "fetch");
        assert_eq!(
            replay["registry"]["versions"],
            json!({"a":"2.0.0", "c":"2.0.0"})
        );
        succeeds(run(&project.root, &["check"]));
        proposals.push(review);
    }
    assert_eq!(proposals[0], proposals[1]);
}

#[test]
fn a_request_changed_in_the_second_editable_package_forces_its_target() {
    let registry = Registry::new("editable-update-second");
    let leaf = registry.publish("leaf", "1.0.0", "");
    registry.write(std::slice::from_ref(&leaf), false);
    let project = registry.project("project", &path("local", "../local"), &range("leaf", "^1"));
    project.fetch(&registry, &[]);
    let next = registry.publish("leaf", "2.0.0", "");
    registry.write(&[leaf, next], false);
    common::edit(&project.local.join("Kamotsu.toml"), "'^1'", "'^2'");
    let review = project.reconcile(&registry, &[], &[]);
    let cause = json!({
        "package":"local", "manifest":"../local/Kamotsu.toml", "line":11, "column":1,
        "old":request("^1"), "new":request("^2"),
    });
    assert_eq!(review["forced"][0]["package"], "leaf");
    assert_eq!(review["forced"][0]["causes"], json!([cause]));
    assert_eq!(
        review["versions"],
        json!([{"package":"leaf","old":"1.0.0","new":"2.0.0"}])
    );
    succeeds(run(&project.root, &["check"]));
}

#[test]
fn an_added_request_is_introduced_and_a_removed_one_dropped_without_names() {
    let registry = Registry::new("editable-update-introduce");
    let records = [
        registry.publish("leaf", "1.0.0", ""),
        registry.publish("extra", "1.0.0", ""),
    ];
    registry.write(&records, false);
    let project = registry.project("project", &path("local", "../local"), &range("leaf", "^1"));
    project.fetch(&registry, &[]);
    let starting = project.lock();
    let local = project.local.join("Kamotsu.toml");
    common::edit(
        &local,
        "'^1'}\n",
        "'^1'}\nextra = {registry = 'example', version = '^1'}\n",
    );
    let added = project.reconcile(&registry, &[], &[]);
    assert_eq!(added["introduced"], json!(["extra"]));
    assert_eq!(added["dropped"], json!([]));
    assert_eq!(added["forced"], json!([]));
    assert_eq!(
        added["declarations"]["requests"],
        json!([{
            "package":"local", "manifest":"../local/Kamotsu.toml", "dependency":"extra",
            "line":12, "column":1, "old":null, "new":request("^1"),
        }])
    );
    succeeds(run(&project.root, &["check"]));
    common::edit(
        &local,
        "extra = {registry = 'example', version = '^1'}\n",
        "",
    );
    let removed = project.reconcile(&registry, &[], &[]);
    assert_eq!(removed["introduced"], json!([]));
    assert_eq!(removed["dropped"], json!(["extra"]));
    assert_eq!(
        removed["declarations"]["requests"],
        json!([{
            "package":"local", "manifest":"../local/Kamotsu.toml", "dependency":"extra",
            "line":null, "column":null, "old":request("^1"), "new":null,
        }])
    );
    assert_eq!(project.lock(), starting);
    succeeds(run(&project.root, &["check"]));
}

#[test]
fn removing_the_last_request_leaves_an_empty_selection_that_loads_and_can_grow() {
    let registry = Registry::new("editable-update-empty");
    let leaf = registry.publish("leaf", "1.0.0", "");
    let digest = registry.write(std::slice::from_ref(&leaf), false);
    let project = registry.project("project", &path("local", "../local"), &range("leaf", "^1"));
    let fetched = project.fetch(&registry, &[]);
    editable(&project.local, "local", "");
    let review = project.reconcile(&registry, &[], &[]);
    assert_eq!(review["dropped"], json!(["leaf"]));
    assert_eq!(
        review["versions"],
        json!([{"package":"leaf","old":"1.0.0","new":null}])
    );
    let lock: toml::Table = toml::from_str(&project.lock()).unwrap();
    assert_eq!(lock["format"].as_integer(), Some(3));
    assert!(lock
        .get("packages")
        .is_none_or(|p| p.as_table().unwrap().is_empty()));
    assert_eq!(lock["registry"]["name"].as_str(), Some("example"));
    assert_eq!(
        lock["registry"]["index_digest"].as_str(),
        Some(digest.as_str())
    );
    assert!(lock["registry"]["versions"].as_table().unwrap().is_empty());
    ok(run(&project.root, &["plan"]), "plan");
    succeeds(run(&project.root, &["check"]));
    assert_eq!(
        ok(run(&project.root, &["fetch"]), "fetch")["packages"],
        json!({})
    );

    editable(&project.local, "local", &range("leaf", "^1"));
    refused(
        run(&project.root, &["check"]),
        &["update --index FILE --preview"],
    );
    let grown = project.reconcile(&registry, &[], &[]);
    assert_eq!(grown["introduced"], json!(["leaf"]));
    let replay = ok(run(&project.root, &["fetch"]), "fetch");
    assert_eq!(replay["packages"]["leaf"], fetched["packages"]["leaf"]);
    succeeds(run(&project.root, &["check"]));
}

#[test]
fn an_editable_dependency_moved_to_a_new_directory_is_reconciled_after_the_old_one_is_gone() {
    let registry = Registry::new("editable-update-moved");
    let leaf = registry.publish("leaf", "1.0.0", "");
    registry.write(&[leaf], false);
    let project = registry.project(
        "project",
        &format!("{}{}", range("leaf", "^1"), path("local", "../old")),
        "",
    );
    let old = project.root.with_file_name("old");
    fs::rename(&project.local, &old).unwrap();
    let fetched = project.fetch(&registry, &[]);
    fs::rename(&old, project.root.with_file_name("new")).unwrap();
    common::edit(&project.manifest(), "'../old'", "'../new'");
    refused(
        run(&project.root, &["plan"]),
        &["../new", "update --index FILE --preview"],
    );
    let review = project.reconcile(&registry, &[], &[]);
    assert_eq!(
        review["declarations"],
        json!({"requests":[{
            "package":"app", "manifest":"Kamotsu.toml", "dependency":"local",
            "line":12, "column":1, "old":"../old", "new":"../new",
        }], "added":[], "removed":[]})
    );
    assert_eq!(review["forced"], json!([]));
    assert_eq!(review["pins"], json!([]));
    assert_eq!(review["editable"][1]["manifest"], "../new/Kamotsu.toml");
    let replay = ok(run(&project.root, &["fetch"]), "fetch");
    assert_eq!(replay["packages"], fetched["packages"]);
    succeeds(run(&project.root, &["check"]));
}

#[test]
fn a_named_update_without_drift_moves_its_targets_together_in_any_order() {
    let registry = Registry::new("editable-update-named");
    let first = vec![
        registry.publish("a", "1.0.0", ""),
        registry.publish("leaf", "1.0.0", ""),
    ];
    let mut all = first.clone();
    all.extend([
        registry.publish("a", "1.1.0", ""),
        registry.publish("a", "2.0.0", ""),
        registry.publish("leaf", "1.2.0", ""),
    ]);
    let mut proposals = Vec::new();
    for reverse in [false, true] {
        registry.write(&first, reverse);
        let project = registry.project(
            &format!("order-{reverse}"),
            &format!("{}{}", range("a", "^1"), path("local", "../local")),
            &range("leaf", "^1"),
        );
        let fetched = project.fetch(&registry, &[]);
        registry.write(&all, reverse);
        let single = project.preview(&registry, &["a"], &[]);
        assert_eq!(single["forced"], json!([]));
        assert_eq!(single["declarations"]["requests"], json!([]));
        let a = &single["targets"][0];
        assert_eq!(a["outcome"], "moved");
        assert_eq!(a["new"]["version"], "1.1.0");
        assert_eq!(a["not_taken"][0]["version"], "2.0.0");
        assert_eq!(a["not_taken"][0]["kind"], "excluded");
        assert_eq!(
            single["versions"],
            json!([{"package":"a","old":"1.0.0","new":"1.1.0"}])
        );
        let joint = project.preview(&registry, &["a", "leaf"], &[]);
        assert_eq!(joint, project.preview(&registry, &["leaf", "a"], &[]));
        assert_eq!(
            joint["versions"],
            json!([{"package":"a","old":"1.0.0","new":"1.1.0"},{"package":"leaf","old":"1.0.0","new":"1.2.0"}])
        );
        let id = joint["proposal_digest"].as_str().unwrap();
        ok(
            project.update(&registry, &["leaf", "a"], &["--apply", id]),
            "update",
        );
        let replay = ok(run(&project.root, &["fetch"]), "fetch");
        assert_eq!(
            replay["registry"]["versions"],
            json!({"a":"1.1.0", "leaf":"1.2.0"})
        );
        assert_ne!(replay["packages"]["a"], fetched["packages"]["a"]);
        proposals.push(joint);
    }
    assert_eq!(proposals[0], proposals[1]);
}

#[test]
fn zero_names_need_a_changed_request_and_manifest_policy_is_not_one() {
    let registry = Registry::new("editable-update-nothing");
    let leaf = registry.publish("leaf", "1.0.0", "");
    registry.write(&[leaf], false);
    let project = registry.project("project", &path("local", "../local"), &range("leaf", "^1"));
    project.fetch(&registry, &[]);
    let starting = project.lock();
    let local = project.local.join("Kamotsu.toml");
    let zero = format!("sha256:{}", "0".repeat(64));
    for edit in [
        None,
        Some((
            "edition = '2027'",
            "edition = '2027'\nstrict_dependencies = true",
        )),
        Some(("version = '^1'}", "version = '^1', visibility = 'public'}")),
    ] {
        if let Some((from, to)) = edit {
            common::edit(&local, from, to);
            succeeds(run(&project.root, &["plan"]));
        }
        for mode in [&["--preview"][..], &["--apply", &zero]] {
            refused(
                project.update(&registry, &[], mode),
                &["nothing to reconcile", "name the packages to move"],
            );
        }
        assert_eq!(project.lock(), starting);
    }
    let kept = project.preview(&registry, &["leaf"], &[]);
    assert_eq!(kept["unchanged"], true);
    assert_eq!(kept["targets"][0]["outcome"], "kept");
}

#[test]
fn a_request_for_another_registry_needs_a_fresh_selection() {
    let registry = Registry::new("editable-update-registry");
    let leaf = registry.publish("leaf", "1.0.0", "");
    registry.write(&[leaf], false);
    let project = registry.project(
        "project",
        &format!("{}{}", range("leaf", "^1"), path("local", "../local")),
        &range("leaf", "^1"),
    );
    project.fetch(&registry, &[]);
    let starting = project.lock();
    common::edit(
        &project.local.join("Kamotsu.toml"),
        "registry = 'example', version = '^1'",
        "registry = 'other', version = '~2'",
    );
    refused(
        project.update(&registry, &[], &["--preview"]),
        &[
            "registry requests for `leaf` must name the supplied index `example`",
            "app -> leaf",
            "app -> local -> leaf",
            "app/Kamotsu.toml:11:1",
            "local/Kamotsu.toml:11:1",
            "\\\"^1\\\"",
            "\\\"~2\\\"",
            "\\\"other\\\"",
            "changing registry needs a fresh selection: remove Kamotsu.sources.lock and run `kamotsu fetch --index FILE --expect-index DIGEST`",
        ],
    );
    assert_eq!(project.lock(), starting);
}

#[test]
fn pinned_to_editable_and_editable_to_pinned_transitions_are_reported() {
    let registry = Registry::new("editable-update-transitions");
    let records = [
        registry.publish("leaf", "1.0.0", ""),
        registry.publish("x", "1.0.0", ""),
    ];
    registry.write(&records, false);
    let project = registry.project(
        "project",
        &format!("{}{}", range("leaf", "^1"), range("x", "^1")),
        "",
    );
    let fetched = project.fetch(&registry, &[]);
    editable(&project.root.with_file_name("x"), "x", "");
    common::edit(
        &project.manifest(),
        "x = {registry = 'example', version = '^1'}",
        "x = {path = '../x'}",
    );
    refused(
        project.update(&registry, &["x"], &["--preview"]),
        &["update target `x` is editable at", "x/Kamotsu.toml"],
    );
    let local = project.reconcile(&registry, &[], &[]);
    assert_eq!(
        local["transitions"],
        json!([{"package":"x", "old":"registry", "new":"editable"}])
    );
    // x stays in the complete selection: a transition, not a removal.
    assert_eq!((&local["introduced"], &local["dropped"]), (&json!([]), &json!([])));
    assert_eq!(
        local["declarations"]["added"],
        json!([{"package":"x", "manifest":"../x/Kamotsu.toml"}])
    );
    succeeds(run(&project.root, &["check"]));
    common::edit(
        &project.manifest(),
        "x = {path = '../x'}",
        "x = {registry = 'example', version = '^1'}",
    );
    let pinned = project.reconcile(&registry, &[], &[]);
    assert_eq!(
        pinned["transitions"],
        json!([{"package":"x", "old":"editable", "new":"registry"}])
    );
    assert_eq!((&pinned["introduced"], &pinned["dropped"]), (&json!([]), &json!([])));
    assert_eq!(pinned["declarations"]["removed"], json!(["x"]));
    let replay = ok(run(&project.root, &["fetch"]), "fetch");
    assert_eq!(replay["packages"], fetched["packages"]);
    succeeds(run(&project.root, &["check"]));
}

#[test]
fn a_forced_target_of_a_registry_path_declaration_needs_a_root_range_or_pin() {
    let registry = Registry::new("editable-update-binding");
    let leaf = registry.publish("leaf", "1.0.0", "");
    let parent = registry.publish("parent", "1.0.0", &path("leaf", "../leaf"));
    registry.write(&[leaf.clone(), parent.clone()], false);
    let project = registry.project(
        "project",
        &format!("{}{}", range("parent", "*"), path("local", "../local")),
        &range("leaf", "^1"),
    );
    project.fetch(&registry, &["--pin", "leaf=1.0.0"]);
    let starting = project.lock();
    let next = registry.publish("leaf", "2.0.0", "");
    registry.write(&[leaf, parent, next], false);
    common::edit(&project.local.join("Kamotsu.toml"), "'^1'", "'^2'");
    refused(
        project.update(&registry, &[], &["--preview"]),
        &[
            "unranged path dependency leaf",
            "parent/Kamotsu.toml [dependencies.leaf] requires path \\\"../leaf\\\"",
            "--pin leaf=VERSION",
        ],
    );
    assert_eq!(project.lock(), starting);

    let manifest = fs::read_to_string(project.manifest()).unwrap();
    fs::write(
        project.manifest(),
        format!("{manifest}{}", range("leaf", "^2")),
    )
    .unwrap();
    let ranged = project.preview(&registry, &[], &[]);
    let declarers: Vec<_> = ranged["forced"][0]["causes"]
        .as_array()
        .unwrap()
        .iter()
        .map(|c| c["package"].clone())
        .collect();
    assert_eq!(declarers, [json!("app"), json!("local")]);
    fs::write(project.manifest(), manifest).unwrap();

    let pinned = project.reconcile(&registry, &[], &["--pin", "leaf=2.0.0"]);
    assert_eq!(pinned["operator_pins"], json!({"leaf":"2.0.0"}));
    assert_eq!(pinned["forced"][0]["new"]["version"], "2.0.0");
    let replay = ok(run(&project.root, &["fetch"]), "fetch");
    assert_eq!(replay["registry"]["versions"]["parent"], "1.0.0");
    succeeds(run(&project.root, &["check"]));
}

#[test]
fn continuity_covers_every_starting_pin_including_one_the_update_drops() {
    let registry = Registry::new("editable-update-continuity");
    let first = vec![
        registry.publish("leaf", "1.0.0", ""),
        registry.publish("gone", "1.0.0", ""),
    ];
    registry.write(&first, false);
    let project = registry.project(
        "project",
        &format!("{}{}", path("local", "../local"), range("gone", "^1")),
        &range("leaf", "^1"),
    );
    project.fetch(&registry, &[]);
    let starting = project.lock();
    let reviewed = registry.repos.join("reviewed.toml");
    fs::copy(&registry.index, &reviewed).unwrap();
    let reviewed = reviewed.to_str().unwrap();
    let mut extended = first.clone();
    extended.push(registry.publish("leaf", "1.1.0", ""));
    registry.write(&extended, false);
    common::edit(&project.manifest(), &range("gone", "^1"), "");
    for (extra, full) in [
        (&["--previous-index", reviewed][..], true),
        (&[][..], false),
    ] {
        let review = project.preview(&registry, &[], extra);
        assert_eq!(review["dropped"], json!(["gone"]));
        assert_eq!(
            review["registry_coverage"],
            json!({"locked_records":2, "full_history":full})
        );
    }
    let mut rewritten = extended.clone();
    fs::write(registry.repos.join("gone/NOTES"), "a rewritten release\n").unwrap();
    rewritten[1] = registry.publish("gone", "1.0.0", "");
    registry.write(&rewritten, false);
    for (extra, message) in [
        (
            &["--previous-index", reviewed][..],
            "rewrites the previous snapshot",
        ),
        (&[][..], "registry record gone@1.0.0 differs from the lock"),
    ] {
        refused(
            project.update(&registry, &[], &[&["--preview"][..], extra].concat()),
            &[message],
        );
    }
    assert_eq!(project.lock(), starting);
}

#[test]
fn a_manifest_edited_after_the_preview_leaves_the_lock_and_the_store_untouched() {
    let registry = Registry::new("editable-update-stale");
    let leaf = registry.publish("leaf", "1.0.0", "");
    registry.write(std::slice::from_ref(&leaf), false);
    let project = registry.project("project", &path("local", "../local"), &range("leaf", "^1"));
    project.fetch(&registry, &[]);
    let starting = project.lock();
    let records = [
        leaf,
        registry.publish("leaf", "2.0.0", ""),
        registry.publish("extra", "1.0.0", ""),
    ];
    registry.write(&records, false);
    let local = project.local.join("Kamotsu.toml");
    common::edit(&local, "'^1'", "'^2'");
    let review = project.preview(&registry, &[], &[]);
    let id = review["proposal_digest"].as_str().unwrap();
    let store = objects(&project);
    let reviewed = fs::read_to_string(&local).unwrap();
    for (edited, message) in [
        (
            format!("{reviewed}{}", range("extra", "^1")),
            "is not in the object store, so the inputs differ from its preview; run --preview again",
        ),
        (
            reviewed.replace("'^2'", "'*'"),
            "update proposal differs from reviewed digest",
        ),
    ] {
        fs::write(&local, edited).unwrap();
        refused(project.update(&registry, &[], &["--apply", id]), &[message]);
        assert_eq!(project.lock(), starting);
        assert_eq!(objects(&project), store);
    }
    fs::write(&local, reviewed).unwrap();
    ok(project.update(&registry, &[], &["--apply", id]), "update");
    assert_ne!(project.lock(), starting);
    succeeds(run(&project.root, &["check"]));
}

#[test]
fn catalogs_replacements_and_editable_names_are_refused() {
    let registry = Registry::new("editable-update-refusals");
    let leaf = registry.publish("leaf", "1.0.0", "");
    registry.write(std::slice::from_ref(&leaf), false);
    let project = registry.project("project", &path("local", "../local"), &range("leaf", "^1"));
    project.fetch(&registry, &[]);
    let starting = project.lock();
    let catalog = registry.repos.join("catalog.toml");
    fs::write(
        &catalog,
        format!(
            "[libraries.leaf]\nurl = \"https://github.com/example/leaf.git\"\nrevision = \"{}\"\nsha256 = \"{}\"\n",
            leaf.revision, leaf.sha256
        ),
    )
    .unwrap();
    let catalog = catalog.to_str().unwrap();
    for names in [&["leaf"][..], &[]] {
        let args = [&["update"][..], names, &["--catalog", catalog, "--preview"]].concat();
        refused(
            run(&project.root, &args),
            &["format 3 is a registry selection", "--index FILE"],
        );
    }
    let index = registry.index.to_str().unwrap();
    let replaced = run(
        &project.root,
        &[
            "update",
            "leaf",
            "--index",
            index,
            "--preview",
            "--replace",
            "leaf=../local",
        ],
    );
    assert_eq!(replaced.code, 2);
    assert!(replaced.stderr.contains("--replace"), "{}", replaced.stderr);
    refused(
        project.update(&registry, &["local"], &["--preview"]),
        &["package `local` is editable"],
    );
    refused(
        project.update(&registry, &["elsewhere"], &["--preview"]),
        &["package `elsewhere` is outside the source closure of `app`"],
    );
    let missing = run(&project.root, &["update", "--index", index]);
    assert_eq!(missing.code, 2);
    assert!(
        missing.stderr.contains("editable root"),
        "{}",
        missing.stderr
    );
    let other = registry.repos.join("other.toml");
    fs::write(&other, "format = 1\nregistry = 'other'\n").unwrap();
    let digest = registry.digest(&other);
    let other = other.to_str().unwrap();
    refused(
        run(
            &project.root,
            &[
                "update",
                "leaf",
                "--index",
                other,
                "--expect-index",
                &digest,
                "--preview",
            ],
        ),
        &["the source lock selects registry `example`, supplied index is `other`"],
    );
    common::edit(&project.manifest(), "name = 'app'", "name = 'renamed'");
    refused(
        project.update(&registry, &[], &["--preview"]),
        &[
            "declares package `renamed` but Kamotsu.sources.lock selects root `app`",
            "fresh selection",
        ],
    );
    assert_eq!(project.lock(), starting);
}
