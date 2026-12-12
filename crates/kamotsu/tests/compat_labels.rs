//! `update --preview` labels every package whose pin or version changes from the
//! compatibility certificates of its actual pair of closures, and a consuming root's
//! `[updates] require_certified = true` admits only certified compatible updates
//! (`kotowari/05-toolchain.md`, "Compatibility labels and update policy"). Fixtures are
//! local Git repositories with a local registry index or an exact catalog; nothing uses
//! the network.
//!
//! The last two tests issue certificates with
//! `kamotsu compat --from OLD --to NEW --subject NAME --cert-dir DIR` and check the
//! certified labels; in the others no certificate exists and every label is `unchecked`.
mod common;

use common::{kamotsu_without_lean as run, Dir, Run};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

const LOCK: &str = "Kamotsu.sources.lock";
const UPDATES: &str = "[updates]\nrequire_certified = true\n";

fn manifest(name: &str, version: &str, deps: &str) -> String {
    format!(
        "[package]\nname = '{name}'\nversion = '{version}'\nedition = '2027'\n\
             [toolchain]\nmakoto = '0.1.0'\nproof_profile = 'makoto-linear/3'\n\
             [library]\nmodules = ['{name}']\n[dependencies]\n{deps}"
    )
}

fn range(name: &str, version: &str) -> String {
    format!("{name} = {{registry = 'example', version = '{version}'}}\n")
}

fn path(name: &str, dir: &str) -> String {
    format!("{name} = {{path = '{dir}'}}\n")
}

fn editable(dir: &Path, name: &str, deps: &str) {
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::write(dir.join("Kamotsu.toml"), manifest(name, "1.0.0", deps)).unwrap();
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

/// The tracked-file digest of a checkout's HEAD: mode, path and content of every file.
fn tracked(dir: &Path) -> String {
    let mut hash = Sha256::new();
    for line in git(dir, &["ls-files", "--stage"]).lines() {
        let (metadata, path) = line.split_once('\t').unwrap();
        hash.update(metadata.split_once(' ').unwrap().0);
        hash.update(b" ");
        hash.update(path);
        hash.update(b"\0");
        hash.update(Sha256::digest(fs::read(dir.join(path)).unwrap()));
    }
    format!("{:x}", hash.finalize())
}

fn commit(dir: &Path, message: &str) {
    git(dir, &["add", "--all"]);
    git(dir, &["commit", "--quiet", "-m", message]);
}

#[derive(Clone)]
struct Record {
    name: String,
    version: String,
    revision: String,
    sha256: String,
}

/// One registry of Git checkouts and its index file, shared by the roots of a test.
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

    /// Commit a release whose module file is empty.
    fn publish(&self, name: &str, version: &str, deps: &str) -> Record {
        self.release(name, version, deps, &[])
    }

    /// Commit a release with the given files under `src/` (the module file is empty unless
    /// one is given) and a README the compiler does not read.
    fn release(&self, name: &str, version: &str, deps: &str, files: &[(&str, &str)]) -> Record {
        let dir = self.repos.join(name);
        if dir.exists() {
            fs::remove_dir_all(dir.join("src")).unwrap();
        } else {
            fs::create_dir_all(&dir).unwrap();
            git(&dir, &["init", "--quiet", "--object-format=sha1"]);
            let origin = format!("https://github.com/example/{name}.git");
            git(&dir, &["remote", "add", "origin", &origin]);
        }
        fs::create_dir(dir.join("src")).unwrap();
        fs::write(dir.join("Kamotsu.toml"), manifest(name, version, deps)).unwrap();
        fs::write(dir.join(format!("src/{name}.mkt")), "").unwrap();
        for (file, text) in files {
            fs::write(dir.join(file), text).unwrap();
        }
        fs::write(dir.join("README"), format!("{name} {version}\n")).unwrap();
        commit(&dir, version);
        Record {
            name: name.into(),
            version: version.into(),
            sha256: tracked(&dir),
            revision: git(&dir, &["rev-parse", "HEAD"]),
        }
    }

    /// Write the index and return its digest.
    fn write(&self, records: &[Record]) -> String {
        let mut text = "format = 1\nregistry = 'example'\n".to_owned();
        for r in records {
            text.push_str(&format!(
                "[[packages]]\nname = '{}'\nversion = '{}'\nurl = \"https://github.com/example/{}.git\"\nrevision = \"{}\"\nsha256 = \"{}\"\n",
                r.name, r.version, r.name, r.revision, r.sha256
            ));
        }
        fs::write(&self.index, text).unwrap();
        self.digest()
    }

    fn digest(&self) -> String {
        ok(
            run(&self.repos, &["registry", "digest", self.index.to_str().unwrap()]),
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

    /// A separate pinned control directory whose root is the registry package `name` at
    /// exactly `version`: what a maintainer certifies with `compat --subject NAME`.
    fn control(&self, label: &str, name: &str, version: &str, extra: &[&str]) -> PathBuf {
        let control = self.tmp.path().join("controls").join(label);
        fs::create_dir_all(&control).unwrap();
        let digest = self.digest();
        let exact = format!("={version}");
        let mut args = vec![
            "fetch",
            "--root",
            name,
            "--version",
            &exact,
            "--index",
            self.index.to_str().unwrap(),
            "--expect-index",
            &digest,
        ];
        args.extend_from_slice(extra);
        ok(run(&control, &args), "fetch");
        control
    }
}

impl Project {
    fn fetch(&self, registry: &Registry) -> Value {
        let digest = registry.digest();
        let index = registry.index.to_str().unwrap();
        ok(
            run(&self.root, &["fetch", "--index", index, "--expect-index", &digest]),
            "fetch",
        )
    }

    /// `update NAMES... --index INDEX --expect-index DIGEST EXTRA...`
    fn update(&self, registry: &Registry, names: &[&str], extra: &[&str]) -> Run {
        let digest = registry.digest();
        let mut args = vec!["update"];
        args.extend_from_slice(names);
        args.extend(["--index", registry.index.to_str().unwrap(), "--expect-index", &digest]);
        args.extend_from_slice(extra);
        run(&self.root, &args)
    }

    fn preview(&self, registry: &Registry, names: &[&str], extra: &[&str]) -> Value {
        let extra = [&["--preview"][..], extra].concat();
        ok(self.update(registry, names, &extra), "update")
    }

    fn apply(&self, registry: &Registry, names: &[&str], id: &Value, extra: &[&str]) -> Run {
        let extra = [&["--apply", id.as_str().unwrap()][..], extra].concat();
        self.update(registry, names, &extra)
    }

    /// Preview, then apply the reviewed digest with the same arguments.
    fn reconcile(&self, registry: &Registry, names: &[&str], extra: &[&str]) -> Value {
        let preview = self.preview(registry, names, extra);
        let applied = ok(
            self.apply(registry, names, &preview["proposal_digest"], extra),
            "update",
        );
        assert_eq!(applied["applied"], true);
        assert_eq!(applied["proposal_digest"], preview["proposal_digest"]);
        preview
    }

    /// The human preview of `update NAMES...`.
    fn human(&self, registry: &Registry, names: &[&str], extra: &[&str]) -> String {
        let digest = registry.digest();
        let mut args = vec!["update"];
        args.extend_from_slice(names);
        args.extend(["--index", registry.index.to_str().unwrap(), "--expect-index", &digest, "--preview"]);
        args.extend_from_slice(extra);
        human(&self.root, &args)
    }

    /// Both active locks, byte for byte.
    fn locks(&self) -> (Option<Vec<u8>>, Option<Vec<u8>>) {
        active(&self.root)
    }

    fn manifest(&self) -> PathBuf {
        self.root.join("Kamotsu.toml")
    }
}

fn active(dir: &Path) -> (Option<Vec<u8>>, Option<Vec<u8>>) {
    (fs::read(dir.join(LOCK)).ok(), fs::read(dir.join("Kamotsu.lock")).ok())
}

fn human(dir: &Path, args: &[&str]) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_kamotsu"))
        .current_dir(dir)
        .env("KAMOTSU_EVIDENCE_CACHE", "off")
        .args(args)
        .output()
        .unwrap();
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    String::from_utf8(output.stdout).unwrap()
}

/// A refused human-mode run: exit 1, and its standard error.
fn human_refused(dir: &Path, args: &[&str]) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_kamotsu"))
        .current_dir(dir)
        .env("KAMOTSU_EVIDENCE_CACHE", "off")
        .args(args)
        .output()
        .unwrap();
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert_eq!(output.status.code(), Some(1), "{stderr}");
    stderr
}

/// The entries of a control directory's content-addressed object store.
fn objects(control: &Path) -> BTreeSet<String> {
    fs::read_dir(control.join("objects"))
        .map(|entries| entries.map(|e| e.unwrap().file_name().into_string().unwrap()).collect())
        .unwrap_or_default()
}

/// The objects a proposal names: the new side of each changed pin.
fn named(review: &Value) -> BTreeSet<String> {
    review["pins"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|pin| pin["new"]["sha256"].as_str().map(str::to_owned))
        .collect()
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

/// A refusal with exit 1 that names every expected fragment and produces no proposal.
fn refused(result: Run, expected: &[&str]) -> String {
    let message = format!("{}\n{}", result.summary(), result.stderr);
    assert_eq!(result.code, 1, "{message}");
    assert!(result.record("update").is_none(), "{message}");
    for s in expected {
        assert!(message.contains(s), "missing {s:?} in {message}");
    }
    message
}

/// The policy refusal of `--apply` for exactly these packages and labels, each at the
/// deciding declaration: every fixture's root `Kotowari.toml` is `[policy]\n` followed by
/// `UPDATES`, so the key is on line 3.
fn not_certified(result: Run, rows: &[(&str, &str)]) {
    let message = refused(result, &[]);
    let refusals: Vec<_> = rows
        .iter()
        .map(|(package, label)| format!("update requires certified compatibility for {package}: {label}"))
        .collect();
    let found: Vec<_> = message
        .lines()
        .filter_map(|line| serde_json::from_str::<Value>(line).ok())
        .filter(|m| m["code"] == "K0012")
        .collect();
    let messages: Vec<_> = found.iter().map(|m| m["message"].as_str().unwrap().to_owned()).collect();
    assert_eq!(messages, refusals, "{message}");
    for m in &found {
        let location = &m["location"];
        assert_eq!((&location["file"], &location["line"], &location["column"]), (&json!("Kotowari.toml"), &json!(3), &json!(1)), "{m}");
    }
    assert!(message.contains("require_certified = true; nothing was installed"), "{message}");
}

/// The compatibility rows of a proposal by package.
fn rows(review: &Value) -> BTreeMap<String, Value> {
    review["compatibility"]
        .as_array()
        .unwrap_or_else(|| panic!("no compatibility rows: {review}"))
        .iter()
        .map(|row| (row["package"].as_str().unwrap().to_owned(), row.clone()))
        .collect()
}

/// An unchecked row of the stub-era label: no certificate, and both closures where both
/// sides can be frozen.
fn unchecked(row: &Value, old: Option<&str>, new: &str) {
    assert_eq!(row["label"], "unchecked", "{row}");
    assert_eq!(row["certificate"], Value::Null, "{row}");
    assert_eq!(row["old_version"], json!(old), "{row}");
    assert_eq!(row["new_version"], new, "{row}");
    assert!(row["to"].as_str().unwrap().starts_with("sha256:"), "{row}");
    let keys: Vec<_> = row.as_object().unwrap().keys().cloned().collect();
    assert_eq!(
        keys,
        ["certificate", "from", "label", "new_version", "old_version", "package", "reason", "to"]
    );
}

/// `H(tag, review)`: the proposal digest recomputed from the record without the fields the
/// reporter adds, the fields added after hashing, and `without`.
fn proposal_digest(record: &Value, tag: &str, without: &[&str]) -> String {
    let mut review = record.clone();
    let fields = review.as_object_mut().unwrap();
    for key in ["schema", "kind", "proposal_digest", "applied"].iter().chain(without) {
        fields.remove(*key);
    }
    let canonical = makoto_base::to_canonical(&json!([tag, review])).unwrap();
    let hash = Sha256::new()
        .chain_update(b"makoto.source.v1\0")
        .chain_update(canonical.as_bytes())
        .finalize();
    format!("sha256:{hash:x}")
}

/// The closure identity `kamotsu test --bounds` records for a pinned control directory.
fn closure(control: &Path) -> Value {
    ok(run(control, &["test", "--bounds"]), "bounds")["closure"].clone()
}

/// Forced moves of several packages, a downgrade among them, an introduction and a
/// removal: a row for each changed common pin with both actual closures, none for the
/// introduction or the removal; the v3 digest covers the rows, and a v2 digest of the
/// same review does not authorize the update.
#[test]
fn forced_moves_and_a_downgrade_get_rows_with_both_closures() {
    let registry = Registry::new("labels-forced");
    let first = vec![
        registry.publish("a", "1.0.0", ""),
        registry.publish("b", "1.0.0", ""),
        registry.publish("b", "1.1.0", ""),
        registry.publish("gone", "1.0.0", ""),
        registry.publish("extra", "1.0.0", ""),
    ];
    registry.write(&first);
    let project = registry.project(
        "project",
        &format!("{}{}{}", range("a", "^1"), range("b", "^1"), range("gone", "^1")),
        "",
    );
    let fetched = project.fetch(&registry);
    assert_eq!(
        fetched["registry"]["versions"],
        json!({"a":"1.0.0", "b":"1.1.0", "gone":"1.0.0"})
    );
    let mut all = first.clone();
    all.push(registry.publish("a", "2.0.0", ""));
    registry.write(&all);
    let manifest = project.manifest();
    common::edit(&manifest, "a = {registry = 'example', version = '^1'}", "a = {registry = 'example', version = '^2'}");
    common::edit(&manifest, "b = {registry = 'example', version = '^1'}", "b = {registry = 'example', version = '~1.0.0'}");
    common::edit(&manifest, "gone = {registry = 'example', version = '^1'}", "extra = {registry = 'example', version = '^1'}");
    let starting = project.locks();

    let review = project.preview(&registry, &[], &[]);
    let forced: Vec<_> = review["forced"].as_array().unwrap().iter().map(|f| f["package"].clone()).collect();
    assert_eq!(forced, [json!("a"), json!("b")]);
    assert_eq!(review["introduced"], json!(["extra"]));
    assert_eq!(review["dropped"], json!(["gone"]));
    assert_eq!(review["proof_impact"], "pending");
    assert_eq!(review["require_certified"], false);
    assert_eq!(review["apply_allowed"], true);
    let found = rows(&review);
    assert_eq!(found.keys().collect::<Vec<_>>(), ["a", "b"], "{review}");
    unchecked(&found["a"], Some("1.0.0"), "2.0.0");
    unchecked(&found["b"], Some("1.1.0"), "1.0.0");
    for row in found.values() {
        assert_eq!(row["reason"], "no certificate");
        assert!(row["from"].as_str().unwrap().starts_with("sha256:"));
        assert_ne!(row["from"], row["to"], "{row}");
    }
    assert_ne!(found["a"]["from"], found["b"]["from"]);
    assert!(review["versions"]
        .as_array()
        .unwrap()
        .iter()
        .any(|v| v["package"] == "b" && v["downgrade"] == true));

    // The rows name the actual pair: the closures a maintainer freezes from pinned control
    // directories of the same releases.
    let old_a = registry.control("a-1.0.0", "a", "1.0.0", &[]);
    let new_a = registry.control("a-2.0.0", "a", "2.0.0", &[]);
    assert_eq!(found["a"]["from"], closure(&old_a));
    assert_eq!(found["a"]["to"], closure(&new_a));

    // The digest is H("makoto.source-update.v3", review) over the whole augmented review.
    assert_eq!(
        review["proposal_digest"],
        proposal_digest(&review, "makoto.source-update.v3", &[])
    );
    let v2 = proposal_digest(
        &review,
        "makoto.source-update.v2",
        &["compatibility", "require_certified", "apply_allowed"],
    );
    refused(
        project.apply(&registry, &[], &json!(v2), &[]),
        &[&format!("update proposal differs from reviewed digest {v2}"), "run --preview again"],
    );
    assert_eq!(project.locks(), starting);

    let text = project.human(&registry, &[], &[]);
    for expected in [
        "Compatibility a 1.0.0 → 2.0.0  unchecked: no certificate\n",
        "Compatibility b 1.1.0 → 1.0.0  unchecked: no certificate\n",
        &format!(
            "  closures {} → {}\n",
            found["a"]["from"].as_str().unwrap(),
            found["a"]["to"].as_str().unwrap()
        ),
    ] {
        assert!(text.contains(expected), "{expected}: {text}");
    }
    assert!(!text.contains("Compatibility extra") && !text.contains("Compatibility gone"), "{text}");
    assert!(!text.contains("Update policy"), "{text}");

    assert_eq!(project.reconcile(&registry, &[], &[]), review);
    let replay = ok(run(&project.root, &["fetch"]), "fetch");
    assert_eq!(
        replay["registry"]["versions"],
        json!({"a":"2.0.0", "b":"1.0.0", "extra":"1.0.0"})
    );
    succeeds(run(&project.root, &["check"]));
}

/// Both legs of a registry/editable transition have a row. Registry to editable freezes
/// the proposed editable buffers; equal compiler-read files are one closure. Editable to
/// registry has no earlier snapshot, so it is unchecked without a starting closure, and a
/// requiring root refuses it until the policy is lifted. Either way the package stays in
/// the complete selection, so it is neither introduced nor dropped.
#[test]
fn both_legs_of_a_registry_editable_transition_have_a_row() {
    let registry = Registry::new("labels-transition");
    let records = [registry.publish("leaf", "1.0.0", ""), registry.publish("x", "1.0.0", "")];
    registry.write(&records);
    let project = registry.project("project", &format!("{}{}", range("leaf", "^1"), range("x", "^1")), "");
    project.fetch(&registry);
    editable(&project.root.with_file_name("x"), "x", "");
    common::edit(&project.manifest(), "x = {registry = 'example', version = '^1'}", "x = {path = '../x'}");

    let text = project.human(&registry, &[], &[]);
    assert!(text.contains("Transition x  registry → editable\n"), "{text}");
    assert!(!text.contains("Dropped") && !text.contains("Introduced"), "{text}");
    let local = project.reconcile(&registry, &[], &[]);
    assert_eq!(local["transitions"], json!([{"package":"x", "old":"registry", "new":"editable"}]));
    assert_eq!((&local["introduced"], &local["dropped"]), (&json!([]), &json!([])));
    let found = rows(&local);
    assert_eq!(found.keys().collect::<Vec<_>>(), ["x"]);
    unchecked(&found["x"], Some("1.0.0"), "1.0.0");
    assert_eq!(found["x"]["reason"], "no certificate");
    // The registry release and the editable directory hold the same compiler-read files.
    assert_eq!(found["x"]["from"], found["x"]["to"]);
    let registry_closure = found["x"]["from"].clone();
    succeeds(run(&project.root, &["check"]));

    common::edit(&project.manifest(), "x = {path = '../x'}", "x = {registry = 'example', version = '^1'}");
    fs::write(project.root.join("Kotowari.toml"), format!("[policy]\n{UPDATES}")).unwrap();
    let starting = project.locks();
    let pinned = project.preview(&registry, &[], &[]);
    assert_eq!(pinned["transitions"], json!([{"package":"x", "old":"editable", "new":"registry"}]));
    assert_eq!((&pinned["introduced"], &pinned["dropped"]), (&json!([]), &json!([])));
    let found = rows(&pinned);
    assert_eq!(found.keys().collect::<Vec<_>>(), ["x"]);
    unchecked(&found["x"], None, "1.0.0");
    assert_eq!(found["x"]["from"], Value::Null);
    assert_eq!(found["x"]["to"], registry_closure);
    assert_eq!(
        found["x"]["reason"],
        "x was editable, and Kamotsu.sources.lock records no snapshot of its earlier sources"
    );
    assert_eq!((&pinned["require_certified"], &pinned["apply_allowed"]), (&json!(true), &json!(false)));
    let text = project.human(&registry, &[], &[]);
    assert!(text.contains("Transition x  editable → registry\n"), "{text}");
    assert!(!text.contains("Dropped") && !text.contains("Introduced"), "{text}");
    assert!(text.contains("Compatibility x editable → 1.0.0  unchecked: x was editable"), "{text}");
    assert!(text.contains(&format!("  closures unavailable → {}\n", registry_closure.as_str().unwrap())), "{text}");
    not_certified(project.apply(&registry, &[], &pinned["proposal_digest"], &[]), &[("x", "unchecked")]);
    assert_eq!(project.locks(), starting);

    // Lifting the policy is a different proposal: the refused digest stays refused.
    fs::remove_file(project.root.join("Kotowari.toml")).unwrap();
    refused(
        project.apply(&registry, &[], &pinned["proposal_digest"], &[]),
        &["update proposal differs from reviewed digest"],
    );
    let lifted = project.reconcile(&registry, &[], &[]);
    assert_eq!((&lifted["require_certified"], &lifted["apply_allowed"]), (&json!(false), &json!(true)));
    assert_eq!(lifted["compatibility"], pinned["compatibility"]);
    succeeds(run(&project.root, &["check"]));
}

/// An exact catalog has same-version repins: one that changes a compiled file and one
/// that changes only a README. Both have rows, without a row for the introduced package.
/// When the pinned root itself moves, a `[updates]` table on either endpoint applies; a
/// root that does not move applies its own.
#[test]
fn catalog_repins_have_rows_and_a_moving_root_takes_either_endpoints_policy() {
    let scratch = Dir::new("labels-catalog");
    let repos = scratch.path().join("catalog");
    let names = ["root", "leaf", "stable", "extra"];
    for (name, deps) in [("root", &["leaf", "stable"][..]), ("leaf", &[]), ("stable", &[]), ("extra", &[])] {
        let dir = repos.join(name);
        fs::create_dir_all(dir.join("src")).unwrap();
        fs::write(dir.join("Kamotsu.toml"), catalog_manifest(name, deps)).unwrap();
        fs::write(dir.join(format!("src/{name}.mkt")), "").unwrap();
        git(&dir, &["init", "--quiet", "--object-format=sha1"]);
        git(&dir, &["remote", "add", "origin", &format!("https://github.com/example/{name}.git")]);
        commit(&dir, "fixture");
    }
    let index = repos.join("sources.toml");
    let catalog = || {
        let text: String = names
            .iter()
            .map(|name| {
                let dir = repos.join(name);
                format!(
                    "[libraries.{name}]\nurl = \"https://github.com/example/{name}.git\"\nrevision = \"{}\"\nsha256 = \"{}\"\n",
                    git(&dir, &["rev-parse", "HEAD"]),
                    tracked(&dir)
                )
            })
            .collect();
        fs::write(&index, text).unwrap();
    };
    catalog();
    let catalog_arg = index.to_str().unwrap();
    let fetch = |label: &str| {
        let control = scratch.path().join(label);
        fs::create_dir(&control).unwrap();
        ok(run(&control, &["fetch", "--catalog", catalog_arg, "--root", "root"]), "fetch");
        control
    };
    let update = |control: &Path, names: &[&str], mode: &[&str]| {
        run(control, &[&["update"][..], names, &["--catalog", catalog_arg][..], mode].concat())
    };
    let preview = |control: &Path, names: &[&str]| ok(update(control, names, &["--preview"]), "update");
    let control = fetch("control");

    let leaf = repos.join("leaf");
    fs::write(leaf.join("Kamotsu.toml"), catalog_manifest("leaf", &["extra"])).unwrap();
    fs::write(leaf.join("src/leaf.mkt"), "// edited\n").unwrap();
    commit(&leaf, "edit");
    fs::write(repos.join("stable/README.md"), "documentation edit\n").unwrap();
    commit(&repos.join("stable"), "documentation");
    catalog();
    let review = preview(&control, &["stable", "leaf"]);
    assert_eq!(review["introduced"], json!(["extra"]));
    let found = rows(&review);
    assert_eq!(found.keys().collect::<Vec<_>>(), ["leaf", "stable"], "{review}");
    unchecked(&found["leaf"], Some("0.1.0"), "0.1.0");
    unchecked(&found["stable"], Some("0.1.0"), "0.1.0");
    assert_ne!(found["leaf"]["from"], found["leaf"]["to"]);
    // A README is not compiled: the closure is the same, and the changed pin still has a row.
    assert_eq!(found["stable"]["from"], found["stable"]["to"]);
    assert!(found["stable"]["from"].as_str().unwrap().starts_with("sha256:"));
    assert_eq!(review["require_certified"], false);
    let text = human(&control, &["update", "stable", "leaf", "--catalog", catalog_arg, "--preview"]);
    assert!(text.contains("Compatibility stable 0.1.0 → 0.1.0  unchecked: no certificate"), "{text}");
    ok(update(&control, &["leaf", "stable"], &["--apply", review["proposal_digest"].as_str().unwrap()]), "update");

    // The proposed root requires certified updates.
    let root = repos.join("root");
    fs::write(root.join("Kotowari.toml"), format!("[policy]\n{UPDATES}")).unwrap();
    commit(&root, "require certified updates");
    catalog();
    let starting = active(&control);
    let moved = preview(&control, &["root"]);
    assert_eq!(rows(&moved).keys().collect::<Vec<_>>(), ["root"]);
    assert_eq!((&moved["require_certified"], &moved["apply_allowed"]), (&json!(true), &json!(false)));
    // Each refusal points at the deciding declaration and names its endpoint.
    let endpoint = |result: &Run, side: Option<&str>| {
        let refusals = result.messages_of("K0012");
        assert!(!refusals.is_empty(), "{}", result.summary());
        for notes in refusals {
            match side {
                Some(side) => assert!(notes.contains(&format!("declared by the {side} release of the root `root`")), "{notes}"),
                None => assert!(!notes.contains("declared by"), "{notes}"),
            }
        }
    };
    let refusal = update(&control, &["root"], &["--apply", moved["proposal_digest"].as_str().unwrap()]);
    endpoint(&refusal, Some("proposed"));
    not_certified(refusal, &[("root", "unchecked")]);
    assert_eq!(active(&control), starting);

    // The starting root requires them, and the proposed one does not.
    let strict = fetch("strict");
    fs::remove_file(root.join("Kotowari.toml")).unwrap();
    commit(&root, "lift the requirement");
    fs::write(leaf.join("src/leaf.mkt"), "// edited again\n").unwrap();
    commit(&leaf, "edit again");
    catalog();
    let starting = active(&strict);
    let lifted = preview(&strict, &["root"]);
    assert_eq!((&lifted["require_certified"], &lifted["apply_allowed"]), (&json!(true), &json!(false)));
    let refusal = update(&strict, &["root"], &["--apply", lifted["proposal_digest"].as_str().unwrap()]);
    endpoint(&refusal, Some("starting"));
    not_certified(refusal, &[("root", "unchecked")]);
    // A root that does not move applies its own requirement to every changed package.
    let held = preview(&strict, &["leaf"]);
    assert_eq!(rows(&held).keys().collect::<Vec<_>>(), ["leaf"]);
    assert_eq!((&held["require_certified"], &held["apply_allowed"]), (&json!(true), &json!(false)));
    let refusal = update(&strict, &["leaf"], &["--apply", held["proposal_digest"].as_str().unwrap()]);
    endpoint(&refusal, None);
    not_certified(refusal, &[("leaf", "unchecked")]);
    assert_eq!(active(&strict), starting);
}

fn catalog_manifest(name: &str, deps: &[&str]) -> String {
    let mut text = format!(
        "[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2027\"\n[toolchain]\nmakoto = \"0.1.0\"\n[library]\nmodules = [\"{name}\"]\n[dependencies]\n"
    );
    for dep in deps {
        text.push_str(&format!("{dep} = {{ path = \"../{dep}\" }}\n"));
    }
    text
}

/// `require_certified` leaves the preview available (exit 0, `apply_allowed: false`) and
/// refuses the apply with `K0012` before anything is installed. It is hashed into the
/// proposal, does not move the root's policy digest, admits a proposal without rows, and
/// is refused in a verifier policy. A changed starting lock invalidates a reviewed digest.
#[test]
fn require_certified_refuses_the_apply_before_install() {
    let registry = Registry::new("labels-policy");
    let first = vec![
        registry.publish("leaf", "1.0.0", ""),
        registry.publish("other", "1.0.0", ""),
        registry.publish("extra", "1.0.0", ""),
    ];
    registry.write(&first);
    let project = registry.project(
        "project",
        &format!("{}{}{}", range("leaf", "^1"), range("other", "^1"), path("local", "../local")),
        "",
    );
    project.fetch(&registry);
    succeeds(run(&project.root, &["prove"]));
    assert!(project.root.join("Kamotsu.lock").is_file());
    let mut all = first.clone();
    all.extend([registry.publish("leaf", "1.1.0", ""), registry.publish("other", "1.1.0", "")]);
    registry.write(&all);
    let policy = project.root.join("Kotowari.toml");
    let stored = objects(&project.root);

    fs::write(&policy, "[policy]\n").unwrap();
    let open = project.preview(&registry, &["leaf"], &[]);
    assert_eq!((&open["require_certified"], &open["apply_allowed"]), (&json!(false), &json!(true)));
    fs::write(&policy, format!("[policy]\n{UPDATES}")).unwrap();
    let starting = project.locks();
    let review = project.preview(&registry, &["leaf"], &[]);
    assert_eq!((&review["require_certified"], &review["apply_allowed"]), (&json!(true), &json!(false)));
    assert_eq!(review["compatibility"], open["compatibility"]);
    unchecked(&rows(&review)["leaf"], Some("1.0.0"), "1.1.0");
    // The table is not package policy: the root's policy digest does not move.
    assert_eq!(review["editable"][0]["package"], "app");
    assert_eq!(review["editable"][0]["policy"], open["editable"][0]["policy"]);
    assert_ne!(review["proposal_digest"], open["proposal_digest"]);
    assert_eq!(
        review["proposal_digest"],
        proposal_digest(&review, "makoto.source-update.v3", &[])
    );
    let text = project.human(&registry, &["leaf"], &[]);
    for expected in [
        "Compatibility leaf 1.0.0 → 1.1.0  unchecked: no certificate\n",
        "Update policy requires certified compatibility: --apply is refused until every changed package is certified compatible.\n",
    ] {
        assert!(text.contains(expected), "{expected}: {text}");
    }

    let refusal = project.apply(&registry, &["leaf"], &review["proposal_digest"], &[]);
    let notes = refusal.messages_of("K0012");
    not_certified(refusal, &[("leaf", "unchecked")]);
    let row = &rows(&review)["leaf"];
    let closures = format!("closures {} → {}", row["from"].as_str().unwrap(), row["to"].as_str().unwrap());
    assert!(notes[0].contains(&closures) && notes[0].contains("no certificate"), "{notes:?}");
    assert_eq!(project.locks(), starting);
    // The store holds only what the previews fetched to compute the refused proposal.
    let gained: BTreeSet<_> = objects(&project.root).difference(&stored).cloned().collect();
    assert!(gained.is_subset(&named(&review)), "{gained:?} {}", review["pins"]);
    // The digest reviewed without the policy does not bypass it.
    refused(
        project.apply(&registry, &["leaf"], &open["proposal_digest"], &[]),
        &["update proposal differs from reviewed digest"],
    );
    assert_eq!(project.locks(), starting);

    // An introduction alone has no row, so the requirement admits it.
    common::edit(&project.local.join("Kamotsu.toml"), "[dependencies]\n", &format!("[dependencies]\n{}", range("extra", "^1")));
    let introduced = project.reconcile(&registry, &[], &[]);
    assert_eq!(introduced["introduced"], json!(["extra"]));
    assert_eq!(introduced["compatibility"], json!([]));
    assert_eq!((&introduced["require_certified"], &introduced["apply_allowed"]), (&json!(true), &json!(true)));

    // A changed starting lock invalidates a reviewed proposal.
    fs::remove_file(&policy).unwrap();
    let leaf = project.preview(&registry, &["leaf"], &[]);
    project.reconcile(&registry, &["other"], &[]);
    let moved = project.locks();
    refused(
        project.apply(&registry, &["leaf"], &leaf["proposal_digest"], &[]),
        &["update proposal differs from reviewed digest"],
    );
    assert_eq!(project.locks(), moved);

    // The table is checked wherever the file is read, and a verifier cannot use it.
    fs::write(&policy, "[updates]\nrequire = true\n").unwrap();
    refused(project.update(&registry, &["leaf"], &["--preview"]), &["O0003", "require"]);
    let verifier = registry.tmp.path().join("verifier.toml");
    fs::write(&verifier, UPDATES).unwrap();
    let verified = run(&project.root, &["verify", "--unreviewed", "absent.ofuda", "absent", "--policy", verifier.to_str().unwrap()]);
    assert_eq!(verified.code, 1, "{}", verified.summary());
    assert_eq!(verified.errors(), ["O0202"], "{}", verified.summary());

    // `--cert-dir` takes a directory and belongs to update.
    for args in [&["update", "leaf", "--preview", "--cert-dir"][..], &["fetch", "--cert-dir", "certificates"][..]] {
        assert_eq!(run(&project.root, args).code, 2, "{args:?}");
    }
    let explained = ok(run(&project.root, &["explain", "K0012"]), "explain");
    assert!(explained["explanation"].as_str().unwrap().starts_with("K0012: update requires certified compatibility"));
}

/// A pinned registry root `app` that requires certified updates, in two controls with the
/// same lock and objects. A digest previewed in one and applied in the other is refused with
/// `K0012`: both locks keep their bytes, and the only objects the second store gains are the
/// ones the proposal names, fetched to compute it as a preview does.
#[test]
fn a_digest_previewed_in_another_control_is_refused_without_writing_a_lock() {
    let registry = Registry::new("labels-two-controls");
    let leaf = registry.publish("leaf", "1.0.0", "");
    let strict = format!("[policy]\n{UPDATES}");
    let app = registry.release("app", "1.0.0", &range("leaf", "^1"), &[("Kotowari.toml", strict.as_str())]);
    registry.write(&[leaf.clone(), app.clone()]);
    let first = registry.control("first", "app", "1.0.0", &[]);
    let second = registry.control("second", "app", "1.0.0", &[]);
    assert_eq!((active(&first), objects(&first)), (active(&second), objects(&second)));
    let next = registry.publish("leaf", "1.1.0", "");
    let digest = registry.write(&[leaf, app, next.clone()]);
    let index = registry.index.to_str().unwrap();
    let update = |control: &Path, mode: &[&str]| {
        run(control, &[&["update", "leaf", "--index", index, "--expect-index", &digest][..], mode].concat())
    };

    let review = ok(update(&first, &["--preview"]), "update");
    assert_eq!((&review["require_certified"], &review["apply_allowed"]), (&json!(true), &json!(false)));
    assert_eq!(named(&review), BTreeSet::from([next.sha256]));
    let (starting, stored) = (active(&second), objects(&second));
    not_certified(update(&second, &["--apply", review["proposal_digest"].as_str().unwrap()]), &[("leaf", "unchecked")]);
    assert_eq!(active(&second), starting);
    let gained: BTreeSet<_> = objects(&second).difference(&stored).cloned().collect();
    assert!(gained.is_subset(&named(&review)), "{gained:?}");
}

/// After a command, `help` is an operand: `--cert-dir help` and `--cert-dir ./help` name the
/// same directory, for a preview and for an apply. Only in the command position is `help`
/// the help command; `-h` and `--help` print the help anywhere.
#[test]
fn a_certificate_directory_named_help_is_an_operand() {
    let registry = Registry::new("labels-help");
    let records = vec![registry.publish("leaf", "1.0.0", ""), registry.publish("app", "1.0.0", &range("leaf", "^1"))];
    registry.write(&records);
    let controls = ["bare", "dotted"].map(|label| registry.control(label, "app", "1.0.0", &[]));
    let mut all = records.clone();
    all.push(registry.publish("leaf", "1.1.0", ""));
    let digest = registry.write(&all);
    let index = registry.index.to_str().unwrap();
    let update = |control: &Path, mode: &[&str], dir: &str| {
        let args = [&["update", "leaf", "--index", index, "--expect-index", &digest][..], mode, &["--cert-dir", dir]];
        run(control, &args.concat())
    };
    for control in &controls {
        fs::create_dir(control.join("help")).unwrap();
    }
    let starting = active(&controls[0]);

    let review = ok(update(&controls[0], &["--preview"], "help"), "update");
    assert_eq!(ok(update(&controls[1], &["--preview"], "./help"), "update"), review);
    let id = review["proposal_digest"].as_str().unwrap();
    let applied = ok(update(&controls[0], &["--apply", id], "help"), "update");
    assert_eq!(applied["applied"], true);
    assert_eq!(ok(update(&controls[1], &["--apply", id], "./help"), "update"), applied);
    assert_ne!(active(&controls[0]), starting);
    assert_eq!(active(&controls[0]), active(&controls[1]));
    for args in [&["help"][..], &["-h"], &["--help"], &["update", "leaf", "--help"]] {
        let text = human(&controls[0], args);
        assert!(text.starts_with("kamotsu — the Makoto build tool"), "{args:?}: {text}");
    }
}

/// An invalid `[updates]` table of an editable root refuses the update with the diagnostic
/// `check` reports, code and location included, in JSON and in human output: an unknown key,
/// a value that is not a Boolean, and a file that is not UTF-8.
#[test]
fn an_invalid_updates_table_keeps_its_diagnostic() {
    let registry = Registry::new("labels-invalid-updates");
    let leaf = registry.publish("leaf", "1.0.0", "");
    registry.write(std::slice::from_ref(&leaf));
    let project = registry.project("project", &range("leaf", "^1"), "");
    project.fetch(&registry);
    let digest = registry.write(&[leaf, registry.publish("leaf", "1.1.0", "")]);
    let diagnostics = |result: &Run| -> Vec<Value> {
        result
            .messages
            .iter()
            .filter(|m| m["kind"] == "diagnostic")
            .map(|m| json!([m["code"], m["message"], m["location"]]))
            .collect()
    };
    let starting = project.locks();
    for (bytes, code, line) in [
        (&b"[updates]\nfuture_key = true\n"[..], "O0003", json!(2)),
        (b"[updates]\nrequire_certified = 1\n", "O0004", json!(2)),
        (b"[updates]\n\xff = true\n", "K0003", Value::Null),
    ] {
        fs::write(project.root.join("Kotowari.toml"), bytes).unwrap();
        let checked = run(&project.root, &["check"]);
        assert_eq!(checked.code, 1, "{}", checked.summary());
        let update = project.update(&registry, &["leaf"], &["--preview"]);
        let found = diagnostics(&update);
        assert_eq!(found, diagnostics(&checked), "{}", update.summary());
        assert_eq!(found.len(), 1, "{}", update.summary());
        assert_eq!(found[0][0], code);
        if line.is_null() {
            assert_eq!(found[0][1], "`Kotowari.toml` is not UTF-8 (invalid byte at offset 10)");
            assert_eq!(found[0][2], Value::Null);
        } else {
            assert_eq!((&found[0][2]["file"], &found[0][2]["line"]), (&json!("Kotowari.toml"), &line));
        }
        refused(update, &[code]);
        assert_eq!(project.locks(), starting);
    }
    fs::write(project.root.join("Kotowari.toml"), "[updates]\nrequire_certified = 1\n").unwrap();
    let index = registry.index.to_str().unwrap();
    let text = human_refused(&project.root, &["update", "leaf", "--index", index, "--expect-index", &digest, "--preview"]);
    assert!(text.contains("error[O0004]: `updates.require_certified` must be a Boolean"), "{text}");
    assert!(text.contains("--> Kotowari.toml:2:21"), "{text}");
    assert!(!text.contains("K0003"), "{text}");
}

// ---- With certificates from `kamotsu compat` ------------------------------------------------

/// A sealed library function with its contract and examples, as the policy requires,
/// after `comment`.
fn value(comment: &str) -> Vec<(String, String)> {
    vec![
        ("src/leaf.mkt".into(), format!("{comment}pub fn value() -> u8 {{ 1 }}\n")),
        (
            "src/leaf.spec.mkt".into(),
            "pub fn value() -> u8 ensures result == 1;\nexample value() == 1;\nexample value() != 9;\n".into(),
        ),
    ]
}

fn leaf(registry: &Registry, version: &str, deps: &str, files: &[(String, String)]) -> Record {
    let files: Vec<_> = files.iter().map(|(p, t)| (p.as_str(), t.as_str())).collect();
    registry.release("leaf", version, deps, &files)
}

/// Certify the pair of pinned control directories for `subject` into `certs`.
fn certify(old: &Path, new: &Path, subject: &str, certs: &Path) -> Run {
    run(
        old,
        &[
            "compat",
            "--from",
            old.to_str().unwrap(),
            "--to",
            new.to_str().unwrap(),
            "--subject",
            subject,
            "--cert-dir",
            certs.to_str().unwrap(),
        ],
    )
}

fn hex(digest: &Value) -> String {
    digest.as_str().unwrap().strip_prefix("sha256:").unwrap().to_owned()
}

/// The three labels from the certificates of the actual pair, the policy refusing a
/// certified incompatible update before install, with an unchecked row beside it, each at
/// the root's declaration, and applying a certified compatible one, and a certificate
/// removed between preview and apply.
#[test]
fn preview_replays_actual_pair() {
    let registry = Registry::new("labels-actual-pair");
    let v1 = leaf(&registry, "1.0.0", "", &value(""));
    let other = registry.publish("other", "1.0.0", "");
    registry.write(&[v1.clone(), other.clone()]);
    let project = registry.project("project", &format!("{}{}", range("leaf", "^1"), range("other", "^1")), "");
    project.fetch(&registry);
    let v11 = leaf(&registry, "1.1.0", "", &value("// The same function.\n"));
    let v12 = registry.publish("leaf", "1.2.0", "");
    let next = registry.publish("other", "1.1.0", "");
    let digest = registry.write(&[v1, v11, v12, other, next]);
    let certs = registry.tmp.path().join("certificates");
    let cert_dir = ["--cert-dir", certs.to_str().unwrap()];
    let old = registry.control("leaf-1.0.0", "leaf", "1.0.0", &[]);
    let same = registry.control("leaf-1.1.0", "leaf", "1.1.0", &[]);
    let broken = registry.control("leaf-1.2.0", "leaf", "1.2.0", &[]);
    let green = certify(&old, &same, "leaf", &certs);
    assert_eq!(green.code, 0, "{}", green.summary());
    let green = green.record("compat").unwrap().clone();
    assert_eq!(green["verdict"], "compatible");
    let red = certify(&old, &broken, "leaf", &certs);
    assert_eq!(red.code, 1, "{}", red.summary());
    let red = red.record("compat").unwrap().clone();
    assert_eq!(red["verdict"], "incompatible");

    // Without the certificate directory, the default one holds nothing.
    let plain = project.preview(&registry, &["leaf"], &["--pin", "leaf=1.1.0"]);
    assert_eq!(rows(&plain)["leaf"]["label"], "unchecked");
    assert_eq!(rows(&plain)["leaf"]["from"], green["from"]);
    assert_eq!(rows(&plain)["leaf"]["to"], green["to"]);

    fs::write(project.root.join("Kotowari.toml"), format!("[policy]\n{UPDATES}")).unwrap();
    let starting = project.locks();
    let incompatible = [&["--pin", "leaf=1.2.0"][..], &cert_dir].concat();
    let review = project.preview(&registry, &["leaf"], &incompatible);
    let row = &rows(&review)["leaf"];
    assert_eq!(row["label"], "certified_incompatible");
    assert_eq!(row["certificate"], red["certificate"]);
    assert_eq!((&row["from"], &row["to"]), (&red["from"], &red["to"]));
    assert_eq!(row["reason"], Value::Null);
    assert_eq!(review["apply_allowed"], false);
    let text = project.human(&registry, &["leaf"], &incompatible);
    assert!(text.contains("Compatibility leaf 1.0.0 → 1.2.0  certified incompatible by certificate sha256:"), "{text}");
    not_certified(
        project.apply(&registry, &["leaf"], &review["proposal_digest"], &incompatible),
        &[("leaf", "certified incompatible")],
    );
    assert_eq!(project.locks(), starting);

    // A certified incompatible and an unchecked row: one `K0012` each, both at the root's
    // `require_certified` (line 3), in JSON (`not_certified`) and in human output.
    let mixed = project.preview(&registry, &["leaf", "other"], &incompatible);
    let labels: Vec<_> = rows(&mixed).into_iter().map(|(name, row)| (name, row["label"].clone())).collect();
    assert_eq!(labels, [("leaf".to_owned(), json!("certified_incompatible")), ("other".to_owned(), json!("unchecked"))]);
    let id = mixed["proposal_digest"].as_str().unwrap();
    not_certified(
        project.apply(&registry, &["leaf", "other"], &mixed["proposal_digest"], &incompatible),
        &[("leaf", "certified incompatible"), ("other", "unchecked")],
    );
    let index = registry.index.to_str().unwrap();
    let args = [&["update", "leaf", "other", "--index", index, "--expect-index", &digest, "--apply", id][..], &incompatible[..]].concat();
    let text = human_refused(&project.root, &args);
    assert_eq!(text.matches("error[K0012]: update requires certified compatibility for ").count(), 2, "{text}");
    assert_eq!(text.matches("--> Kotowari.toml:3:1").count(), 2, "{text}");
    assert_eq!(project.locks(), starting);

    let compatible = [&["--pin", "leaf=1.1.0"][..], &cert_dir].concat();
    let review = project.preview(&registry, &["leaf"], &compatible);
    let row = &rows(&review)["leaf"];
    assert_eq!(row["label"], "certified_compatible");
    assert_eq!(row["certificate"], green["certificate"]);
    assert_eq!(review["apply_allowed"], true);
    let text = project.human(&registry, &["leaf"], &compatible);
    assert!(text.contains("Compatibility leaf 1.0.0 → 1.1.0  certified compatible by certificate sha256:"), "{text}");
    assert!(text.contains("every changed package is certified compatible"), "{text}");

    // A certificate removed between preview and apply: the recomputed label differs.
    let pair = certs.join(hex(&row["from"])).join(hex(&row["to"]));
    let aside = registry.tmp.path().join("aside");
    fs::rename(&pair, &aside).unwrap();
    refused(
        project.apply(&registry, &["leaf"], &review["proposal_digest"], &compatible),
        &["update proposal differs from reviewed digest"],
    );
    assert_eq!(project.locks(), starting);
    fs::rename(&aside, &pair).unwrap();
    let applied = ok(project.apply(&registry, &["leaf"], &review["proposal_digest"], &compatible), "update");
    assert_eq!(applied["applied"], true);
    let replay = ok(run(&project.root, &["fetch"]), "fetch");
    assert_eq!(replay["registry"]["versions"], json!({"leaf":"1.1.0", "other":"1.0.0"}));
}

/// A certificate for the same two releases of the subject over another transitive
/// selection is not the actual pair, even copied into the actual pair's directory; the
/// certificate of the actual pair labels it.
#[test]
fn a_certificate_over_another_transitive_selection_leaves_the_pair_unchecked() {
    let registry = Registry::new("labels-transitive");
    let base = registry.publish("base", "1.0.0", "");
    let v1 = leaf(&registry, "1.0.0", &range("base", "^1"), &value(""));
    registry.write(&[base.clone(), v1.clone()]);
    let project = registry.project("project", &range("leaf", "^1"), "");
    project.fetch(&registry);
    let next_base = registry.release("base", "1.1.0", "", &[("src/base.mkt", "// newer\n")]);
    let v11 = leaf(&registry, "1.1.0", &range("base", "^1"), &value("// The same function.\n"));
    registry.write(&[base, next_base, v1, v11]);
    let certs = registry.tmp.path().join("certificates");
    let cert_dir = ["--cert-dir", certs.to_str().unwrap()];

    // The maintainer's control directories select base 1.1.0; the consumer holds 1.0.0.
    let old = registry.control("leaf-1.0.0", "leaf", "1.0.0", &[]);
    let new = registry.control("leaf-1.1.0", "leaf", "1.1.0", &[]);
    let other = certify(&old, &new, "leaf", &certs);
    assert_eq!(other.code, 0, "{}", other.summary());
    let other = other.record("compat").unwrap().clone();
    let review = project.preview(&registry, &["leaf"], &cert_dir);
    assert_eq!(review["versions"], json!([{"package":"leaf","old":"1.0.0","new":"1.1.0"}]));
    let row = rows(&review)["leaf"].clone();
    assert_eq!(row["label"], "unchecked");
    assert_ne!(row["from"], other["from"]);
    assert_ne!(row["to"], other["to"]);

    // Copied into the actual pair's directory, it still does not replay for that pair.
    let source = certs.join(hex(&other["from"])).join(hex(&other["to"]));
    common::copy_dir(&source, &certs.join(hex(&row["from"])).join(hex(&row["to"])));
    let copied = project.preview(&registry, &["leaf"], &cert_dir);
    assert_eq!(rows(&copied)["leaf"]["label"], "unchecked");
    assert_eq!(rows(&copied)["leaf"]["from"], row["from"]);

    // The control directories of the actual selection give the certificate that labels it.
    fs::remove_dir_all(certs.join(hex(&row["from"]))).unwrap();
    let pinned = ["--pin", "base=1.0.0"];
    let old = registry.control("leaf-1.0.0-base-1.0.0", "leaf", "1.0.0", &pinned);
    let new = registry.control("leaf-1.1.0-base-1.0.0", "leaf", "1.1.0", &pinned);
    let actual = certify(&old, &new, "leaf", &certs);
    assert_eq!(actual.code, 0, "{}", actual.summary());
    let actual = actual.record("compat").unwrap().clone();
    assert_eq!((&actual["from"], &actual["to"]), (&row["from"], &row["to"]));
    let labeled = project.preview(&registry, &["leaf"], &cert_dir);
    assert_eq!(rows(&labeled)["leaf"]["label"], "certified_compatible");
    assert_eq!(rows(&labeled)["leaf"]["certificate"], actual["certificate"]);
}
