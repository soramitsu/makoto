//! A release of an editable root with registry dependencies is a version 3 Ofuda. It binds
//! the digest of the format 3 source lock and is verified in place, in a checkout that has
//! that lock and its objects; every other source selection is refused before compilation.
mod common;

use common::{kamotsu_without_lean as run, Dir, Run};
use makoto_base::{digest, DigestKind};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

const LOCK: &str = "Kamotsu.sources.lock";
const LOCAL: &str = "local = {path = '../local'}\n";
const LEAF: &str = "leaf = {registry = 'example', version = '^1'}\n";
const README: &str = "tracked documentation\n";

fn manifest(name: &str, version: &str, deps: &str) -> String {
    format!(
        "[package]\nname = '{name}'\nversion = '{version}'\nedition = '2027'\n\
         [toolchain]\nmakoto = '0.1.0'\nproof_profile = 'makoto-linear/3'\n\
         [library]\nmodules = ['{name}']\n[dependencies]\n{deps}"
    )
}

/// A library whose one public function has a contract and two examples, so that a release
/// carries obligations and evidence from every package of the graph.
fn library(dir: &Path, name: &str, version: &str, deps: &str) {
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::write(dir.join("Kamotsu.toml"), manifest(name, version, deps)).unwrap();
    fs::write(dir.join(format!("src/{name}.mkt")), format!("pub fn {name}_value() -> u8 {{ 12 }}\n")).unwrap();
    fs::write(
        dir.join(format!("src/{name}.spec.mkt")),
        format!("pub fn {name}_value() -> u8 ensures result == 12;\nexample {name}_value() == 12;\nexample {name}_value() != 11;\n"),
    )
    .unwrap();
}

fn git(dir: &Path, args: &[&str]) -> String {
    let output = Command::new("git")
        .current_dir(dir)
        .args(["-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid"])
        .args(["-c", "core.hooksPath=/dev/null", "-c", "commit.gpgsign=false"])
        .args(args)
        .output()
        .unwrap();
    assert!(output.status.success(), "git {args:?}: {}", String::from_utf8_lossy(&output.stderr));
    String::from_utf8(output.stdout).unwrap().trim_end().to_owned()
}

#[derive(Clone)]
struct Record {
    revision: String,
    sha256: String,
}

impl Record {
    fn fields(&self) -> String {
        format!(
            "url = \"https://github.com/example/leaf.git\"\nrevision = \"{}\"\nsha256 = \"{}\"\n",
            self.revision, self.sha256
        )
    }
}

/// Commit leaf 1.0.0 with this tracked README. The index's tracked-file hash covers the
/// README, which the compiler never reads.
fn publish(repos: &Path, readme: &str) -> Record {
    let dir = repos.join("leaf");
    if !dir.exists() {
        fs::create_dir_all(&dir).unwrap();
        git(&dir, &["init", "--quiet", "--object-format=sha1"]);
        git(&dir, &["remote", "add", "origin", "https://github.com/example/leaf.git"]);
    }
    library(&dir, "leaf", "1.0.0", "");
    fs::write(dir.join("README"), readme).unwrap();
    git(&dir, &["add", "--all"]);
    git(&dir, &["commit", "--quiet", "-m", "1.0.0"]);
    let mut hash = Sha256::new();
    for line in git(&dir, &["ls-files", "--stage"]).lines() {
        let (metadata, path) = line.split_once('\t').unwrap();
        hash.update(metadata.split_once(' ').unwrap().0);
        hash.update(b" ");
        hash.update(path);
        hash.update(b"\0");
        hash.update(Sha256::digest(fs::read(dir.join(path)).unwrap()));
    }
    Record { sha256: format!("{:x}", hash.finalize()), revision: git(&dir, &["rev-parse", "HEAD"]) }
}

struct Fixture {
    tmp: Dir,
    repos: PathBuf,
    /// The first checkout's editable root; its path dependency is `../local`.
    root: PathBuf,
    leaf: Record,
    /// The first checkout's index and its digest.
    index: (PathBuf, String),
}

impl Fixture {
    /// A format 3 root `app` with the path dependency `local`, which requires `leaf` from
    /// the registry; leaf 1.0.0 is selected.
    fn new(label: &str) -> Self {
        let tmp = Dir::new(label);
        let repos = tmp.path().join("registry");
        fs::create_dir(&repos).unwrap();
        let leaf = publish(&repos, README);
        let mut f = Self { root: PathBuf::new(), index: (PathBuf::new(), String::new()), tmp, repos, leaf };
        f.index = f.write_index("index.toml", &[(&f.leaf, "")]);
        f.root = f.checkout("first", &f.index);
        f
    }

    /// Write an index of leaf 1.0.0 records (each with extra fields) and return its digest.
    fn write_index(&self, file: &str, records: &[(&Record, &str)]) -> (PathBuf, String) {
        let path = self.repos.join(file);
        let mut text = "format = 1\nregistry = 'example'\n".to_owned();
        for (record, extra) in records {
            text.push_str(&format!("[[packages]]\nname = 'leaf'\nversion = '1.0.0'\n{}{extra}", record.fields()));
        }
        fs::write(&path, text).unwrap();
        let digest = ok(run(&self.repos, &["registry", "digest", path.to_str().unwrap()]), "registry-index")["index_digest"]
            .as_str()
            .unwrap()
            .to_owned();
        (path, digest)
    }

    /// The same editable sources in `<name>/app` and `<name>/local`, selected from `index`.
    fn checkout(&self, name: &str, index: &(PathBuf, String)) -> PathBuf {
        let root = self.tmp.path().join(name).join("app");
        library(&root, "app", "1.0.0", LOCAL);
        library(&root.with_file_name("local"), "local", "1.0.0", LEAF);
        ok(run(&root, &["fetch", "--index", index.0.to_str().unwrap(), "--expect-index", &index.1]), "fetch");
        root
    }
}

fn ok(result: Run, kind: &str) -> Value {
    assert_eq!(result.code, 0, "{}\n{}", result.summary(), result.stderr);
    result.record(kind).unwrap_or_else(|| panic!("missing {kind}: {}", result.summary())).clone()
}

/// The canonical source lock digest of a checkout, as `fetch` reports it.
fn lock_digest(root: &Path) -> String {
    digest(DigestKind::Source, &fs::read(root.join(LOCK)).unwrap()).to_string()
}

struct Release {
    record: Value,
    ofuda: PathBuf,
    artifact: PathBuf,
    statuses: Vec<String>,
}

impl Release {
    fn certificate(&self) -> Value {
        serde_json::from_slice(&fs::read(&self.ofuda).unwrap()).unwrap()
    }
}

/// Release in `root` and return the files of the immutable generation.
fn release(root: &Path, args: &[&str]) -> Release {
    let result = run(root, &[&["build", "--release", "--unreviewed"], args].concat());
    let statuses = statuses(&result);
    let record = ok(result, "release");
    let generation = PathBuf::from(record["generation"].as_str().unwrap());
    let name = record["package"].as_str().unwrap().to_owned();
    Release { ofuda: generation.join(format!("{name}.ofuda")), artifact: generation.join(&name), record, statuses }
}

fn verify(dir: &Path, release: &Release, extra: &[&str]) -> Run {
    let args = [&["verify", "--unreviewed", release.ofuda.to_str().unwrap(), release.artifact.to_str().unwrap()], extra].concat();
    run(dir, &args)
}

fn accepted(result: Run) {
    assert_eq!(ok(result, "verify")["outcome"], "accepted");
}

fn statuses(result: &Run) -> Vec<String> {
    result
        .messages
        .iter()
        .filter(|m| m["kind"] == "status")
        .map(|m| format!("{} {}", m["component"].as_str().unwrap(), m["message"].as_str().unwrap()))
        .collect()
}

/// Refused at `step`, by a diagnostic that contains every part of `expected`.
fn refused_at(result: &Run, step: u8, expected: &[&str]) {
    let summary = result.summary();
    assert_eq!(result.code, 1, "expected a refusal: {summary}");
    let note = format!("refused at verification step {step}");
    let first = result
        .messages
        .iter()
        .find(|m| m["kind"] == "diagnostic" && m["severity"] == "error")
        .unwrap_or_else(|| panic!("no error: {summary}"));
    assert!(first["notes"].as_array().unwrap().iter().any(|n| n == note.as_str()), "{summary}");
    let reasons = result.messages_of(first["code"].as_str().unwrap()).join("\n");
    for part in expected {
        assert!(reasons.contains(part), "missing {part:?} in {summary}");
    }
}

/// Refused at step 2 before the package was loaded: nothing was compiled or replayed.
fn refused_before_compilation(result: &Run, expected: &[&str]) {
    refused_at(result, 2, expected);
    for line in statuses(result) {
        assert!(
            !line.contains("inventoried") && !line.contains("loading the editable root") && !line.starts_with("Makotoc") && !line.starts_with("Saniwa"),
            "{line}\n{}",
            result.summary()
        );
    }
}

fn entries(dir: &Path) -> BTreeSet<String> {
    fs::read_dir(dir).unwrap().map(|e| e.unwrap().file_name().into_string().unwrap()).collect()
}

#[test]
fn a_format_three_release_is_version_three_has_no_sidecar_and_verifies_in_place() {
    let f = Fixture::new("editable-release-round-trip");
    let lock = lock_digest(&f.root);
    let first = release(&f.root, &[]);
    assert!(
        first.statuses.iter().any(|s| s.starts_with("Ofuda ") && s.contains(&format!("version 3 binds source lock {lock}; verify it in place in "))),
        "{:?}",
        first.statuses
    );
    assert!(first.record["obligations"].as_u64().unwrap() >= 6, "{}", first.record);
    assert_eq!(first.record["source_lock"], lock.as_str());
    let generation = first.ofuda.parent().unwrap();
    assert_eq!(entries(generation), BTreeSet::from(["app".into(), "app.ofuda".into(), "app.evidence".into()]));

    let certificate = first.certificate();
    assert_eq!(certificate["ofuda"], 3);
    assert_eq!(certificate["sources"]["lock"], lock.as_str());
    let decoded = ofuda::read_ofuda(&fs::read(&first.ofuda).unwrap()).unwrap();
    assert_eq!(decoded.sources.mode, ofuda::ofuda::SourceMode::EditableRegistry(lock.parse().unwrap()));
    let files: BTreeSet<_> = decoded.sources.files.iter().map(|f| f.path.as_str()).collect();
    for path in ["src/app.mkt", "src/local.mkt", "src/leaf.mkt", "dependencies/local/Kamotsu.toml", "dependencies/leaf/Kamotsu.toml"] {
        assert!(files.contains(path), "{path} in {files:?}");
    }

    let verified = verify(&f.root, &first, &[]);
    assert!(statuses(&verified).iter().any(|s| s.contains("is the certificate's source lock")), "{:?}", statuses(&verified));
    accepted(verified);
    accepted(verify(&f.root, &first, &["--expect-source-lock", &lock]));
    let other = format!("sha256:{}", "0".repeat(64));
    refused_before_compilation(&verify(&f.root, &first, &["--expect-source-lock", &other]), &[&lock, &other, "--expect-source-lock"]);

    let locked = release(&f.root, &["--locked"]);
    assert_eq!(locked.record["ofuda"], first.record["ofuda"]);
    assert_eq!(locked.record, first.record);
    assert_eq!(fs::read(&locked.ofuda).unwrap(), fs::read(&first.ofuda).unwrap());
}

#[test]
fn another_commit_of_the_same_version_with_the_same_linked_inputs_is_refused_before_compilation() {
    let f = Fixture::new("editable-release-other-commit");
    let first = release(&f.root, &[]);
    let readme = publish(&f.repos, "revised documentation\n");
    assert_ne!(readme.revision, f.leaf.revision);
    let index = f.write_index("revised.toml", &[(&readme, "")]);
    let second = f.checkout("second", &index);
    let (one, two) = (lock_digest(&f.root), lock_digest(&second));
    assert_ne!(one, two);
    let parse = |root: &Path| -> toml::Table { toml::from_str(&fs::read_to_string(root.join(LOCK)).unwrap()).unwrap() };
    assert_eq!(parse(&f.root)["registry"]["versions"], parse(&second)["registry"]["versions"]);

    // Both checkouts link the same bytes: only the selection tells the releases apart.
    let other = release(&second, &[]);
    let (a, b) = (first.certificate(), other.certificate());
    assert_eq!(a["sources"]["tree"], b["sources"]["tree"]);
    assert_eq!(a["sources"]["files"], b["sources"]["files"]);
    assert_eq!((a["sources"]["lock"].as_str(), b["sources"]["lock"].as_str()), (Some(one.as_str()), Some(two.as_str())));

    let refused = verify(&second, &first, &[]);
    refused_before_compilation(&refused, &[&format!("the project selects source lock {two} ("), LOCK, &format!("), but the certificate binds {one}")]);
    accepted(verify(&f.root, &first, &[]));
}

#[test]
fn the_same_pins_under_another_index_digest_are_refused_before_compilation() {
    let f = Fixture::new("editable-release-other-index");
    let first = release(&f.root, &[]);
    let index = f.write_index("advised.toml", &[(&f.leaf, "advisory = 'review the README'\n")]);
    assert_ne!(index.1, f.index.1);
    let third = f.checkout("third", &index);
    let parse = |root: &Path| -> toml::Table { toml::from_str(&fs::read_to_string(root.join(LOCK)).unwrap()).unwrap() };
    assert_eq!(parse(&f.root)["packages"], parse(&third)["packages"]);
    assert_ne!(parse(&f.root)["registry"]["index_digest"], parse(&third)["registry"]["index_digest"]);
    let (one, three) = (lock_digest(&f.root), lock_digest(&third));
    refused_before_compilation(&verify(&third, &first, &[]), &[&format!("the project selects source lock {three} ("), LOCK, &format!("), but the certificate binds {one}")]);
}

#[test]
fn a_missing_lock_or_a_pinned_lock_of_the_same_packages_is_refused_before_compilation() {
    let f = Fixture::new("editable-release-lock-format");
    let first = release(&f.root, &[]);
    let bound = lock_digest(&f.root);
    let lock = f.root.join(LOCK);
    let intact = fs::read(&lock).unwrap();
    fs::remove_file(&lock).unwrap();
    refused_before_compilation(&verify(&f.root, &first, &[]), &[LOCK, "does not exist", "version 3", &bound]);

    for format in [1, 2] {
        let selection = if format == 1 {
            String::new()
        } else {
            format!("\n[registry]\nname = \"example\"\nindex_digest = \"{}\"\nroot_requirement = \"^1\"\n\n[registry.versions]\nleaf = \"1.0.0\"\n", f.index.1)
        };
        let pinned = format!("format = {format}\nroot = \"leaf\"\n\n[packages.leaf]\n{}\n[edges.leaf]\n{selection}", f.leaf.fields());
        fs::write(&lock, &pinned).unwrap();
        let local = digest(DigestKind::Source, pinned.as_bytes()).to_string();
        refused_before_compilation(&verify(&f.root, &first, &[]), &[LOCK, "format 1 or 2", &local, &bound]);
    }
    fs::write(&lock, intact).unwrap();
    accepted(verify(&f.root, &first, &[]));
}

#[test]
fn version_one_and_version_two_certificates_are_refused_in_a_format_three_root() {
    let f = Fixture::new("editable-release-other-versions");
    let lock = lock_digest(&f.root);

    // The same packages as a path-only project: a version 1 certificate.
    let paths = f.tmp.path().join("paths/app");
    library(&paths, "app", "1.0.0", LOCAL);
    library(&paths.with_file_name("local"), "local", "1.0.0", "leaf = {path = '../leaf'}\n");
    library(&paths.with_file_name("leaf"), "leaf", "1.0.0", "");
    let editable = release(&paths, &[]);
    assert_eq!(editable.certificate()["ofuda"], 1);
    assert!(editable.certificate()["sources"].get("lock").is_none());
    assert!(editable.record.get("source_lock").is_none());
    accepted(verify(&paths, &editable, &[]));
    refused_before_compilation(&verify(&f.root, &editable, &[]), &[&lock, LOCK, "version 1 certificate does not bind"]);

    // leaf as a fully pinned root: a version 2 certificate with its sidecar.
    let control = f.tmp.path().join("pinned");
    fs::create_dir(&control).unwrap();
    let (index, index_digest) = &f.index;
    let fetched = ok(
        run(&control, &["fetch", "--index", index.to_str().unwrap(), "--expect-index", index_digest, "--root", "leaf", "--version", "^1"]),
        "fetch",
    );
    let pinned_lock = fetched["source_lock"].as_str().unwrap().to_owned();
    // A version 1 certificate is refused beside any source lock, a pinned one included.
    refused_before_compilation(&verify(&control, &editable, &[]), &[&pinned_lock, LOCK, "version 1 certificate does not bind"]);
    let pinned = release(&control, &[]);
    assert_eq!(pinned.certificate()["ofuda"], 2);
    assert_eq!(pinned.record["source_lock"], pinned_lock.as_str());
    assert!(entries(pinned.ofuda.parent().unwrap()).contains("leaf.sources"));
    refused_before_compilation(
        &verify(&f.root, &pinned, &[]),
        &[&format!("the project selects source lock {lock}, but the certificate binds {pinned_lock}")],
    );
}

#[test]
fn a_changed_editable_source_is_refused_at_comparison_and_a_changed_object_at_load() {
    let f = Fixture::new("editable-release-tampering");
    let first = release(&f.root, &[]);
    let source = f.root.with_file_name("local").join("src/local.mkt");
    let original = fs::read(&source).unwrap();
    fs::write(&source, [original.as_slice(), b"// edited after the release\n"].concat()).unwrap();
    refused_at(&verify(&f.root, &first, &[]), 4, &["sources"]);
    fs::write(&source, original).unwrap();
    accepted(verify(&f.root, &first, &[]));

    let readme = f.root.join("objects").join(&f.leaf.sha256).join("README");
    fs::write(&readme, "different documentation\n").unwrap();
    let refused = verify(&f.root, &first, &[]);
    refused_at(&refused, 2, &["leaf", "SHA-256"]);
    assert!(!statuses(&refused).iter().any(|s| s.contains("inventoried")), "{}", refused.summary());
}

#[test]
fn native_qualifications_never_pass_without_their_prerequisite() {
    common::assert_native_qualifications(&["a_binary_root_releases_and_verifies_in_place"]);
}

#[test]
#[ignore = "requires the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn a_binary_root_releases_and_verifies_in_place() {
    common::require_native_tools();
    let f = Fixture::new("editable-release-binary");
    for file in ["src/app.mkt", "src/app.spec.mkt"] {
        fs::remove_file(f.root.join(file)).unwrap();
    }
    fs::write(f.root.join("src/main.mkt"), "fn main() {}\n").unwrap();
    let text = manifest("app", "1.0.0", LOCAL).replace("[library]\nmodules = ['app']\n", "");
    fs::write(f.root.join("Kamotsu.toml"), text).unwrap();
    let binary = release(&f.root, &[]);
    let certificate = binary.certificate();
    assert_eq!((certificate["ofuda"].as_i64(), certificate["package"]["kind"].as_str()), (Some(3), Some("bin")));
    assert_eq!(certificate["sources"]["lock"], lock_digest(&f.root).as_str());
    assert!(!entries(binary.ofuda.parent().unwrap()).contains("app.sources"));
    accepted(verify(&f.root, &binary, &[]));
    assert_eq!(release(&f.root, &["--locked"]).record, binary.record);
}
