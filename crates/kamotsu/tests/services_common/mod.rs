//! Helpers of the services-profile tests (`services_*.rs`, kotowari/09-services.md §4 and §7):
//! copies of the 0.2 acceptance packages and soundness fixtures, `<-` markers in fixture
//! sources, and the outcomes those tests assert (front-end refusal at a line, exactly the
//! stated open obligations, acceptance).
//!
//! Obligation ids have the form `<module>::<item>#s<site>.<class>.<n>` (ch. 03 §3.1). Site
//! numbers depend on lowering details that the spec does not fix for a given source, so the
//! tests identify an obligation by its item, its class and the source line of its span.
#![allow(dead_code)]

use crate::common::*;
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

/// `tests/fixtures/services/<name>`.
pub fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/services").join(name)
}

/// `examples/0.2/<name>`.
pub fn acceptance(name: &str) -> PathBuf {
    repo().join("examples/0.2").join(name)
}

/// A scratch copy of a package directory (manifest, policy, lock, `src/`, `proofs/`), so
/// that a lock, a target directory or a mutant never touches the source tree.
pub fn package_copy(src: &Path, name: &str) -> Dir {
    let d = Dir::new(name);
    copy_package(src, d.path());
    assert!(d.path().join("Kamotsu.toml").is_file(), "`{}` has no manifest", src.display());
    d
}

/// A scratch copy of a soundness fixture.
pub fn fixture_copy(name: &str) -> Dir {
    package_copy(&fixture(name), name)
}

/// A scratch copy of an acceptance package, with its path dependencies copied beside it
/// under their own names so that relative `path = "../x"` entries keep resolving. The
/// returned path is the package itself.
pub fn acceptance_copy(name: &str, deps: &[&str]) -> (Dir, PathBuf) {
    let d = Dir::new(name);
    for dep in deps {
        std::fs::create_dir_all(d.path().join(dep)).unwrap();
        copy_package(&acceptance(dep), &d.path().join(dep));
    }
    let pkg = d.path().join(name);
    std::fs::create_dir_all(&pkg).unwrap();
    copy_package(&acceptance(name), &pkg);
    (d, pkg)
}

/// The 1-based line of `file` that contains `needle`, which must occur on exactly one line.
pub fn line_of(file: &Path, needle: &str) -> usize {
    let text = std::fs::read_to_string(file).unwrap_or_else(|e| panic!("{}: {e}", file.display()));
    let hits: Vec<usize> = text.lines().enumerate().filter(|(_, l)| l.contains(needle)).map(|(i, _)| i + 1).collect();
    assert_eq!(hits.len(), 1, "`{needle}` must occur on exactly one line of {}: lines {hits:?}", file.display());
    hits[0]
}

/// The line of a fixture's `src/main.mkt` that carries the marker `// <- <what>`.
pub fn marked(pkg: &Path, what: &str) -> usize {
    line_of(&pkg.join("src/main.mkt"), &format!("// <- {what}"))
}

/// `kamotsu --message-format json <args>` with two prover jobs (the host is shared) and
/// the Lean installation hidden: under `makoto-linear/4` every outcome these tests assert
/// must hold without Lean (09 §7 item 4).
pub fn k(pkg: &Path, args: &[&str]) -> Run {
    let jobs = std::env::var("KAMOTSU_JOBS").unwrap_or_else(|_| "2".to_string());
    let missing = pkg.join("absent-elan");
    assert!(!missing.exists());
    kamotsu_env(pkg, args, &[("KAMOTSU_JOBS", jobs.as_str()), ("ELAN_HOME", missing.to_str().unwrap())])
}

/// One obligation record of `kamotsu prove`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Goal {
    pub item: String,
    pub class: String,
    pub file: String,
    pub line: usize,
    pub status: String,
    pub id: String,
}

/// The item of an obligation id: between the first `::` and the last `#`. (Instance and
/// synthetic names such as `{fn#0123456789abcdef}::call` contain `#` and `::` themselves.)
pub fn item_of(id: &str) -> String {
    let start = id.find("::").map(|i| i + 2).unwrap_or(0);
    let end = id.rfind('#').unwrap_or(id.len());
    id[start..end.max(start)].to_string()
}

/// Every obligation record of a run.
pub fn goals(r: &Run) -> Vec<Goal> {
    r.messages
        .iter()
        .filter(|m| m["kind"] == "obligation")
        .map(|m| {
            let id = m["id"].as_str().unwrap_or("").to_string();
            let span = m["span"].as_str().unwrap_or("");
            let mut parts = span.rsplitn(3, ':');
            let _col = parts.next();
            let line = parts.next().and_then(|l| l.parse().ok()).unwrap_or(0);
            let file = parts.next().unwrap_or("").to_string();
            Goal {
                item: item_of(&id),
                class: m["class"].as_str().unwrap_or("").to_string(),
                file,
                line,
                status: m["status"].as_str().unwrap_or("").to_string(),
                id,
            }
        })
        .collect()
}

/// How an expected open obligation names its item.
#[derive(Clone, Copy, Debug)]
pub enum Item {
    /// Exactly this item name (`f`, `near_top<main::Big>`, `main::{closure#0}`).
    Is(&'static str),
    /// An item containing all of these fragments (`{fn#`, `}::call`).
    Has(&'static [&'static str]),
}

impl Item {
    /// Whether the obligation `goal` belongs to this item. `Has` is matched against the
    /// whole id, so that it does not depend on the module prefix of a synthetic item.
    pub fn matches(&self, goal: &Goal) -> bool {
        match self {
            Item::Is(name) => goal.item == *name,
            Item::Has(parts) => parts.iter().all(|p| goal.id.contains(p)),
        }
    }
}

/// An expected open obligation: item, class, and the line of its span in `file`.
#[derive(Clone, Debug)]
pub struct Open {
    pub item: Item,
    pub class: &'static str,
    pub file: &'static str,
    pub line: usize,
}

pub fn open(item: Item, class: &'static str, file: &'static str, line: usize) -> Open {
    Open { item, class, file, line }
}

/// An expected open obligation whose span the spec does not fix (any file, any line).
pub fn open_anywhere(item: Item, class: &'static str) -> Open {
    Open { item, class, file: "", line: 0 }
}

impl Open {
    fn hit(&self, g: &Goal) -> bool {
        self.item.matches(g) && g.class == self.class && (self.line == 0 || (g.file == self.file && g.line == self.line))
    }
}

fn describe(g: &[Goal]) -> String {
    g.iter().map(|g| format!("{} ({}) at {}:{} [{}]", g.id, g.class, g.file, g.line, g.status)).collect::<Vec<_>>().join("\n  ")
}

/// `kamotsu check` accepts the source as a program: the front end has nothing to say.
pub fn front_end_accepts(pkg: &Path) {
    if let Err(e) = kamotsu::load(pkg) {
        panic!("front end: {:?}", e.diagnostics.iter().map(|d| format!("{} {}", d.code, d.message)).collect::<Vec<_>>());
    }
}

/// `kamotsu check` refuses the package with `code`, reported at `line` of `src/main.mkt`;
/// `build --release` refuses it the same way and publishes nothing.
pub fn refused_by_front_end(pkg: &Path, code: &str, line: usize) {
    for args in [&["check"][..], &["build", "--release", "--unreviewed"]] {
        let r = k(pkg, args);
        assert_eq!(r.code, 1, "{args:?}: {}", r.summary());
        assert!(r.has_error(code), "{args:?}: expected {code}: {}", r.summary());
        let at: Vec<u64> = r
            .messages
            .iter()
            .filter(|m| m["kind"] == "diagnostic" && m["code"] == code)
            .filter_map(|m| m["location"]["line"].as_u64())
            .collect();
        assert!(at.contains(&(line as u64)), "{args:?}: {code} at lines {at:?}, expected line {line}: {}", r.summary());
    }
    assert!(!pkg.join("target/release").exists(), "a refused release must publish nothing");
}

/// The front end accepts; `kamotsu prove` leaves open exactly `expected` (and proves every
/// other obligation); `build --release` is refused with `K0301` and publishes nothing.
pub fn open_exactly(pkg: &Path, expected: &[Open]) -> Vec<Goal> {
    front_end_accepts(pkg);
    let r = k(pkg, &["prove"]);
    let all = goals(&r);
    assert!(!all.is_empty(), "prove produced no obligation records: {}", r.summary());
    let not_proved: Vec<Goal> = all.iter().filter(|g| g.status != "proved").cloned().collect();
    let mut unmatched: Vec<Goal> = not_proved.clone();
    for e in expected {
        let hit = unmatched
            .iter()
            .position(|g| e.hit(g))
            .unwrap_or_else(|| panic!("expected an open `{}` obligation in {:?} at {}:{}; not proved:\n  {}", e.class, e.item, e.file, e.line, describe(&not_proved)));
        assert_eq!(unmatched[hit].status, "open", "{}", describe(&not_proved));
        unmatched.remove(hit);
    }
    assert!(unmatched.is_empty(), "obligations open beyond the expected ones:\n  {}", describe(&unmatched));
    assert_eq!(r.code, if expected.is_empty() { 0 } else { 1 }, "prove: {}", r.summary());
    if !expected.is_empty() {
        let rel = k(pkg, &["build", "--release", "--unreviewed"]);
        assert_eq!(rel.code, 1, "build --release: {}", rel.summary());
        assert!(rel.has_error("K0301"), "build --release: {}", rel.summary());
        assert!(!pkg.join("target/release").exists(), "a refused release must publish nothing");
    }
    not_proved
}

/// Like [`open_exactly`], for a mutant whose stated refusal brings collateral goals with
/// it: every goal of `required` is open, and every other goal not proved belongs to one
/// of the items `within` (so that no goal of an unrelated item, such as another generic
/// instance, is affected).
pub fn open_including(pkg: &Path, required: &[Open], within: &[Item]) -> Vec<Goal> {
    front_end_accepts(pkg);
    let r = k(pkg, &["prove"]);
    let all = goals(&r);
    let not_proved: Vec<Goal> = all.iter().filter(|g| g.status != "proved").cloned().collect();
    for e in required {
        assert!(
            not_proved.iter().any(|g| e.hit(g) && g.status == "open"),
            "expected an open `{}` obligation in {:?} at {}:{}; not proved:\n  {}",
            e.class, e.item, e.file, e.line, describe(&not_proved)
        );
    }
    let stray: Vec<Goal> = not_proved.iter().filter(|g| !within.iter().any(|i| i.matches(g))).cloned().collect();
    assert!(stray.is_empty(), "obligations open outside {within:?}:\n  {}", describe(&stray));
    assert_eq!(r.code, 1, "prove: {}", r.summary());
    let rel = k(pkg, &["build", "--release", "--unreviewed"]);
    assert_eq!(rel.code, 1, "build --release: {}", rel.summary());
    assert!(!pkg.join("target/release").exists(), "a refused release must publish nothing");
    not_proved
}

/// `check` refuses the package with `code`, in a diagnostic whose message mentions
/// `mention`; nothing is published by `build --release`.
pub fn refused_with(pkg: &Path, code: &str, mention: &str) {
    for args in [&["check"][..], &["build", "--release", "--unreviewed"]] {
        let r = k(pkg, args);
        assert_eq!(r.code, 1, "{args:?}: {}", r.summary());
        assert!(r.has_error(code), "{args:?}: expected {code}: {}", r.summary());
        assert!(r.messages_of(code).iter().any(|m| m.contains(mention)), "{args:?}: {code} does not mention `{mention}`: {}", r.summary());
    }
    assert!(!pkg.join("target/release").exists(), "a refused release must publish nothing");
}

/// `check` and `prove` accept the package: no diagnostic error, every obligation proved.
pub fn accepted(pkg: &Path) -> Vec<Goal> {
    let c = k(pkg, &["check"]);
    assert_eq!(c.code, 0, "check: {}", c.summary());
    assert!(c.errors().is_empty(), "check: {}", c.summary());
    let r = k(pkg, &["prove"]);
    let all = goals(&r);
    let not_proved: Vec<Goal> = all.iter().filter(|g| g.status != "proved").cloned().collect();
    assert!(not_proved.is_empty(), "not proved:\n  {}", describe(&not_proved));
    assert_eq!(r.code, 0, "prove: {}", r.summary());
    all
}

/// `build --release` then `verify` of the release under `policy` (a verifier policy file
/// in the package), accepted.
pub fn released_and_verified(pkg: &Path, name: &str, policy: &str) -> (PathBuf, PathBuf) {
    let r = k(pkg, &["build", "--release", "--unreviewed"]);
    assert_eq!(r.code, 0, "build --release: {}", r.summary());
    // The library fixtures have no main module and publish unsuffixed Core.
    let (ofuda, artifact) = if pkg.join("src/main.mkt").is_file() {
        crate::common::released_executable(pkg, name)
    } else {
        let dir = crate::common::release_directory(pkg);
        (dir.join(format!("{name}.ofuda")), dir.join(name))
    };
    assert!(ofuda.is_file() && artifact.is_file(), "{}", r.summary());
    let v = k(pkg, &["verify", "--unreviewed", "--policy", policy, ofuda.to_str().unwrap(), artifact.to_str().unwrap()]);
    assert_eq!(v.code, 0, "verify: {}", v.summary());
    assert_eq!(v.record("verify").expect("a verify record")["outcome"], "accepted", "{}", v.summary());
    (ofuda, artifact)
}

/// Write a verifier policy allowing exactly `capabilities` (and optionally partial
/// functions) into the package, returning its file name.
pub fn write_policy(pkg: &Path, capabilities: &[&str], allow_partial: Option<bool>) -> &'static str {
    let list = capabilities.iter().map(|c| format!("\"{c}\"")).collect::<Vec<_>>().join(", ");
    let mut text = format!("[capabilities]\nallow = [{list}]\n");
    if let Some(p) = allow_partial {
        text.push_str(&format!("\n[policy]\nallow_partial = {p}\n"));
    }
    std::fs::write(pkg.join("verifier-policy.toml"), text).unwrap();
    "verifier-policy.toml"
}

/// The `#[ignore = "…"]` reasons of a test source, by test name.
pub fn ignore_reasons(source: &str) -> Vec<(String, String)> {
    let mut out = Vec::new();
    let mut pending: Option<String> = None;
    for line in source.lines() {
        let t = line.trim();
        if let Some(rest) = t.strip_prefix("#[ignore = \"") {
            pending = Some(rest.trim_end_matches("\"]").to_string());
        } else if let Some(rest) = t.strip_prefix("fn ") {
            if let Some(reason) = pending.take() {
                let name = rest.split('(').next().unwrap_or("").to_string();
                out.push((name, reason));
            }
        } else if !t.starts_with("#[") && !t.is_empty() && !t.starts_with("//") {
            pending = None;
        }
    }
    out
}

/// Every lane-gated test of a source names its lane in the fixed form, and the lane exists
/// in the plan (`L0` … `L16`, `L10a`, `L10b`).
pub fn assert_lane_reasons(source: &str) -> BTreeSet<String> {
    let lanes: BTreeSet<String> = (0..=16).map(|n| format!("L{n}")).chain(["L10a".to_string(), "L10b".to_string()]).collect();
    let mut seen = BTreeSet::new();
    for (name, reason) in ignore_reasons(source) {
        let rest = reason.strip_prefix("enabled by lane ").unwrap_or_else(|| panic!("`{name}`: ignore reason `{reason}` does not start with `enabled by lane `"));
        let (lane, feature) = rest.split_once(": ").unwrap_or_else(|| panic!("`{name}`: ignore reason `{reason}` has no `: <feature>`"));
        assert!(lanes.contains(lane), "`{name}`: unknown lane `{lane}`");
        assert!(!feature.trim().is_empty(), "`{name}`: no feature named");
        seen.insert(lane.to_string());
    }
    seen
}
