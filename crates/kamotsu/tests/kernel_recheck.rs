//! R11: a command that passed `--expect-plan` measures the Lean installation again after
//! its proof run and refuses if the files it ran are no longer the approved kernel. The
//! installation is changed here after the gate has passed, on a private copy of it.

mod common;

use common::{kamotsu_env, Dir, Run};
use serde_json::Value;
use std::collections::BTreeMap;
use std::fs;
use std::io::{BufRead, BufReader};
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

const TOOLCHAIN: &str = "toolchains/leanprover--lean4---v4.30.0";
/// An obligation the embedded checker leaves to Lean (a recursive spec function).
const COUNT: &str = "spec fn count(n: int) -> int decreases n + 1 {\n  if n > 0 { 1 + count(n - 1) } else { 0 }\n}\n";

fn package(base: &Path, name: &str, library: bool) -> PathBuf {
    let root = base.join(name);
    fs::create_dir_all(root.join("src")).unwrap();
    let mut manifest = format!(
        "[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2027\"\n\n[toolchain]\nmakoto = \"0.1.0\"\nproof_profile = \"saniwa/0.1\"\n"
    );
    if library {
        manifest.push_str(&format!("\n[library]\nmodules = [\"{name}\"]\n"));
        fs::write(root.join(format!("src/{name}.mkt")), COUNT).unwrap();
    } else {
        fs::write(root.join("src/main.mkt"), format!("{COUNT}\nfn main() {{}}\n")).unwrap();
    }
    fs::write(root.join("Kamotsu.toml"), manifest).unwrap();
    root
}

/// The approval digest `plan --resolve-tools` prints for `command`.
fn approval(pkg: &Path, env: &[(&str, &str)], args: &[&str], command: &str) -> String {
    let mut all = vec!["plan", "--resolve-tools"];
    all.extend_from_slice(args);
    let run = kamotsu_env(pkg, &all, env);
    assert_eq!(run.code, 0, "{}", run.summary());
    let plan = run.record("plan").unwrap();
    plan["approvals"]
        .as_array()
        .unwrap()
        .iter()
        .find(|class| class["commands"].as_array().unwrap().iter().any(|c| c == command))
        .and_then(|class| class["approval_digest"].as_str())
        .unwrap_or_else(|| panic!("no approval digest for `{command}` in {plan}"))
        .to_owned()
}

/// Run kamotsu and call `after_gate` as soon as it reports that the plan was approved,
/// which is before its front end and its proof run.
fn run_changing(pkg: &Path, args: &[&str], env: &[(&str, &str)], after_gate: impl FnOnce()) -> Run {
    let mut child = Command::new(env!("CARGO_BIN_EXE_kamotsu"))
        .current_dir(pkg)
        .args(["--message-format", "json", "--package"])
        .arg(pkg)
        .args(args)
        .env("KAMOTSU_JOBS", "3")
        .envs(env.iter().copied())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut after_gate = Some(after_gate);
    let mut messages = Vec::new();
    let mut stdout = Vec::new();
    for line in BufReader::new(child.stdout.take().unwrap()).lines() {
        let line = line.unwrap();
        stdout.extend_from_slice(line.as_bytes());
        stdout.push(b'\n');
        let Ok(message) = serde_json::from_str::<Value>(&line) else { continue };
        if message["kind"] == "status" && message["message"].as_str().is_some_and(|m| m.contains("matches --expect-plan")) {
            after_gate.take().expect("one approval per command")();
        }
        messages.push(message);
    }
    let out = child.wait_with_output().unwrap();
    assert!(after_gate.is_none(), "the gate never approved the plan: {}", String::from_utf8_lossy(&stdout));
    Run { code: out.status.code().unwrap_or(-1), messages, stdout, stderr: String::from_utf8_lossy(&out.stderr).into_owned() }
}

/// Everything a package holds outside `target/kamotsu`, Kamotsu's private work area
/// (replay bases, staging, build history): the sources, the manifest, the locks, the
/// `target/release` link and every generation. A file is its mode, inode, modification
/// time and bytes, so a file rewritten with the same bytes is a difference too.
fn package_state(pkg: &Path) -> BTreeMap<PathBuf, String> {
    fn walk(pkg: &Path, dir: &Path, state: &mut BTreeMap<PathBuf, String>) {
        for entry in fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            let name = path.strip_prefix(pkg).unwrap().to_owned();
            if name == Path::new("target/kamotsu") {
                continue;
            }
            let meta = fs::symlink_metadata(&path).unwrap();
            let entry = if meta.file_type().is_symlink() {
                format!("link to {}", fs::read_link(&path).unwrap().display())
            } else if meta.is_dir() {
                walk(pkg, &path, state);
                format!("directory {:o}", meta.mode() & 0o7777)
            } else {
                let bytes = fs::read(&path).unwrap();
                format!(
                    "file {:o} inode {} modified {}.{:09} {}",
                    meta.mode() & 0o7777,
                    meta.ino(),
                    meta.mtime(),
                    meta.mtime_nsec(),
                    makoto_base::digest(makoto_base::DigestKind::Source, &bytes)
                )
            };
            state.insert(name, entry);
        }
    }
    let mut state = BTreeMap::new();
    walk(pkg, pkg, &mut state);
    state
}

/// For each replay base kept under `pkg`, whether Saniwa still holds the local receipt
/// that lets a later run reuse its compiled modules. The receipt of a base is named by
/// the length and digest of its `base.json`, below the verifier build's own directory.
/// Ordinary compilation keeps a copy of its base for later runs; a release elaborates
/// afresh and keeps none.
fn base_receipts(pkg: &Path) -> Vec<bool> {
    fn bases(dir: &Path, found: &mut Vec<PathBuf>) {
        for entry in fs::read_dir(dir).into_iter().flatten() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                bases(&path, found);
            } else if path.file_name().is_some_and(|name| name == "base.json") {
                found.push(path);
            }
        }
    }
    let mut found = Vec::new();
    bases(&pkg.join("target/kamotsu/base"), &mut found);
    let receipts = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../formal/saniwa/.lake/base-receipts");
    found
        .iter()
        .map(|base| {
            let bytes = fs::read(base).unwrap();
            let name = makoto_base::digest(makoto_base::DigestKind::Tool, &bytes).to_hex();
            fs::read_dir(&receipts)
                .into_iter()
                .flatten()
                .any(|builder| builder.unwrap().path().join(bytes.len().to_string()).join(&name).is_file())
        })
        .collect()
}

fn refused_after_the_proof_run(run: &Run) {
    assert_eq!(run.code, 1, "{}", run.summary());
    // The gate itself matched: the plan was the approved one when the command started.
    assert_eq!(run.record("plan-approval").unwrap()["matched"], true, "{}", run.summary());
    assert_eq!(run.errors(), ["K0007"], "{}", run.summary());
    let text = run.messages_of("K0007").join("\n");
    for words in [
        "refused after the proof run",
        "after the proof run the Lean installation measures",
        "and the plan approved",
        "nothing was admitted, locked, compiled or published",
        "the receipt of the replay base this run built is withdrawn",
    ] {
        assert!(text.contains(words), "`{words}` missing from {text}");
    }
    let recheck = run.record("kernel-recheck").unwrap();
    assert_eq!(recheck["matched"], false, "{recheck}");
    assert_eq!(recheck["approved"], recheck["run"], "{recheck}");
    assert_ne!(recheck["approved"], recheck["measured"], "{recheck}");
}

#[test]
fn the_qualification_never_passes_without_lean() {
    common::assert_lean_qualifications(&["a_kernel_changed_during_an_approved_proof_run_is_refused"]);
}

#[test]
#[ignore = "requires the pinned Lean 4.30.0 installation and room for a copy of it; run with `-- --ignored`"]
fn a_kernel_changed_during_an_approved_proof_run_is_refused() {
    common::require_lean();
    let tmp = Dir::new("kernel-recheck");
    // A private copy of the installation (a clone where the file system has them).
    let installed = std::env::var_os("ELAN_HOME")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(std::env::var_os("HOME").unwrap()).join(".elan"))
        .join(TOOLCHAIN);
    let elan = tmp.path().join("elan");
    fs::create_dir_all(elan.join("toolchains")).unwrap();
    let copied = ["-c", ""].iter().any(|clone| {
        let _ = fs::remove_dir_all(elan.join(TOOLCHAIN));
        let mut cp = Command::new("/bin/cp");
        if !clone.is_empty() {
            cp.arg(clone);
        }
        cp.arg("-R").arg(&installed).arg(elan.join("toolchains")).status().is_ok_and(|s| s.success())
    });
    assert!(copied, "cannot copy {}", installed.display());
    // The added file is inside a directory of the kernel inventory.
    let added = elan.join(TOOLCHAIN).join("lib/added-after-approval");
    let env = [("ELAN_HOME", elan.to_str().unwrap()), ("KAMOTSU_EVIDENCE_CACHE", "off")];

    // Ordinary compilation: the Lean fallback of `check`.
    let app = package(tmp.path(), "app", false);
    let check = approval(&app, &env, &[], "check");
    let run = run_changing(&app, &["check", "--expect-plan", &check], &env, || fs::write(&added, "added").unwrap());
    refused_after_the_proof_run(&run);
    assert!(run.record("check").is_none(), "{}", run.summary());
    assert!(run.messages.iter().any(|m| m["message"].as_str().is_some_and(|s| s.contains("using the Lean profile"))), "{}", run.summary());
    // The base the changed installation compiled is on disk and no receipt admits it.
    assert_eq!(base_receipts(&app), [false], "{}", run.summary());
    fs::remove_file(&added).unwrap();

    // A first release: refused before the lock is written and before anything is
    // published. Outside Kamotsu's work area the package is exactly as it was.
    let library = package(tmp.path(), "word", true);
    fs::create_dir(library.join("target")).unwrap();
    let release = approval(&library, &env, &["--release"], "build --release");
    let args = ["build", "--release", "--expect-plan", &release];
    let before = package_state(&library);
    let run = run_changing(&library, &args, &env, || fs::write(&added, "added").unwrap());
    refused_after_the_proof_run(&run);
    assert!(run.record("release").is_none(), "{}", run.summary());
    assert_eq!(package_state(&library), before, "{}", run.summary());
    assert!(!library.join("Kamotsu.lock").exists() && !library.join("target/release").exists() && !library.join("target/releases").exists());
    assert_eq!(base_receipts(&library), [false; 0], "a release keeps no replay base");
    fs::remove_file(&added).unwrap();

    // The unchanged installation is measured again and the same release is published.
    let run = run_changing(&library, &args, &env, || {});
    assert_eq!(run.code, 0, "{}", run.summary());
    let recheck = run.record("kernel-recheck").unwrap();
    assert_eq!(recheck["matched"], true, "{recheck}");
    assert_eq!(recheck["approved"], recheck["measured"], "{recheck}");
    assert!(library.join("Kamotsu.lock").is_file() && library.join("target/release/word.ofuda").is_file());

    // A later release of changed sources: refused with the lock not rewritten, the
    // `target/release` link not moved and the published generation untouched.
    fs::write(library.join("src/word.mkt"), COUNT.replace("else { 0 }", "else { 0 + 0 }")).unwrap();
    let next = approval(&library, &env, &["--release"], "build --release");
    assert_ne!(next, release);
    let before = package_state(&library);
    assert!(before.contains_key(Path::new("Kamotsu.lock")) && before[Path::new("target/release")].starts_with("link to "), "{before:?}");
    let run = run_changing(&library, &["build", "--release", "--expect-plan", &next], &env, || fs::write(&added, "added").unwrap());
    refused_after_the_proof_run(&run);
    assert!(run.record("release").is_none(), "{}", run.summary());
    assert_eq!(package_state(&library), before, "{}", run.summary());
    fs::remove_file(&added).unwrap();

    // A command without --expect-plan has no approved kernel to compare with.
    let run = kamotsu_env(&app, &["check"], &env);
    assert_eq!(run.code, 0, "{}", run.summary());
    assert!(run.record("kernel-recheck").is_none(), "{}", run.summary());
    // The base was elaborated again by the unchanged installation and has its receipt.
    assert!(base_receipts(&app).contains(&true), "{:?}", base_receipts(&app));
}
