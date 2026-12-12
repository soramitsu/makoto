//! R11: a command that passed `--expect-plan` measures the Lean installation again after
//! its proof run and refuses if the files it ran are no longer the approved kernel. The
//! installation is changed here after the gate has passed, on a private copy of it.
//!
//! What this shows and what it does not: the change is made when the gate reports its
//! approval, so a refusal shows that a change made after the gate is found before the
//! lock is written and before anything is published. It does not show that the second
//! inventory follows the last replay: an inventory taken earlier in the run would
//! refuse this change too. That order is fixed by the call sites (`compiler::attempt`,
//! `release`), which call `approval::kernel_after_proofs` after the last
//! `ReplayBase::attempt`.
//!
//! The sources are unique to each run of this test, so the replay bases are too: no
//! receipt that an earlier run left names one of them. An approved command issues no
//! receipt. The receipt directory is shared with other Lean runs in this checkout; one
//! that issues a receipt while an approved command runs here fails this test.

mod common;

use common::{kamotsu_env, Dir, Run};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

const TOOLCHAIN: &str = "toolchains/leanprover--lean4---v4.30.0";
/// An obligation the embedded checker leaves to Lean (a recursive spec function). Its
/// name is unique to this run of the test, and so is every replay base built from it.
fn count() -> &'static str {
    static COUNT: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    COUNT.get_or_init(|| {
        let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
        let name = format!("count_{}_{now}", std::process::id());
        format!("spec fn {name}(n: int) -> int decreases n + 1 {{\n  if n > 0 {{ 1 + {name}(n - 1) }} else {{ 0 }}\n}}\n")
    })
}

fn package(base: &Path, name: &str, library: bool) -> PathBuf {
    let count = count();
    let root = base.join(name);
    fs::create_dir_all(root.join("src")).unwrap();
    let mut manifest = format!(
        "[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2027\"\n\n[toolchain]\nmakoto = \"0.1.0\"\nproof_profile = \"saniwa/0.1\"\n"
    );
    if library {
        manifest.push_str(&format!("\n[library]\nmodules = [\"{name}\"]\n"));
        fs::write(root.join(format!("src/{name}.mkt")), count).unwrap();
    } else {
        fs::write(root.join("src/main.mkt"), format!("{count}\nfn main() {{}}\n")).unwrap();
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

/// Saniwa's directory of local receipts. A receipt lets a run trust the compiled modules
/// of one replay base. It is named by the length and digest of that base's `base.json`,
/// below the verifier build's own directory.
fn receipt_directory() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../formal/saniwa/.lake/base-receipts")
}

fn files(dir: &Path, found: &mut BTreeSet<PathBuf>) {
    for entry in fs::read_dir(dir).into_iter().flatten() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            files(&path, found);
        } else {
            found.insert(path);
        }
    }
}

/// Every receipt Saniwa holds now.
fn receipts() -> BTreeSet<PathBuf> {
    let mut found = BTreeSet::new();
    files(&receipt_directory(), &mut found);
    found
}

/// The replay bases kept under `pkg` for later runs, by their `base.json`. A command
/// without approval keeps a copy of the base it elaborated. A release and a command
/// whose gate approved a Lean kernel elaborate afresh and keep none.
fn bases(pkg: &Path) -> Vec<PathBuf> {
    let mut found = BTreeSet::new();
    files(&pkg.join("target/kamotsu/base"), &mut found);
    found.into_iter().filter(|path| path.file_name().is_some_and(|name| name == "base.json")).collect()
}

/// The receipt Saniwa holds for the replay base with this `base.json`, if it holds one.
/// A receipt is named by content, so two bases with the same `base.json` share it.
fn receipt_of(base: &Path) -> Option<PathBuf> {
    let bytes = fs::read(base).unwrap();
    let name = makoto_base::digest(makoto_base::DigestKind::Tool, &bytes).to_hex();
    fs::read_dir(receipt_directory())
        .into_iter()
        .flatten()
        .map(|builder| builder.unwrap().path().join(bytes.len().to_string()).join(&name))
        .find(|receipt| receipt.is_file())
}

/// For each replay base kept under `pkg`, whether Saniwa still holds its receipt.
fn base_receipts(pkg: &Path) -> Vec<bool> {
    bases(pkg).iter().map(|base| receipt_of(base).is_some()).collect()
}

/// No receipt is held now that was not held `before`. An approved command issues no
/// receipt for the base it builds, whether it passes or is refused. That base is unique
/// to this run of the test, so a receipt issued for it was not there before.
fn no_receipt_was_issued(before: &BTreeSet<PathBuf>, run: &Run) {
    let issued: Vec<_> = receipts().difference(before).cloned().collect();
    assert_eq!(issued, Vec::<PathBuf>::new(), "{}", run.summary());
}

/// What a refusal says when no receipt is held for a base with the contents of the one
/// the run built.
const NO_RECEIPT: &str = "this run issued no receipt for its replay base and kept no copy of it, and no receipt was held for a base with the same contents";

/// `receipt` is the refusal's note about receipts.
fn refused_after_the_proof_run(run: &Run, receipt: &str) {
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
        "the evidence cache may keep proof bytes this run produced",
        receipt,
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
    common::assert_lean_qualifications(&[
        "a_kernel_changed_during_an_approved_proof_run_is_refused",
        "a_base_built_without_caching_leaves_no_receipt",
    ]);
}

/// The replay base of a release or an approved command (`prove::build_base`) gets no
/// receipt, also when Kamotsu's check after Saniwa's elaboration fails. The probe built
/// first has the same manifest as the refused one: it opens only if some build issued a
/// receipt for that manifest, and none did before, because the sources are unique to
/// this run of the test.
#[test]
#[ignore = "requires the pinned Lean 4.30.0 installation; run with `-- --ignored`"]
fn a_base_built_without_caching_leaves_no_receipt() {
    common::require_lean();
    let messages = |ds: makoto_base::Diagnostics| ds.into_vec().into_iter().map(|d| format!("{}: {}", d.code, d.message)).collect::<Vec<_>>();
    let tmp = Dir::new("live-base");
    let pkg = package(tmp.path(), "probe", false);
    // A spec function of its own: the other qualification caches a base of `count()`
    // with its receipt while this test may run.
    fs::write(pkg.join("src/main.mkt"), format!("{}\nfn main() {{}}\n", count().replace("count_", "probe_count_"))).unwrap();
    let p = kamotsu::load(&pkg).unwrap_or_else(|e| panic!("load: {:?}", e.diagnostics.iter().map(|d| &d.message).collect::<Vec<_>>()));
    let g = kamotsu::prove::generate(&p).unwrap_or_else(|ds| panic!("generate: {:?}", messages(ds)));
    let identity = kamotsu::identity::locate().unwrap_or_else(|ds| panic!("{:?}", messages(ds)));
    let work = tmp.path().join("bases");
    let unopenable = |dir: &Path| {
        let refused = messages(saniwa::Base::open(dir).err().expect("a base with no receipt opened"));
        assert_eq!(refused, ["W0003: base has no local verifier receipt"]);
    };

    let probe = kamotsu::prove::build_base(&work, &g, &identity.record.kernel.build).unwrap_or_else(|ds| panic!("{:?}", messages(ds)));
    unopenable(probe.directory());
    // Saniwa elaborates the same base again, and Kamotsu then refuses it: the digest
    // Ukehi's goal list gives under another kernel is not the one Saniwa computed.
    let other = makoto_base::digest(makoto_base::DigestKind::Tool, b"another kernel");
    let refused = messages(kamotsu::prove::build_base(&work, &g, &other).err().expect("a base checked against another kernel"));
    assert!(refused.len() == 1 && refused[0].starts_with("K0104"), "{refused:?}");
    unopenable(probe.directory());
}

#[test]
#[ignore = "requires the pinned Lean 4.30.0 installation and room for a copy of it; run with `-- --ignored`"]
fn a_kernel_changed_during_an_approved_proof_run_is_refused() {
    common::require_lean();
    let tmp = Dir::new("kernel-recheck");
    // A private copy of the installation (a clone where the file system has them). The
    // source is the resolved directory and the destination is named in full: `cp -R` of
    // a path that is a link would copy the link, and the file added below would then
    // land in the installation itself.
    let installed = std::env::var_os("ELAN_HOME")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(std::env::var_os("HOME").unwrap()).join(".elan"))
        .join(TOOLCHAIN);
    let installed = installed.canonicalize().unwrap_or_else(|e| panic!("cannot locate {}: {e}", installed.display()));
    let elan = tmp.path().join("elan");
    let copy = elan.join(TOOLCHAIN);
    fs::create_dir_all(elan.join("toolchains")).unwrap();
    let copied = ["-c", ""].iter().any(|clone| {
        let _ = fs::remove_dir_all(&copy);
        let mut cp = Command::new("/bin/cp");
        if !clone.is_empty() {
            cp.arg(clone);
        }
        cp.arg("-R").arg(&installed).arg(&copy).status().is_ok_and(|s| s.success())
    });
    assert!(copied, "cannot copy {}", installed.display());
    // The added file is inside a directory of the kernel inventory, and that directory
    // is inside the private copy whatever links the installation holds.
    let added = copy.join("lib/added-after-approval");
    assert!(!fs::symlink_metadata(&copy).unwrap().file_type().is_symlink(), "{} is a link", copy.display());
    let private = copy.canonicalize().unwrap();
    let directory = added.parent().unwrap().canonicalize().unwrap();
    assert!(
        private.starts_with(tmp.path().canonicalize().unwrap()) && directory.starts_with(&private) && directory != private,
        "{} is not a directory inside the private copy {}",
        directory.display(),
        private.display()
    );
    let add = || fs::OpenOptions::new().write(true).create_new(true).open(&added).unwrap().write_all(b"added").unwrap();
    let env = [("ELAN_HOME", elan.to_str().unwrap()), ("KAMOTSU_EVIDENCE_CACHE", "off")];

    // Ordinary compilation: the Lean fallback of `check`.
    let app = package(tmp.path(), "app", false);
    let check = approval(&app, &env, &[], "check");
    let held = receipts();
    let run = run_changing(&app, &["check", "--expect-plan", &check], &env, add);
    refused_after_the_proof_run(&run, NO_RECEIPT);
    assert!(run.record("check").is_none(), "{}", run.summary());
    assert!(run.messages.iter().any(|m| m["message"].as_str().is_some_and(|s| s.contains("using the Lean profile"))), "{}", run.summary());
    // An approved command keeps no copy of the base it elaborated and issues no receipt
    // for it: a later run finds nothing of it to trust.
    assert_eq!(bases(&app), Vec::<PathBuf>::new(), "{}", run.summary());
    no_receipt_was_issued(&held, &run);
    fs::remove_file(&added).unwrap();

    // A first release: refused before the lock is written and before anything is
    // published. Outside Kamotsu's work area the package is exactly as it was.
    let library = package(tmp.path(), "word", true);
    fs::create_dir(library.join("target")).unwrap();
    let release = approval(&library, &env, &["--release"], "build --release");
    let args = ["build", "--release", "--unreviewed", "--expect-plan", &release];
    let before = package_state(&library);
    let held = receipts();
    let run = run_changing(&library, &args, &env, add);
    refused_after_the_proof_run(&run, NO_RECEIPT);
    assert!(run.record("release").is_none(), "{}", run.summary());
    assert_eq!(package_state(&library), before, "{}", run.summary());
    assert!(!library.join("Kamotsu.lock").exists() && !library.join("target/release").exists() && !library.join("target/releases").exists());
    // A release keeps no replay base and issues no receipt for the one it built.
    assert_eq!(bases(&library), Vec::<PathBuf>::new(), "{}", run.summary());
    no_receipt_was_issued(&held, &run);
    fs::remove_file(&added).unwrap();

    // The unchanged installation is measured again and the same release is published.
    // An approved release that passes issues no receipt either.
    let held = receipts();
    let run = run_changing(&library, &args, &env, || {});
    assert_eq!(run.code, 0, "{}", run.summary());
    let recheck = run.record("kernel-recheck").unwrap();
    assert_eq!(recheck["matched"], true, "{recheck}");
    assert_eq!(recheck["approved"], recheck["measured"], "{recheck}");
    assert!(library.join("Kamotsu.lock").is_file() && library.join("target/release/word.ofuda").is_file());
    assert_eq!(bases(&library), Vec::<PathBuf>::new(), "{}", run.summary());
    no_receipt_was_issued(&held, &run);

    // A later release of changed sources: refused with the lock not rewritten, the
    // `target/release` link not moved and the published generation untouched.
    fs::write(library.join("src/word.mkt"), count().replace("else { 0 }", "else { 0 + 0 }")).unwrap();
    let next = approval(&library, &env, &["--release"], "build --release");
    assert_ne!(next, release);
    let before = package_state(&library);
    assert!(before.contains_key(Path::new("Kamotsu.lock")) && before[Path::new("target/release")].starts_with("link to "), "{before:?}");
    let held = receipts();
    let run = run_changing(&library, &["build", "--release", "--unreviewed", "--expect-plan", &next], &env, add);
    refused_after_the_proof_run(&run, NO_RECEIPT);
    assert!(run.record("release").is_none(), "{}", run.summary());
    assert_eq!(package_state(&library), before, "{}", run.summary());
    assert_eq!(bases(&library), Vec::<PathBuf>::new(), "{}", run.summary());
    no_receipt_was_issued(&held, &run);
    fs::remove_file(&added).unwrap();

    // A command without --expect-plan has no approved kernel to compare with.
    let run = kamotsu_env(&app, &["check"], &env);
    assert_eq!(run.code, 0, "{}", run.summary());
    assert!(run.record("kernel-recheck").is_none(), "{}", run.summary());
    // It keeps a copy of the base it elaborated, with its receipt, for later runs.
    assert_eq!(base_receipts(&app), [true]);

    // An approved command does not use that copy. It elaborates the same base afresh,
    // issues no receipt and keeps no copy of its own, so the copy's receipt is the same
    // file afterwards. A changed compiled module makes the copy unusable: a command that
    // tried to reuse it would elaborate afresh too and issue the receipt anew as another
    // file.
    let cached = bases(&app);
    let module = cached[0].parent().unwrap().join("MakotoPkg/Goals.olean");
    let compiled = fs::read(&module).unwrap();
    let mut changed = compiled.clone();
    changed[0] ^= 1;
    fs::write(&module, &changed).unwrap();
    let issued = receipt_of(&cached[0]).unwrap();
    let earlier = fs::metadata(&issued).unwrap().ino();
    let held = receipts();
    let run = run_changing(&app, &["check", "--expect-plan", &check], &env, || {});
    assert_eq!(run.code, 0, "{}", run.summary());
    assert_eq!(run.record("kernel-recheck").unwrap()["matched"], true, "{}", run.summary());
    assert_eq!(fs::metadata(&issued).unwrap().ino(), earlier, "the approved command issued a receipt: {}", run.summary());
    assert_eq!((bases(&app), base_receipts(&app)), (cached.clone(), vec![true]), "{}", run.summary());
    no_receipt_was_issued(&held, &run);
    fs::write(&module, &compiled).unwrap();

    // Refused, the approved command withdraws the receipt of that copy, which has the
    // contents of the base it built. Every file of the copy stays as it was, and no later
    // run reuses it until one that caches the same base issues the receipt again.
    let copy = cached[0].parent().unwrap();
    let contents = || {
        let mut found = BTreeSet::new();
        files(copy, &mut found);
        found.into_iter().map(|path| (fs::read(&path).unwrap(), path)).collect::<Vec<_>>()
    };
    let before = contents();
    let held = receipts();
    let run = run_changing(&app, &["check", "--expect-plan", &check], &env, add);
    refused_after_the_proof_run(
        &run,
        "this run issued no receipt for its replay base and kept no copy of it; a receipt held for a base with the same contents, such as a copy cached by a run without approval, is withdrawn",
    );
    assert!(!issued.exists(), "the copy's receipt is still held: {}", run.summary());
    assert_eq!(bases(&app), cached, "{}", run.summary());
    assert!(contents() == before, "the cached copy changed: {}", run.summary());
    no_receipt_was_issued(&held, &run);
    fs::remove_file(&added).unwrap();
}
