//! Helpers of the end-to-end tests: package copies, running the `kamotsu` binary with JSON
//! messages, and the prerequisites of the tests that need the kernel or the native tools.
#![allow(dead_code)]

use serde_json::Value;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

/// The repository root.
pub fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .unwrap()
}

/// `examples/transfer`.
pub fn transfer() -> PathBuf {
    repo().join("examples/transfer")
}

/// Resolve the public release pointer to the selected immutable generation.
pub fn release_directory(pkg: &Path) -> PathBuf {
    let pointer = pkg.join("target/release");
    #[cfg(unix)]
    {
        std::fs::canonicalize(pointer).unwrap()
    }
    #[cfg(windows)]
    {
        let generation = std::fs::read_to_string(pointer).unwrap();
        let id = generation.strip_suffix('\n').unwrap();
        assert_eq!(id.len(), 64);
        assert!(id.bytes().all(|c| c.is_ascii_hexdigit()));
        pkg.join("target/releases").join(id)
    }
}

/// Paths of the Ofuda and the native executable selected by this publication.
pub fn released_executable(pkg: &Path, name: &str) -> (PathBuf, PathBuf) {
    let dir = release_directory(pkg);
    (
        dir.join(format!("{name}.ofuda")),
        dir.join(format!("{name}{}", std::env::consts::EXE_SUFFIX)),
    )
}

/// Something a qualification needs from the host beyond what `cargo test` itself needs.
///
/// A test that needs one is `#[ignore]`d with a reason that names it, so a default run
/// reports the test as ignored and never as passed. Its first statement is a `require`
/// call, so a run that asks for it (`-- --ignored` or `--include-ignored`) fails on a
/// host without the prerequisite. Each test target checks both properties of its own
/// qualifications with `assert_qualifications`. A test never returns early because a
/// prerequisite is missing.
pub struct Prerequisite {
    /// How the `#[ignore]` reason of a qualification names it.
    pub named: &'static str,
    /// What a qualification reports when it is asked to run without it.
    pub absent: &'static str,
    /// Set in a child test process to make the prerequisite look absent to it, so a host
    /// that has it can check what a host without it reports.
    pub hide: &'static str,
    /// `None` on a host that has it. Otherwise what the host says about its absence,
    /// which is empty when there is nothing to add to `absent`.
    pub refusal: fn() -> Option<String>,
}

impl Prerequisite {
    /// Why it is unavailable, if it is.
    pub fn missing(&self) -> Option<String> {
        if std::env::var_os(self.hide).is_some() {
            return Some(self.absent.to_owned());
        }
        let detail = (self.refusal)()?;
        Some(if detail.is_empty() {
            self.absent.to_owned()
        } else {
            format!("{}: {detail}", self.absent)
        })
    }
}

/// The pinned Lean 4.30.0 (the kernel of proof profile `saniwa/0.1`).
pub const LEAN: Prerequisite = Prerequisite {
    named: "the pinned Lean 4.30.0",
    absent: "the pinned Lean 4.30.0 (`lean`) is not installed",
    hide: "KAMOTSU_TEST_WITHOUT_LEAN",
    refusal: || {
        let elan = std::env::var_os("ELAN_HOME")
            .map(PathBuf::from)
            .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".elan")));
        let installed = elan.is_some_and(|e| {
            e.join("toolchains/leanprover--lean4---v4.30.0/bin/lean")
                .is_file()
        });
        (!installed).then(String::new)
    },
};

/// The Xcode tools of the 0.1 native recipe (`cc`). A host has them when the recipe
/// resolves there, which is what a build asks. The compiler being installed does not
/// decide it: the recipe also refuses an Xcode whose layout or SDK it does not recognize,
/// and a test that only looked for the compiler would then fail later, in an assertion
/// that does not name the prerequisite.
pub const NATIVE_TOOLS: Prerequisite = Prerequisite {
    named: "the Xcode tools",
    absent: "the native tools of recipe cc-macos-arm64/1 (`cc`: Xcode clang on arm64 macOS) are not available",
    hide: "KAMOTSU_TEST_WITHOUT_NATIVE_TOOLS",
    refusal: || {
        if !cfg!(all(target_os = "macos", target_arch = "aarch64")) {
            return Some(String::new());
        }
        (NATIVE_RELEASE_TOOLS.refusal)()
    },
};

/// A release test that can exercise any supported host, including Linux.
pub const NATIVE_RELEASE_TOOLS: Prerequisite = Prerequisite {
    named: "the host native release tools",
    absent: "the host native release tools are unavailable",
    hide: "KAMOTSU_TEST_WITHOUT_NATIVE_TOOLS",
    refusal: || {
        kamotsu::native::recipe().err().map(|diagnostics| {
            diagnostics
                .iter()
                .map(|d| d.message.as_str())
                .collect::<Vec<_>>()
                .join("; ")
        })
    },
};

/// The first statement of a qualification. Once the test is asked to run, a host without
/// one of its prerequisites fails here and is told everything that is missing.
pub fn require(prerequisites: &[&Prerequisite]) {
    let missing: Vec<String> = prerequisites.iter().filter_map(|p| p.missing()).collect();
    assert!(
        missing.is_empty(),
        "this qualification was asked to run, but {}",
        missing.join(", and ")
    );
}

pub fn require_lean() {
    require(&[&LEAN]);
}

pub fn require_native_tools() {
    require(&[&NATIVE_TOOLS]);
}

pub fn require_lean_and_native_tools() {
    require(&[&LEAN, &NATIVE_TOOLS]);
}

pub fn assert_lean_qualifications(names: &[&str]) {
    assert_qualifications(names, &[&LEAN]);
}

pub fn assert_native_qualifications(names: &[&str]) {
    assert_qualifications(names, &[&NATIVE_TOOLS]);
}

pub fn assert_lean_and_native_qualifications(names: &[&str]) {
    assert_qualifications(names, &[&LEAN, &NATIVE_TOOLS]);
}

/// Check, by running this test executable, that each named test of it is ignored by
/// default with a reason that names every one of `prerequisites`, and that it fails,
/// saying what is missing, when it is asked to run without any one of them.
pub fn assert_qualifications(names: &[&str], prerequisites: &[&Prerequisite]) {
    let harness = std::env::current_exe().unwrap();
    let run = |args: &[&str], hide: &str| {
        let out = Command::new(&harness)
            .args(args)
            .env(hide, "1")
            .output()
            .unwrap();
        (
            out.status.success(),
            String::from_utf8_lossy(&out.stdout).into_owned(),
        )
    };
    assert!(!names.is_empty() && !prerequisites.is_empty());
    for hidden in prerequisites {
        let (listed, tests) = run(&["--list", "--ignored"], hidden.hide);
        assert!(listed, "{tests}");
        for name in names {
            assert!(
                tests.lines().any(|line| line == format!("{name}: test")),
                "`{name}` is not ignored by default:\n{tests}"
            );
            // A default run reports the test as ignored, says why, and runs none of it.
            let (passed, output) = run(&["--exact", name], hidden.hide);
            let report = format!("test {name} ... ignored, requires ");
            let reason = output
                .lines()
                .find_map(|line| line.strip_prefix(report.as_str()))
                .unwrap_or_else(|| panic!("`{name}` does not say what it requires:\n{output}"));
            for required in prerequisites {
                assert!(
                    reason.contains(required.named),
                    "the reason `{name}` is ignored for does not name {}: requires {reason}",
                    required.named
                );
            }
            assert!(
                passed && output.contains("0 passed; 0 failed; 1 ignored"),
                "{output}"
            );
            // Asked to run where one prerequisite is absent, it fails and says which.
            let (passed, output) = run(&["--ignored", "--exact", name], hidden.hide);
            assert!(
                !passed,
                "`{name}` passed without {}:\n{output}",
                hidden.named
            );
            assert!(
                output.contains("this qualification was asked to run, but")
                    && output.contains(hidden.absent),
                "{output}"
            );
            assert!(output.contains("0 passed; 1 failed"), "{output}");
        }
    }
}

/// A fresh, empty directory under the cargo test scratch area, removed on drop.
pub struct Dir(pub PathBuf);

static NEXT: AtomicUsize = AtomicUsize::new(0);

impl Dir {
    pub fn new(name: &str) -> Dir {
        let n = NEXT.fetch_add(1, Ordering::SeqCst);
        let p = Path::new(env!("CARGO_TARGET_TMPDIR"))
            .join(format!("kamotsu-e2e-{}-{n}-{name}", std::process::id()));
        let _ = std::fs::remove_dir_all(&p);
        std::fs::create_dir_all(&p).unwrap();
        Dir(p)
    }

    pub fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for Dir {
    fn drop(&mut self) {
        if std::env::var_os("KAMOTSU_KEEP_TEST_DIRS").is_none() {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }
}

/// Copy the sources of a package (manifest, policy, lock, `src/`, `proofs/`) into `dest`.
pub fn copy_package(src: &Path, dest: &Path) {
    for f in ["Kamotsu.toml", "Kotowari.toml", "Kamotsu.lock"] {
        if src.join(f).is_file() {
            std::fs::copy(src.join(f), dest.join(f)).unwrap();
        }
    }
    for d in ["src", "proofs"] {
        if src.join(d).is_dir() {
            copy_dir(&src.join(d), &dest.join(d));
        }
    }
}

pub fn copy_dir(src: &Path, dest: &Path) {
    std::fs::create_dir_all(dest).unwrap();
    for e in std::fs::read_dir(src).unwrap() {
        let e = e.unwrap();
        let t = e.file_type().unwrap();
        if t.is_dir() {
            copy_dir(&e.path(), &dest.join(e.file_name()));
        } else if t.is_file() {
            std::fs::copy(e.path(), dest.join(e.file_name())).unwrap();
        }
    }
}

/// Exercise the checked backend component on a scratch package independently of the CLI.
pub fn build_checked_component(pkg: &Path, host: bool) -> PathBuf {
    let package = kamotsu::load(pkg).unwrap_or_else(|e| panic!("{:?}", e.diagnostics));
    let recipe = kamotsu::native::recipe().unwrap_or_else(|d| panic!("{d:?}"));
    let work = pkg.join("target/component");
    std::fs::create_dir_all(&work).unwrap();
    let program = package.program();
    let artifact = if host {
        let libraries =
            kamotsu::native::host_libraries(makoto_cgen::HostNeeds::of_program(program))
                .unwrap_or_else(|d| panic!("{d:?}"));
        makoto_cgen::build_checked_host(program, &[], &recipe, &libraries, &work)
    } else {
        let c = makoto_cgen::emit_c(program, makoto_cgen::Mode::Checked)
            .unwrap_or_else(|d| panic!("{d:?}"));
        makoto_cgen::build(&c, &recipe, &work)
    };
    artifact.unwrap_or_else(|d| panic!("{d:?}")).path
}

/// A shared advisory evidence cache for the tests (production may be skipped; replay never).
pub fn shared_cache() -> PathBuf {
    Path::new(env!("CARGO_TARGET_TMPDIR")).join("kamotsu-evidence-cache")
}

/// The outcome of one `kamotsu` run.
#[derive(Debug)]
pub struct Run {
    pub code: i32,
    pub messages: Vec<Value>,
    pub stdout: Vec<u8>,
    pub stderr: String,
}

impl Run {
    /// The codes of the error diagnostics, in order.
    pub fn errors(&self) -> Vec<String> {
        self.messages
            .iter()
            .filter(|m| m["kind"] == "diagnostic" && m["severity"] == "error")
            .map(|m| m["code"].as_str().unwrap_or("").to_string())
            .collect()
    }

    pub fn has_error(&self, code: &str) -> bool {
        self.errors().iter().any(|c| c == code)
    }

    /// The messages of the error diagnostics with this code.
    pub fn messages_of(&self, code: &str) -> Vec<String> {
        self.messages
            .iter()
            .filter(|m| m["kind"] == "diagnostic" && m["code"] == code)
            .map(|m| format!("{} {}", m["message"].as_str().unwrap_or(""), m["notes"]))
            .collect()
    }

    pub fn record(&self, kind: &str) -> Option<&Value> {
        self.messages.iter().find(|m| m["kind"] == kind)
    }

    pub fn summary(&self) -> String {
        format!(
            "exit {} errors {:?}\n{}",
            self.code,
            self.errors(),
            self.messages
                .iter()
                .filter(|m| m["kind"] != "status")
                .map(|m| m.to_string())
                .collect::<Vec<_>>()
                .join("\n")
        )
    }
}

/// Run `kamotsu --message-format json --package <pkg> <args>` (from the package directory).
pub fn kamotsu(pkg: &Path, args: &[&str]) -> Run {
    kamotsu_env(pkg, args, &[])
}

/// Use the embedded checker even when a scratch package has a legacy Lean lock.
pub fn kamotsu_without_lean(pkg: &Path, args: &[&str]) -> Run {
    let missing = pkg.join("absent-elan");
    assert!(!missing.exists());
    kamotsu_env(
        pkg,
        args,
        &[
            ("ELAN_HOME", missing.to_str().unwrap()),
            ("KAMOTSU_EVIDENCE_CACHE", "off"),
        ],
    )
}

pub fn kamotsu_env(pkg: &Path, args: &[&str], env: &[(&str, &str)]) -> Run {
    let mut c = Command::new(env!("CARGO_BIN_EXE_kamotsu"));
    c.current_dir(pkg)
        .arg("--message-format")
        .arg("json")
        .arg("--package")
        .arg(pkg)
        .args(args);
    c.env("KAMOTSU_EVIDENCE_CACHE", shared_cache())
        .env("KAMOTSU_JOBS", "3");
    for (k, v) in env {
        c.env(k, v);
    }
    let out = c.output().expect("run kamotsu");
    let text = if args.first() == Some(&"run") {
        String::from_utf8_lossy(&out.stderr).into_owned()
    } else {
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    let messages = text
        .lines()
        .filter_map(|l| serde_json::from_str::<Value>(l).ok())
        .collect();
    Run {
        code: out.status.code().unwrap_or(-1),
        messages,
        stdout: out.stdout,
        stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
    }
}

/// Replace `from` by `to` in a file (exactly once).
pub fn edit(path: &Path, from: &str, to: &str) {
    let text = std::fs::read_to_string(path).unwrap();
    assert_eq!(
        text.matches(from).count(),
        1,
        "`{from}` must occur exactly once in {}",
        path.display()
    );
    std::fs::write(path, text.replacen(from, to, 1)).unwrap();
}
