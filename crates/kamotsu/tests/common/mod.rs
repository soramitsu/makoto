//! Helpers of the end-to-end tests: package copies, running the `kamotsu` binary with JSON
//! messages, and skipping when the kernel or the native tools are absent.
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

/// Why the end-to-end environment is unavailable, if it is: the pinned Lean 4.30.0 (kernel)
/// or the Xcode tools of the 0.1 recipe (`cc`).
pub fn missing_tools() -> Option<String> {
    let elan = std::env::var_os("ELAN_HOME")
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".elan")));
    let lean = elan.map(|e| e.join("toolchains/leanprover--lean4---v4.30.0/bin/lean"));
    if !lean.as_ref().is_some_and(|l| l.is_file()) {
        return Some("the pinned Lean 4.30.0 (`lean`) is not installed".into());
    }
    let cc = Path::new("/Applications/Xcode.app/Contents/Developer/Toolchains/XcodeDefault.xctoolchain/usr/bin/clang");
    if !cfg!(all(target_os = "macos", target_arch = "aarch64")) || !cc.is_file() {
        return Some("the native tools of recipe cc-macos-arm64/1 (`cc`: Xcode clang on arm64 macOS) are not available".into());
    }
    None
}

/// Skip the calling test (with a clear message) when the tools are missing.
#[macro_export]
macro_rules! require_tools {
    () => {
        if let Some(why) = common::missing_tools() {
            eprintln!("SKIP {}: {why}", module_path!());
            return;
        }
    };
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
