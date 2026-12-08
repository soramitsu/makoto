//! Shared by the two binary unit suites. Re-enter the same instrumented test
//! executable for each command. This isolates cwd, environment and output without
//! depending on a separately installed compiler or a Cargo integration-test binary.
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

pub struct Scratch(pub PathBuf);

impl Scratch {
    pub fn new() -> Self {
        use std::sync::atomic::{AtomicUsize, Ordering};
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        loop {
            let id = NEXT.fetch_add(1, Ordering::Relaxed);
            let path =
                std::env::temp_dir().join(format!("kamotsu-cli-{}-{id}", std::process::id()));
            match fs::create_dir(&path) {
                Ok(()) => return Self(path),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => panic!("{e}"),
            }
        }
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

const ARGS: &str = "MAKOTO_CLI_UNIT_TEST_ARGS";

#[test]
fn dispatch() {
    if let Ok(args) = std::env::var(ARGS) {
        std::process::exit(super::real_main(serde_json::from_str(&args).unwrap()));
    }
    // With no child request, exercise the missing-command diagnostic in process.
    assert_eq!(super::real_main(Vec::new()), kamotsu::commands::USAGE);
}

pub fn streams(root: &Path, args: &[&str], code: i32) -> (String, String) {
    let output = Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "cli_fixture::dispatch", "--nocapture", "--quiet"])
        .current_dir(root)
        .env(ARGS, serde_json::to_string(args).unwrap())
        .env("ELAN_HOME", root.join("no-lean"))
        .env("KAMOTSU_EVIDENCE_CACHE", root.join("cache"))
        .output()
        .unwrap();
    let stdout = String::from_utf8(output.stdout).unwrap();
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert_eq!(
        output.status.code(),
        Some(code),
        "{args:?}\n{stdout}\n{stderr}"
    );
    (stdout, stderr)
}

pub fn library(root: &Path, name: &str, deps: &str, source: &str) {
    fs::create_dir_all(root.join("src")).unwrap();
    fs::write(root.join("Kamotsu.toml"), format!(
        "[package]\nname={name:?}\nversion='1.0.0'\nedition='2027'\n[toolchain]\nmakoto='0.1.0'\n[library]\nmodules=[{name:?}]\n[dependencies]\n{deps}\n"
    )).unwrap();
    fs::write(root.join(format!("src/{name}.mkt")), source).unwrap();
}

pub fn word(root: &Path) {
    library(root, "word", "", "pub fn value() -> u8 { 12 }\n");
    fs::write(root.join("src/word.spec.mkt"), "pub fn value() -> u8 ensures result == 12;\nexample value() == 12;\nexample value() != 11;\n").unwrap();
}
