//! Local commits shared by the unit and integration source-selection fixtures.
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

pub fn git(dir: &Path, args: &[&str]) -> String {
    let mut command = Command::new("git");
    // A unit run can itself be launched from a Git hook. Keep the fixture local.
    for (key, _) in std::env::vars_os() {
        if key.as_encoded_bytes().starts_with(b"GIT_") {
            command.env_remove(key);
        }
    }
    let result = command
        .current_dir(dir)
        .args([
            "-c",
            "core.autocrlf=false",
            "-c",
            "commit.gpgsign=false",
            "-c",
            "core.hooksPath=/dev/null",
            "-c",
            "user.name=Test",
            "-c",
            "user.email=test@example.invalid",
        ])
        .args(args)
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "git {args:?}: {}",
        String::from_utf8_lossy(&result.stderr)
    );
    String::from_utf8(result.stdout)
        .unwrap()
        .trim_end()
        .to_string()
}

pub fn manifest(name: &str, dependencies: &[&str]) -> String {
    let mut s = format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2027\"\n[toolchain]\nmakoto = \"0.1.0\"\n[library]\nmodules = [\"{name}\"]\n[dependencies]\n");
    for dep in dependencies {
        s.push_str(&format!("{dep} = {{ path = \"../{dep}\" }}\n"));
    }
    s
}

pub fn repository(parent: &Path, name: &str, dependencies: &[&str]) -> PathBuf {
    let dir = parent.join(name);
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::write(dir.join("Kamotsu.toml"), manifest(name, dependencies)).unwrap();
    fs::write(dir.join(format!("src/{name}.mkt")), "").unwrap();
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
    commit(&dir);
    dir
}

pub fn commit(dir: &Path) {
    git(dir, &["add", "--all"]);
    git(dir, &["commit", "--quiet", "-m", "fixture"]);
}

/// Independent implementation of the catalog's ordered mode/path/content digest.
pub fn catalog(parent: &Path, names: &[&str]) -> BTreeMap<String, String> {
    let mut pins = BTreeMap::new();
    for &name in names {
        let repo = parent.join(name);
        let mut hash = Sha256::new();
        for line in git(&repo, &["ls-files", "--stage"]).lines() {
            let (meta, file) = line.split_once('\t').unwrap();
            let (mode, _) = meta.split_once(' ').unwrap();
            hash.update(mode);
            hash.update(b" ");
            hash.update(file);
            hash.update(b"\0");
            hash.update(Sha256::digest(fs::read(repo.join(file)).unwrap()));
        }
        let revision = git(&repo, &["rev-parse", "HEAD"]);
        pins.insert(name.to_owned(), format!("[libraries.{name}]\nurl = \"https://github.com/example/{name}.git\"\nrevision = \"{revision}\"\nsha256 = \"{:x}\"\n", hash.finalize()));
    }
    pins
}

pub fn write_catalog(path: &Path, entries: &BTreeMap<String, String>) {
    fs::write(path, entries.values().cloned().collect::<String>()).unwrap();
}
