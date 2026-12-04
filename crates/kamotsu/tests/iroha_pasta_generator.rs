//! Exercise the shipped Vesta generator on a pristine checkout of the catalog revision.

mod common;

use common::{kamotsu, repo, Dir};
use serde_json::json;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn git(dir: &Path, args: &[&str]) -> String {
    let output = Command::new("git")
        .current_dir(dir)
        .env("GIT_ALLOW_PROTOCOL", "file")
        .env("GIT_NO_LAZY_FETCH", "1")
        .arg("--no-replace-objects")
        .args(args)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "git {args:?}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap()
}

#[test]
#[ignore = "requires the local iroha_pasta Git checkout at the Vesta generator's pinned revision"]
fn pinned_iroha_pasta_generator_reproduces_vesta_and_enforces_file_access() {
    use sha2::{Digest, Sha256};

    let catalog = repo().join("libraries/sources.toml");
    let pins: toml::Value = fs::read_to_string(&catalog).unwrap().parse().unwrap();
    let revision = pins["libraries"]["iroha_pasta"]["revision"]
        .as_str()
        .unwrap();
    let checkout = std::env::var_os("KAMOTSU_TEST_IROHA_PASTA")
        .map(PathBuf::from)
        .unwrap_or_else(|| catalog.parent().unwrap().join("iroha_pasta"))
        .canonicalize()
        .expect("supply the iroha_pasta repository via KAMOTSU_TEST_IROHA_PASTA");
    let scratch = Dir::new("vesta-generator");
    let package = scratch.path().join("iroha_pasta");
    fs::create_dir(&package).unwrap();
    git(&package, &["init", "--object-format=sha1"]);
    git(
        &package,
        &["fetch", "--depth=1", checkout.to_str().unwrap(), revision],
    );
    git(&package, &["checkout", "--detach", "FETCH_HEAD"]);
    assert_eq!(git(&package, &["rev-parse", "HEAD"]).trim(), revision);

    let result = kamotsu(&package, &["generate", "--check"]);
    assert_eq!(result.code, 0, "{}", result.summary());
    let checked = result.record("generator").unwrap();
    assert_eq!(
        checked["outputs"],
        json!(["src/vesta.mkt", "src/vesta.spec.mkt"])
    );

    assert!(git(
        &package,
        &["status", "--porcelain", "--untracked-files=all"]
    )
    .is_empty());

    let core = || {
        kamotsu::load(&package)
            .unwrap_or_else(|e| panic!("{}", e.diagnostics.render(&e.map)))
            .program()
            .digest()
            .unwrap()
    };
    let upstream_core = core();
    let paths = ["src/vesta.mkt", "src/vesta.spec.mkt"].map(|name| package.join(name));
    let expected = paths.each_ref().map(|path| fs::read(path).unwrap());
    for path in &paths {
        fs::remove_file(path).unwrap();
    }
    let result = kamotsu(&package, &["generate"]);
    assert_eq!(result.code, 0, "{}", result.summary());
    for (path, original) in paths.iter().zip(&expected) {
        assert_eq!(fs::read(path).unwrap(), *original, "{}", path.display());
    }
    assert_eq!(core(), upstream_core);
    let check = kamotsu(&package, &["generate", "--check"]);
    assert_eq!(check.code, 0, "{}", check.summary());

    // Always run the genuine pinned tool with the same valid input bytes.
    // The first write succeeds inside Wasm before the second file access traps.
    let input = "src/pallas.mkt";
    let mut single_input = Sha256::new();
    single_input.update(b"kamotsu.generator.inputs.v1\0");
    single_input.update(input.as_bytes());
    single_input.update([0]);
    single_input.update(Sha256::digest(fs::read(package.join(input)).unwrap()));
    let digest = format!("{:x}", single_input.finalize());
    let manifest = package.join("Kamotsu.toml");
    let original_manifest: toml::Value = fs::read_to_string(&manifest).unwrap().parse().unwrap();
    for (field, allowed, denied, operation) in [
        ("inputs", input, "src/pallas.spec.mkt", "read"),
        ("outputs", "src/vesta.mkt", "src/vesta.spec.mkt", "write"),
    ] {
        let mut restricted = original_manifest.clone();
        restricted["generator"][field] = toml::Value::Array(vec![allowed.into()]);
        if field == "inputs" {
            restricted["generator"]["inputs_sha256"] = digest.clone().into();
        }
        fs::write(&manifest, toml::to_string(&restricted).unwrap()).unwrap();
        for path in &paths {
            fs::write(path, b"previous output\n").unwrap();
        }
        let refused = kamotsu(&package, &["generate"]);
        assert_eq!(refused.code, 1, "{}", refused.summary());
        assert!(
            refused
                .summary()
                .contains(&format!("undeclared generator {operation}")),
            "{}",
            refused.summary()
        );
        assert!(refused.summary().contains(denied), "{}", refused.summary());
        for path in &paths {
            assert_eq!(fs::read(path).unwrap(), b"previous output\n");
        }
    }
    eprintln!("iroha_pasta {revision}: both Vesta files and compiler Core {upstream_core} reproduced. The undeclared read and write were refused.");
}
