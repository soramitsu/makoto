//! Fixture S2-22 of the services profile (`kotowari/09-services.md` §4 and §7 item 3): the
//! seven 0.1 acceptance packages of ch. 06 §4 and `libraries/norito`, loaded by this
//! toolchain's front end, have Core digests byte-identical to those the 0.1 front end
//! produced. The golden digests below were taken from master's 0.1 `makotoc` (the
//! `front end checked … Core sha256:…` line). A 0.2 front end that changed the lowering of
//! any 0.1 construct (drop elaboration, site numbering, statement order, a new default
//! field in canonical Core) would change a digest, and with it every goal id, lock and
//! certificate of an existing 0.1 program.
//!
//! The `libraries/norito` digest belongs to the 0.1 revision in `libraries/export-sources.toml`.
//! The front end at commit d24bec58, which predates the 0.2 lanes, prints it for that revision.
//! The checkout itself has moved to 0.2, so the test reads that revision from its Git objects.
//!
//! The test runs today and must keep passing as the 0.2 lanes merge.
//!
//! SPEC-QUESTION: `libraries/norito` has affine (non-Copy struct) locals still initialised at
//! `Return` (`encoder.mkt` test `unfinished_fields_and_failed_writes_cannot_seal`, locals
//! `w`, `full`, `invalid`; `text.mkt` test `owns_validated_bytes_and_preserves_failures`,
//! local `value`). Ch. 03 §6.2 has the front end insert `Drop` at every scope exit of an
//! affine place, and `E0923` requires every affine local uninitialised at `Return`; if a
//! 0.1 struct counts as affine, its Core gains `Drop` statements and S2-22 fails for
//! norito. Either 0.1 structs without heap fields need no `Drop` (and are exempt from
//! `E0923`), or S2-22 cannot hold for norito.

mod common;

use common::{repo, Dir};
use std::path::{Path, PathBuf};
use std::process::Command;

/// (package directory relative to the repository, Core digest from the 0.1 front end).
const GOLDEN: [(&str, &str); 8] = [
    ("examples/search", "sha256:042e05dec0ccd0ab3d3b488aad91693e60e206fc01dd09d1a7506b1e650d02bb"),
    ("examples/transfer", "sha256:127b9e2fabf33b4fd471863e6f8287998ce99796ec628f35faa44f8195776b04"),
    ("examples/fill", "sha256:8abc13004d9061a9a2e416c4cc019afbbe9aa7452819161e802f382e43495c86"),
    ("examples/mask", "sha256:09af3fd79fb093e3ca9649e94ef78ef00e661f473c82c6a522f84871ba9a187b"),
    ("examples/codec", "sha256:cf2d7c6d95f0334413195cbc263fe16302907601093a459ea49ab981dffa5f14"),
    ("examples/divrem", "sha256:ac9cc4afc882e4e4e8cc0a3a03a94ef16cc290e63f0e199b86cb42df5262ddf3"),
    ("examples/ledger", "sha256:e3be64a38f354d8a53da8ec4aef573bad1f461b641f4ae280072c4a220bad22c"),
    ("libraries/norito", "sha256:a0aa3f8f352d27727e5e5afbdad55e25302023a732207da126815bd6f5ca36eb"),
];

/// Export Norito and the libraries it links at their 0.1 revisions.
fn norito_01(root: &Path) -> PathBuf {
    let libraries = repo().join("libraries");
    let pins: toml::Value = std::fs::read_to_string(libraries.join("export-sources.toml")).unwrap().parse().unwrap();
    for name in ["norito", "sha2", "simdutf8"] {
        let (dest, tar) = (root.join(name), root.join(format!("{name}.tar")));
        std::fs::create_dir(&dest).unwrap();
        let archived = Command::new("git").arg("-C").arg(libraries.join(name))
            .args(["archive", "--format=tar", "--output"]).arg(&tar)
            .arg(pins["libraries"][name]["revision"].as_str().unwrap()).status().unwrap();
        assert!(archived.success(), "{name} lacks its 0.1 revision (run `libraries/checkout.py`)");
        assert!(Command::new("tar").arg("-xf").arg(&tar).arg("-C").arg(&dest).status().unwrap().success());
    }
    root.join("norito")
}

fn package_dir(dir: &str, scratch: &Dir) -> PathBuf {
    if dir == "libraries/norito" { norito_01(scratch.path()) } else { repo().join(dir) }
}

fn digest_of(dir: &str) -> String {
    let scratch = Dir::new("norito-01");
    let path = package_dir(dir, &scratch);
    assert!(path.join("Kamotsu.toml").is_file(), "{dir} is missing (libraries/ is checked out by `libraries/checkout.py`)");
    let pkg = kamotsu::load(&path).unwrap_or_else(|e| panic!("{dir}: {:?}", e.diagnostics.iter().map(|d| format!("{} {}", d.code, d.message)).collect::<Vec<_>>()));
    pkg.program().digest().expect("canonical Core").to_string()
}

#[test]
fn s2_22_the_01_suite_keeps_its_core_digests() {
    let mut drift = Vec::new();
    for (dir, golden) in GOLDEN {
        let got = digest_of(dir);
        if got != golden {
            drift.push(format!("{dir}: {got}, was {golden}"));
        }
    }
    assert!(drift.is_empty(), "Core digests changed under this front end:\n  {}", drift.join("\n  "));
}

/// The front end still accepts each 0.1 package with a 0.1.0 manifest, under rules version
/// 1 (the manifests are unchanged by the 0.2 work).
#[test]
fn s2_22_the_01_suite_keeps_its_01_manifests() {
    for (dir, _) in GOLDEN {
        let scratch = Dir::new("norito-01-manifest");
        let manifest = std::fs::read_to_string(package_dir(dir, &scratch).join("Kamotsu.toml")).unwrap();
        assert!(manifest.contains("makoto = \"0.1.0\""), "{dir}: the 0.1 suite must keep its 0.1.0 manifest");
    }
}
