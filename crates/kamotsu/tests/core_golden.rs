//! Fixture S2-22 for the acceptance packages: the front end of this build produces, for each
//! 0.1 package, the canonical Core and Core digest that the 0.1 toolchain printed with
//! `makotoc emit-core` (stored in `crates/makoto-core/tests/golden`). The extended 0.2 data
//! model must not move a single byte of 0.1 Core.
//!
//! `norito` is not under `examples/`; its check is ignored by default and reads the package
//! directory from `MAKOTO_NORITO_PACKAGE`. Use the `norito` directory of
//! `python3 libraries/checkout.py --export-release norito NEW_DIRECTORY`.

mod common;

use common::repo;
use makoto_base::{digest, DigestKind};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

const EXAMPLES: [&str; 7] = ["codec", "divrem", "fill", "ledger", "mask", "search", "transfer"];

fn golden_dir() -> PathBuf {
    repo().join("crates/makoto-core/tests/golden")
}

fn digests() -> BTreeMap<String, String> {
    let text = std::fs::read_to_string(golden_dir().join("digests.txt")).unwrap();
    text.lines()
        .map(|l| {
            let (name, d) = l.split_once(' ').expect("`<package> sha256:<hex>`");
            (name.to_owned(), d.to_owned())
        })
        .collect()
}

fn same_core(name: &str, root: &Path) {
    let pkg = kamotsu::load(root).unwrap_or_else(|e| panic!("{name}: the package does not load: {e:?}"));
    let text = pkg.program().to_canonical_json().unwrap() + "\n";
    let want = std::fs::read_to_string(golden_dir().join(format!("{name}.core.json"))).unwrap();
    assert!(text == want, "{name}: canonical Core differs from the 0.1 toolchain's `emit-core` output");
    let got = format!("sha256:{}", digest(DigestKind::Core, text.trim_end_matches('\n').as_bytes()).to_hex());
    assert_eq!(got, digests()[name], "{name}: Core digest");
    assert_eq!(format!("sha256:{}", pkg.program().digest().unwrap().to_hex()), digests()[name], "{name}: Program::digest");
}

#[test]
fn acceptance_examples_keep_their_core_and_digests() {
    for name in EXAMPLES {
        same_core(name, &repo().join("examples").join(name));
    }
}

#[test]
#[ignore = "reads the norito package directory from MAKOTO_NORITO_PACKAGE"]
fn norito_keeps_its_core_and_digest() {
    let root = std::env::var_os("MAKOTO_NORITO_PACKAGE").expect("MAKOTO_NORITO_PACKAGE names the norito package directory");
    same_core("norito", Path::new(&root));
}
